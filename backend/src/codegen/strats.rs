pub mod preludes {
    use crate::codegen::{Codegen, CodegenStrategy};
    use haloumi_ir_gen::{circuit::resolved::ResolvedIRCircuit, ctx::IRCtx};

    /// Code generation strategy that emits semantic prelude groups as standalone functions.
    #[derive(Default)]
    pub struct PreludesCodegenStrat {}

    impl CodegenStrategy for PreludesCodegenStrat {
        fn codegen<'c: 'st, 's, 'st, C>(
            &self,
            codegen: &C,
            _: &IRCtx,
            ir: &ResolvedIRCircuit,
        ) -> Result<(), C::Error>
        where
            C: Codegen<'c, 'st>,
        {
            if ir.prelude_groups().is_empty() {
                return Ok(());
            }
            ir.validate()?;
            for group in ir.prelude_groups() {
                log::debug!("Generating prelude group \"{}\"", group.name());
                codegen.define_function_with_body(
                    group.name(),
                    group.input_count(),
                    group.output_count(),
                    group.callees(),
                    |_, _, _| Ok([group.clone()]),
                )?;
            }
            Ok(())
        }
    }
}

pub mod inline {

    use crate::codegen::{Codegen, CodegenStrategy};
    use haloumi_ir_gen::{circuit::resolved::ResolvedIRCircuit, ctx::IRCtx};

    /// Code generation strategy that generates the all the code inside the main function.
    #[derive(Default)]
    pub struct InlineConstraintsStrat {}

    impl CodegenStrategy for InlineConstraintsStrat {
        fn codegen<'c: 'st, 's, 'st, C>(
            &self,
            codegen: &C,
            ctx: &IRCtx,
            ir: &ResolvedIRCircuit,
        ) -> Result<(), C::Error>
        where
            C: Codegen<'c, 'st>,
        {
            log::debug!(
                "Performing codegen with {} strategy",
                std::any::type_name_of_val(self)
            );

            log::debug!("Generating main body");
            let main_id = ir.main().id();
            let groups = ir.groups();
            codegen.define_main_function_with_body(
                ctx.advice_io_of_group(main_id),
                ctx.instance_io_of_group(main_id),
                groups.iter().flat_map(|g| g.callees()),
                groups.to_vec(),
            )
        }
    }
}

pub mod groups {

    use crate::codegen::{Codegen, CodegenStrategy};
    use eqv::EqvRelation;
    use haloumi_ir::{SymbolicEqv, expr::IRAexpr, groups::IRGroup};
    use haloumi_ir_gen::{circuit::resolved::ResolvedIRCircuit, ctx::IRCtx};
    use haloumi_synthesis::groups::GroupKey;
    use std::collections::{HashMap, HashSet};

    /// Code generation strategy that write the code of each group in a separate function.
    #[derive(Default)]
    pub struct GroupConstraintsStrat {}

    impl CodegenStrategy for GroupConstraintsStrat {
        fn codegen<'c: 'st, 's, 'st, C>(
            &self,
            codegen: &C,
            ctx: &IRCtx,
            ir: &ResolvedIRCircuit,
        ) -> Result<(), C::Error>
        where
            C: Codegen<'c, 'st>,
        {
            ir.validate()?;
            let mut groups_ir = ir.groups().to_vec();
            // Select leaders and generate the final names.
            // If the group was renamed its index will contain Some(_).
            let (leaders, updated_calldata) = select_leaders(&groups_ir);

            log::debug!("Leaders for the non-main groups: {leaders:?}");
            log::debug!("Updated calldata: {updated_calldata:?}");
            // Build the final list of IR and invoke codegen
            groups_ir.retain_mut(|g| {
                // Keep a group if its main or is in the leaders list.
                let keep = g.is_main() || leaders.contains(&g.id());
                if keep {
                    // If we are keeping it update the names if necessary.
                    update_names(g, &updated_calldata)
                }
                keep
            });

            // Create a function per group.
            for group in groups_ir {
                log::debug!("Generating code for group \"{}\"", group.name());

                let advice_io = ctx.advice_io_of_group(group.id());
                let instance_io = ctx.instance_io_of_group(group.id());
                if group.is_main() {
                    log::debug!("Generating main body");
                    codegen.define_main_function_with_body(
                        advice_io,
                        instance_io,
                        group.callees(),
                        [group],
                    )?;
                } else {
                    log::debug!("Generating body of function {}", group.name());
                    let name = group.name().to_owned();

                    codegen.define_function_with_body(
                        &name,
                        advice_io.inputs_count() + instance_io.inputs_count(),
                        advice_io.outputs_count() + instance_io.outputs_count(),
                        group.callees(),
                        |_, _, _| Ok([group]),
                    )?;
                }
            }
            Ok(())
        }
    }

    /// Organizes the groups by their key. Each group contains a list with the index to the group.
    pub fn organize_groups_by_key(groups: &[IRGroup<IRAexpr>]) -> HashMap<GroupKey, Vec<usize>> {
        let mut groups_by_key: HashMap<_, Vec<_>> = HashMap::new();
        for group in groups {
            if group.is_main() {
                log::debug!("Group {} is main. Skipping...", group.id());
                continue;
            }
            groups_by_key
                .entry(group.key().expect("Non main group needs a key"))
                .or_default()
                .push(group.id());
            log::debug!("Inserting group {} with key {:?}", group.id(), group.key());
        }
        groups_by_key
    }

    /// Find the leaders of each equivalence class in the groups and annotate the required renames
    fn select_leaders(
        groups_ir: &[IRGroup<IRAexpr>],
    ) -> (Vec<usize>, Vec<Option<(usize, String)>>) {
        // Separate the groups by their key.
        let groups_by_key = organize_groups_by_key(groups_ir);
        log::debug!("Groups: {groups_by_key:?}");
        let mut leaders = vec![];
        // For each group annotate its new name if it needs to be renamed.
        let mut updated_calldata: Vec<Option<(usize, String)>> = vec![None; groups_ir.len()];
        // Avoids duplicating names
        let mut used_names: HashSet<String> = HashSet::default();
        // For each set of groups with the same key we create equivalence classes and select a
        // leader for each class.
        let mut eqv_class = disjoint::DisjointSet::with_len(groups_ir.len());
        for groups in groups_by_key.values().filter(|groups| groups.len() > 1) {
            let aliases: HashMap<_, _> = groups
                .iter()
                .map(|&id| (id, groups_ir[id].advice_alias_pattern()))
                .collect();
            // Find the equivalence classes.
            for (i, j) in product(groups.as_slice(), groups.as_slice()) {
                if *i == *j {
                    continue;
                }
                let lhs = &groups_ir[*i];
                let rhs = &groups_ir[*j];
                if aliases[i] == aliases[j] && SymbolicEqv::equivalent(lhs, rhs) {
                    eqv_class.join(*i, *j);
                }
            }
        }

        let classes = split_by_callees(groups_ir, eqv_class.sets());
        for (n, set) in classes.into_iter().enumerate() {
            let leader_id = set[0];
            leaders.push(leader_id);
            let leader = groups_ir.get(leader_id).unwrap();
            let name = fresh_group_name(leader.name(), &mut used_names, n);
            for update in &set {
                updated_calldata[*update] = Some((leader_id, name.clone()));
            }
        }

        (leaders, updated_calldata)
    }

    fn split_by_callees(
        groups_ir: &[IRGroup<IRAexpr>],
        mut classes: Vec<Vec<usize>>,
    ) -> Vec<Vec<usize>> {
        // Groups can have identical local constraints but call different child bodies.
        // Each split can distinguish callers one level higher in the call tree.
        loop {
            let mut leader = vec![0; groups_ir.len()];
            for class in &classes {
                for &id in class {
                    leader[id] = class[0];
                }
            }
            let mut refined: Vec<Vec<usize>> = Vec::new();
            let class_count = classes.len();
            for class in classes {
                if class.len() == 1 || groups_ir[class[0]].callsites().is_empty() {
                    refined.push(class);
                    continue;
                }
                let mut by_callees = HashMap::new();
                for id in class {
                    let callees: Vec<_> = groups_ir[id]
                        .callsites()
                        .iter()
                        .map(|call| leader[call.callee_id()])
                        .collect();
                    let index = by_callees.entry(callees).or_insert_with(|| {
                        refined.push(Vec::new());
                        refined.len() - 1
                    });
                    refined[*index].push(id);
                }
            }
            classes = refined;
            if classes.len() == class_count {
                return classes;
            }
        }
    }

    /// Updates the name of the group and the names of the functions each callsite references.
    fn update_names(group: &mut IRGroup<IRAexpr>, updated_calldata: &[Option<(usize, String)>]) {
        if let Some((id, name)) = &updated_calldata[group.id()] {
            *group.name_mut() = name.clone();
            group.set_id(*id);
        }
        for callsite in group.callsites_mut() {
            if let Some((id, name)) = &updated_calldata[callsite.callee_id()] {
                callsite.set_callee_id(*id);
                callsite.set_name(name.clone());
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use haloumi_ir::{Slot, stmt::IRStmt};

        /// Same-key parents forward their inputs to same-key children. Only two
        /// children require the inputs to agree. Their parents may share a body.
        #[test]
        fn dedup_preserves_which_child_a_parent_calls() {
            use haloumi_ir::groups::callsite::CallSite;

            let inputs = || Slot::args(2).into_iter().map(IRAexpr::slot).collect();
            let child = |id| {
                IRGroup::new("child".into(), id)
                    .with_key(Some(1))
                    .with_input_count(2)
            };
            let require_equal_inputs = IRStmt::eq(
                IRAexpr::slot(Slot::Arg(0.into())),
                IRAexpr::slot(Slot::Arg(1.into())),
            );
            let wrapper = |id, key, callee: &IRGroup<IRAexpr>| {
                IRGroup::new("wrapper".into(), id)
                    .with_key(Some(key))
                    .with_input_count(2)
                    .with_callsites([CallSite::new(
                        0,
                        callee.name().into(),
                        callee.key().unwrap(),
                        callee.id(),
                        inputs(),
                        vec![],
                    )])
            };
            let a = child(0).with_gates([require_equal_inputs.clone()]);
            let b = child(1);
            let c = child(2).with_gates([require_equal_inputs]);
            let (p, q, r) = (wrapper(3, 2, &a), wrapper(4, 2, &b), wrapper(5, 2, &c));
            let (outer_p, outer_q) = (wrapper(6, 3, &p), wrapper(7, 3, &q));
            let groups = [a, b, c, p, q, r, outer_p, outer_q];
            let (_, calls) = select_leaders(&groups);
            let leader = |id: usize| calls[id].as_ref().unwrap().0;
            assert_ne!(leader(0), leader(1));
            assert_eq!(leader(0), leader(2));
            assert_ne!(
                leader(3),
                leader(4),
                "only the first parent requires equal inputs"
            );
            assert_eq!(
                leader(3),
                leader(5),
                "both parents call equivalent children"
            );
            assert_ne!(
                leader(6),
                leader(7),
                "the distinction reaches the grandparents"
            );
        }

        /// A requires its two inputs to agree because both gates constrain the same advice cell.
        /// B accepts unequal inputs because its gates constrain cells in different regions.
        #[test]
        fn dedup_preserves_advice_cell_aliasing_across_gates() {
            let key = Some(42);
            let group = |id, name: &str, first: Slot, second: Slot| {
                IRGroup::new(name.to_owned(), id)
                    .with_key(key)
                    .with_input_count(2)
                    .with_gates([
                        IRStmt::eq(IRAexpr::slot(first), IRAexpr::slot(Slot::Arg(0.into()))),
                        IRStmt::eq(IRAexpr::slot(second), IRAexpr::slot(Slot::Arg(1.into()))),
                    ])
            };

            // Each referenced cell is at offset zero in column zero of its region.
            let shared = Slot::advice_rel(0, 1, 0);
            let a = group(0, "A", shared, shared);
            let b = group(1, "B", Slot::advice_rel(0, 4, 0), Slot::advice_rel(0, 6, 0));

            let relocated = Slot::advice_rel(0, 9, 0);
            let c = group(2, "C", relocated, relocated);

            let (_, callees) = select_leaders(&[a, b, c]);
            let [
                Some((a_leader, _)),
                Some((b_leader, _)),
                Some((c_leader, _)),
            ] = callees.as_slice()
            else {
                panic!("expected a callee for each sibling");
            };
            assert_ne!(a_leader, b_leader, "A and B accept different inputs");
            assert_eq!(a_leader, c_leader, "C is A at a different row");
        }
    }

    /// Finds a version of the given name that is fresh.
    fn fresh_group_name(name: &str, used_names: &mut HashSet<String>, n: usize) -> String {
        // Create a lazy iterator with the input name and every rename and then consume it until we get
        // a valid name.
        let name = [name.to_owned()]
            .into_iter()
            .chain((n..).map(|n| format!("{name}{n}")))
            .find_map(|name| {
                if used_names.contains(&name) {
                    return None;
                }
                Some(name)
            })
            .unwrap();
        used_names.insert(name.clone());
        name
    }

    /// Returns the cartesian product of two iterators.
    ///
    /// Clones the iterator of the right hand side for each element in the left hand side.
    #[inline]
    fn product<'a, L: Clone + 'a, R: 'a>(
        lhs: impl IntoIterator<Item = L> + 'a,
        rhs: impl IntoIterator<Item = R> + Clone + 'a,
    ) -> impl Iterator<Item = (L, R)> + 'a {
        lhs.into_iter()
            .flat_map(move |lhs| rhs.clone().into_iter().map(move |rhs| (lhs.clone(), rhs)))
    }
}
