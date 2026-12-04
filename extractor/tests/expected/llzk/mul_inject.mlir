module attributes {llzk.lang = "halo2", llzk.main = !struct.type<@Main<[]>>} {
  struct.def @Main {
    struct.member @out_0 : !felt.type<"bn254"> {llzk.pub}
    struct.member @out_1 : !felt.type<"bn254"> {llzk.pub}
    struct.member @out_2 : !felt.type<"bn254"> {llzk.pub}
    function.def @compute(%arg0: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) -> !struct.type<@Main<[]>> attributes {function.allow_non_native_field_ops, function.allow_witness} {
      %self = struct.new : <@Main<[]>>
      function.return %self : !struct.type<@Main<[]>>
    }
    function.def @constrain(%arg0: !struct.type<@Main<[]>>, %arg1: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) attributes {function.allow_constraint, function.allow_non_native_field_ops, function.allow_verif_ops} {
      %0 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %1 = felt.neg %0 : !felt.type<"bn254">
      %2 = struct.readm %arg0[@adv_0_1] : <@Main<[]>>, !felt.type<"bn254">
      %3 = felt.neg %2 : !felt.type<"bn254">
      %4 = felt.add %1, %3 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0 = felt.const  0 : <"bn254">
      constrain.eq %4, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %5 = struct.readm %arg0[@adv_0_2] : <@Main<[]>>, !felt.type<"bn254">
      %6 = felt.neg %5 : !felt.type<"bn254">
      %7 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %8 = felt.neg %7 : !felt.type<"bn254">
      %9 = felt.add %6, %8 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_0 = felt.const  0 : <"bn254">
      constrain.eq %9, %felt_const_0_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %10 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %11 = felt.neg %10 : !felt.type<"bn254">
      %12 = struct.readm %arg0[@adv_0_5] : <@Main<[]>>, !felt.type<"bn254">
      %13 = felt.neg %12 : !felt.type<"bn254">
      %14 = felt.add %11, %13 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_1 = felt.const  0 : <"bn254">
      constrain.eq %14, %felt_const_0_1 : !felt.type<"bn254">, !felt.type<"bn254">
      %15 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %16 = struct.readm %arg0[@adv_0_1] : <@Main<[]>>, !felt.type<"bn254">
      %17 = felt.mul %15, %16 : !felt.type<"bn254">, !felt.type<"bn254">
      %18 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %19 = felt.neg %18 : !felt.type<"bn254">
      %20 = felt.add %17, %19 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_2 = felt.const  0 : <"bn254">
      constrain.eq %20, %felt_const_0_2 : !felt.type<"bn254">, !felt.type<"bn254">
      %21 = struct.readm %arg0[@adv_0_2] : <@Main<[]>>, !felt.type<"bn254">
      %22 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %23 = felt.mul %21, %22 : !felt.type<"bn254">, !felt.type<"bn254">
      %24 = struct.readm %arg0[@adv_1_2] : <@Main<[]>>, !felt.type<"bn254">
      %25 = felt.neg %24 : !felt.type<"bn254">
      %26 = felt.add %23, %25 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_3 = felt.const  0 : <"bn254">
      constrain.eq %26, %felt_const_0_3 : !felt.type<"bn254">, !felt.type<"bn254">
      %27 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %28 = struct.readm %arg0[@adv_0_5] : <@Main<[]>>, !felt.type<"bn254">
      %29 = felt.mul %27, %28 : !felt.type<"bn254">, !felt.type<"bn254">
      %30 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %31 = felt.neg %30 : !felt.type<"bn254">
      %32 = felt.add %29, %31 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_4 = felt.const  0 : <"bn254">
      constrain.eq %32, %felt_const_0_4 : !felt.type<"bn254">, !felt.type<"bn254">
      %33 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %34 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %33, %34 : !felt.type<"bn254">, !felt.type<"bn254">
      %35 = struct.readm %arg0[@adv_0_2] : <@Main<[]>>, !felt.type<"bn254">
      %36 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %35, %36 : !felt.type<"bn254">, !felt.type<"bn254">
      %37 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %38 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %37, %38 : !felt.type<"bn254">, !felt.type<"bn254">
      %39 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %40 = struct.readm %arg0[@out_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %39, %40 : !felt.type<"bn254">, !felt.type<"bn254">
      %41 = struct.readm %arg0[@adv_1_2] : <@Main<[]>>, !felt.type<"bn254">
      %42 = struct.readm %arg0[@out_1] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %41, %42 : !felt.type<"bn254">, !felt.type<"bn254">
      %43 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %44 = struct.readm %arg0[@out_2] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %43, %44 : !felt.type<"bn254">, !felt.type<"bn254">
      %45 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %45, %arg1 : !felt.type<"bn254">, !felt.type<"bn254">
      %46 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_1000 = felt.const  1000 : <"bn254">
      %47 = bool.cmp lt(%46, %felt_const_1000) : !felt.type<"bn254">, !felt.type<"bn254">
      %48 = bool.not %47 : i1
      %49 = cast.tofelt %48 : i1, !felt.type<"bn254">
      %felt_const_0_5 = felt.const  0 : <"bn254">
      constrain.eq %49, %felt_const_0_5 : !felt.type<"bn254">, !felt.type<"bn254">
      %50 = struct.readm %arg0[@adv_0_1] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_1000_6 = felt.const  1000 : <"bn254">
      %51 = bool.cmp ge(%50, %felt_const_1000_6) : !felt.type<"bn254">, !felt.type<"bn254">
      %52 = bool.not %51 : i1
      %53 = cast.tofelt %52 : i1, !felt.type<"bn254">
      %felt_const_0_7 = felt.const  0 : <"bn254">
      constrain.eq %53, %felt_const_0_7 : !felt.type<"bn254">, !felt.type<"bn254">
      %54 = struct.readm %arg0[@adv_0_2] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_1000_8 = felt.const  1000 : <"bn254">
      %55 = bool.cmp lt(%54, %felt_const_1000_8) : !felt.type<"bn254">, !felt.type<"bn254">
      %56 = bool.not %55 : i1
      %57 = cast.tofelt %56 : i1, !felt.type<"bn254">
      %felt_const_0_9 = felt.const  0 : <"bn254">
      constrain.eq %57, %felt_const_0_9 : !felt.type<"bn254">, !felt.type<"bn254">
      %58 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_1000_10 = felt.const  1000 : <"bn254">
      %59 = bool.cmp ge(%58, %felt_const_1000_10) : !felt.type<"bn254">, !felt.type<"bn254">
      %60 = bool.not %59 : i1
      %61 = cast.tofelt %60 : i1, !felt.type<"bn254">
      %felt_const_0_11 = felt.const  0 : <"bn254">
      constrain.eq %61, %felt_const_0_11 : !felt.type<"bn254">, !felt.type<"bn254">
      %62 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_1000_12 = felt.const  1000 : <"bn254">
      %63 = bool.cmp lt(%62, %felt_const_1000_12) : !felt.type<"bn254">, !felt.type<"bn254">
      %64 = bool.not %63 : i1
      %65 = cast.tofelt %64 : i1, !felt.type<"bn254">
      %felt_const_0_13 = felt.const  0 : <"bn254">
      constrain.eq %65, %felt_const_0_13 : !felt.type<"bn254">, !felt.type<"bn254">
      %66 = struct.readm %arg0[@adv_0_5] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_1000_14 = felt.const  1000 : <"bn254">
      %67 = bool.cmp ge(%66, %felt_const_1000_14) : !felt.type<"bn254">, !felt.type<"bn254">
      %68 = bool.not %67 : i1
      %69 = cast.tofelt %68 : i1, !felt.type<"bn254">
      %felt_const_0_15 = felt.const  0 : <"bn254">
      constrain.eq %69, %felt_const_0_15 : !felt.type<"bn254">, !felt.type<"bn254">
      function.return
    }
    struct.member @adv_0_0 : !felt.type<"bn254">
    struct.member @adv_0_1 : !felt.type<"bn254">
    struct.member @adv_0_2 : !felt.type<"bn254">
    struct.member @adv_0_3 : !felt.type<"bn254">
    struct.member @adv_0_4 : !felt.type<"bn254">
    struct.member @adv_0_5 : !felt.type<"bn254">
    struct.member @adv_1_0 : !felt.type<"bn254">
    struct.member @adv_1_2 : !felt.type<"bn254">
    struct.member @adv_1_4 : !felt.type<"bn254">
    struct.member @adv_3_0 : !felt.type<"bn254">
  }
}
