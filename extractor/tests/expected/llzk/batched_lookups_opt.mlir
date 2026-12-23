module attributes {llzk.lang = "halo2", llzk.main = !struct.type<@Main<[]>>} {
  struct.def @Main {
    function.def @compute(%arg0: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) -> !struct.type<@Main<[]>> attributes {function.allow_non_native_field_ops, function.allow_witness} {
      %self = struct.new : <@Main<[]>>
      function.return %self : !struct.type<@Main<[]>>
    }
    function.def @constrain(%arg0: !struct.type<@Main<[]>>, %arg1: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) attributes {function.allow_constraint, function.allow_non_native_field_ops, function.allow_verif_ops} {
      %felt_const_0 = felt.const  0 : <"bn254">
      %felt_const_17 = felt.const  17 : <"bn254">
      %felt_const_13 = felt.const  13 : <"bn254">
      %felt_const_11 = felt.const  11 : <"bn254">
      %felt_const_7 = felt.const  7 : <"bn254">
      %0 = struct.readm %arg0[@adv_5_0] : <@Main<[]>>, !felt.type<"bn254">
      %1 = struct.readm %arg0[@adv_6_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %0, %1 : !felt.type<"bn254">, !felt.type<"bn254">
      constrain.eq %1, %arg1 : !felt.type<"bn254">, !felt.type<"bn254">
      %2 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %3 = bool.cmp eq(%2, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %4 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %5 = bool.cmp eq(%4, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %6 = bool.and %3, %5 : i1, i1
      %7 = bool.cmp eq(%2, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %8 = bool.cmp eq(%4, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %9 = bool.and %7, %8 : i1, i1
      %10 = bool.or %6, %9 : i1, i1
      %11 = bool.not %10 : i1
      %12 = cast.tofelt %11 : i1, !felt.type<"bn254">
      constrain.eq %12, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %13 = struct.readm %arg0[@adv_2_0] : <@Main<[]>>, !felt.type<"bn254">
      %14 = bool.cmp eq(%13, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %15 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      %16 = bool.cmp eq(%15, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %17 = bool.and %14, %16 : i1, i1
      %18 = bool.cmp eq(%13, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %19 = bool.cmp eq(%15, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %20 = bool.and %18, %19 : i1, i1
      %21 = bool.or %17, %20 : i1, i1
      %22 = bool.not %21 : i1
      %23 = cast.tofelt %22 : i1, !felt.type<"bn254">
      constrain.eq %23, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %24 = bool.cmp eq(%0, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %25 = bool.cmp eq(%0, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %26 = bool.or %24, %25 : i1, i1
      %27 = bool.not %26 : i1
      %28 = cast.tofelt %27 : i1, !felt.type<"bn254">
      constrain.eq %28, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %29 = struct.readm %arg0[@adv_4_1] : <@Main<[]>>, !felt.type<"bn254">
      %30 = bool.cmp eq(%29, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %31 = bool.cmp eq(%29, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %32 = bool.or %30, %31 : i1, i1
      %33 = bool.not %32 : i1
      %34 = cast.tofelt %33 : i1, !felt.type<"bn254">
      constrain.eq %34, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %35 = struct.readm %arg0[@adv_5_1] : <@Main<[]>>, !felt.type<"bn254">
      %36 = bool.cmp eq(%35, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %37 = bool.cmp eq(%35, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %38 = bool.or %36, %37 : i1, i1
      %39 = bool.not %38 : i1
      %40 = cast.tofelt %39 : i1, !felt.type<"bn254">
      constrain.eq %40, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %41 = struct.readm %arg0[@adv_5_2] : <@Main<[]>>, !felt.type<"bn254">
      %42 = bool.cmp eq(%41, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %43 = bool.cmp eq(%41, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %44 = bool.or %42, %43 : i1, i1
      %45 = bool.not %44 : i1
      %46 = cast.tofelt %45 : i1, !felt.type<"bn254">
      constrain.eq %46, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %47 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %48 = bool.cmp eq(%47, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %49 = struct.readm %arg0[@adv_1_3] : <@Main<[]>>, !felt.type<"bn254">
      %50 = bool.cmp eq(%49, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %51 = bool.and %48, %50 : i1, i1
      %52 = bool.cmp eq(%47, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %53 = bool.cmp eq(%49, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %54 = bool.and %52, %53 : i1, i1
      %55 = bool.or %51, %54 : i1, i1
      %56 = bool.not %55 : i1
      %57 = cast.tofelt %56 : i1, !felt.type<"bn254">
      constrain.eq %57, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %58 = struct.readm %arg0[@adv_2_3] : <@Main<[]>>, !felt.type<"bn254">
      %59 = bool.cmp eq(%58, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %60 = struct.readm %arg0[@adv_3_3] : <@Main<[]>>, !felt.type<"bn254">
      %61 = bool.cmp eq(%60, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %62 = bool.and %59, %61 : i1, i1
      %63 = bool.cmp eq(%58, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %64 = bool.cmp eq(%60, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %65 = bool.and %63, %64 : i1, i1
      %66 = bool.or %62, %65 : i1, i1
      %67 = bool.not %66 : i1
      %68 = cast.tofelt %67 : i1, !felt.type<"bn254">
      constrain.eq %68, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %69 = struct.readm %arg0[@adv_4_3] : <@Main<[]>>, !felt.type<"bn254">
      %70 = bool.cmp eq(%69, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %71 = bool.cmp eq(%69, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %72 = bool.or %70, %71 : i1, i1
      %73 = bool.not %72 : i1
      %74 = cast.tofelt %73 : i1, !felt.type<"bn254">
      constrain.eq %74, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %75 = struct.readm %arg0[@adv_5_3] : <@Main<[]>>, !felt.type<"bn254">
      %76 = bool.cmp eq(%75, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %77 = bool.cmp eq(%75, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %78 = bool.or %76, %77 : i1, i1
      %79 = bool.not %78 : i1
      %80 = cast.tofelt %79 : i1, !felt.type<"bn254">
      constrain.eq %80, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %81 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %82 = bool.cmp eq(%81, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %83 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %84 = bool.cmp eq(%83, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %85 = bool.and %82, %84 : i1, i1
      %86 = bool.cmp eq(%81, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %87 = bool.cmp eq(%83, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %88 = bool.and %86, %87 : i1, i1
      %89 = bool.or %85, %88 : i1, i1
      %90 = bool.not %89 : i1
      %91 = cast.tofelt %90 : i1, !felt.type<"bn254">
      constrain.eq %91, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %92 = struct.readm %arg0[@adv_2_4] : <@Main<[]>>, !felt.type<"bn254">
      %93 = bool.cmp eq(%92, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %94 = struct.readm %arg0[@adv_3_4] : <@Main<[]>>, !felt.type<"bn254">
      %95 = bool.cmp eq(%94, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %96 = bool.and %93, %95 : i1, i1
      %97 = bool.cmp eq(%92, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %98 = bool.cmp eq(%94, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %99 = bool.and %97, %98 : i1, i1
      %100 = bool.or %96, %99 : i1, i1
      %101 = bool.not %100 : i1
      %102 = cast.tofelt %101 : i1, !felt.type<"bn254">
      constrain.eq %102, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %103 = struct.readm %arg0[@adv_5_4] : <@Main<[]>>, !felt.type<"bn254">
      %104 = bool.cmp eq(%103, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %105 = bool.cmp eq(%103, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %106 = bool.or %104, %105 : i1, i1
      %107 = bool.not %106 : i1
      %108 = cast.tofelt %107 : i1, !felt.type<"bn254">
      constrain.eq %108, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      function.return
    }
    struct.member @adv_5_0 : !felt.type<"bn254">
    struct.member @adv_6_0 : !felt.type<"bn254">
    struct.member @adv_0_0 : !felt.type<"bn254">
    struct.member @adv_1_0 : !felt.type<"bn254">
    struct.member @adv_2_0 : !felt.type<"bn254">
    struct.member @adv_3_0 : !felt.type<"bn254">
    struct.member @adv_4_1 : !felt.type<"bn254">
    struct.member @adv_5_1 : !felt.type<"bn254">
    struct.member @adv_5_2 : !felt.type<"bn254">
    struct.member @adv_0_3 : !felt.type<"bn254">
    struct.member @adv_1_3 : !felt.type<"bn254">
    struct.member @adv_2_3 : !felt.type<"bn254">
    struct.member @adv_3_3 : !felt.type<"bn254">
    struct.member @adv_4_3 : !felt.type<"bn254">
    struct.member @adv_5_3 : !felt.type<"bn254">
    struct.member @adv_0_4 : !felt.type<"bn254">
    struct.member @adv_1_4 : !felt.type<"bn254">
    struct.member @adv_2_4 : !felt.type<"bn254">
    struct.member @adv_3_4 : !felt.type<"bn254">
    struct.member @adv_5_4 : !felt.type<"bn254">
  }
}
