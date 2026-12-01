module attributes {llzk.lang = "halo2", llzk.main = !struct.type<@Main<[]>>} {
  struct.def @Main {
    function.def @compute(%arg0: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) -> !struct.type<@Main<[]>> attributes {function.allow_non_native_field_ops, function.allow_witness} {
      %self = struct.new : <@Main<[]>>
      function.return %self : !struct.type<@Main<[]>>
    }
    function.def @constrain(%arg0: !struct.type<@Main<[]>>, %arg1: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) attributes {function.allow_constraint, function.allow_non_native_field_ops, function.allow_verif_ops} {
      %felt_const_13 = felt.const  13 : <"bn254">
      %felt_const_7 = felt.const  7 : <"bn254">
      %felt_const_0 = felt.const  0 : <"bn254">
      %felt_const_17 = felt.const  17 : <"bn254">
      %felt_const_11 = felt.const  11 : <"bn254">
      %0 = struct.readm %arg0[@adv_5_0] : <@Main<[]>>, !felt.type<"bn254">
      %1 = struct.readm %arg0[@adv_6_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %0, %1 : !felt.type<"bn254">, !felt.type<"bn254">
      constrain.eq %1, %arg1 : !felt.type<"bn254">, !felt.type<"bn254">
      %2 = bool.cmp eq(%0, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %3 = bool.cmp eq(%0, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %4 = bool.or %2, %3 : i1, i1
      %5 = bool.not %4 : i1
      %6 = cast.tofelt %5 : i1, !felt.type<"bn254">
      constrain.eq %6, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %7 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %8 = bool.cmp eq(%7, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %9 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %10 = bool.cmp eq(%9, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %11 = bool.and %8, %10 : i1, i1
      %12 = bool.cmp eq(%7, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %13 = bool.cmp eq(%9, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %14 = bool.and %12, %13 : i1, i1
      %15 = bool.or %11, %14 : i1, i1
      %16 = bool.not %15 : i1
      %17 = cast.tofelt %16 : i1, !felt.type<"bn254">
      constrain.eq %17, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %18 = struct.readm %arg0[@adv_2_0] : <@Main<[]>>, !felt.type<"bn254">
      %19 = bool.cmp eq(%18, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %20 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      %21 = bool.cmp eq(%20, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %22 = bool.and %19, %21 : i1, i1
      %23 = bool.cmp eq(%18, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %24 = bool.cmp eq(%20, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %25 = bool.and %23, %24 : i1, i1
      %26 = bool.or %22, %25 : i1, i1
      %27 = bool.not %26 : i1
      %28 = cast.tofelt %27 : i1, !felt.type<"bn254">
      constrain.eq %28, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %29 = bool.cmp eq(%0, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %30 = bool.cmp eq(%0, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %31 = bool.or %29, %30 : i1, i1
      %32 = bool.not %31 : i1
      %33 = cast.tofelt %32 : i1, !felt.type<"bn254">
      constrain.eq %33, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %34 = struct.readm %arg0[@adv_4_1] : <@Main<[]>>, !felt.type<"bn254">
      %35 = bool.cmp eq(%34, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %36 = bool.cmp eq(%34, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %37 = bool.or %35, %36 : i1, i1
      %38 = bool.not %37 : i1
      %39 = cast.tofelt %38 : i1, !felt.type<"bn254">
      constrain.eq %39, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %40 = struct.readm %arg0[@adv_5_1] : <@Main<[]>>, !felt.type<"bn254">
      %41 = bool.cmp eq(%40, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %42 = bool.cmp eq(%40, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %43 = bool.or %41, %42 : i1, i1
      %44 = bool.not %43 : i1
      %45 = cast.tofelt %44 : i1, !felt.type<"bn254">
      constrain.eq %45, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %46 = struct.readm %arg0[@adv_5_2] : <@Main<[]>>, !felt.type<"bn254">
      %47 = bool.cmp eq(%46, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %48 = bool.cmp eq(%46, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %49 = bool.or %47, %48 : i1, i1
      %50 = bool.not %49 : i1
      %51 = cast.tofelt %50 : i1, !felt.type<"bn254">
      constrain.eq %51, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %52 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %53 = bool.cmp eq(%52, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %54 = struct.readm %arg0[@adv_1_3] : <@Main<[]>>, !felt.type<"bn254">
      %55 = bool.cmp eq(%54, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %56 = bool.and %53, %55 : i1, i1
      %57 = bool.cmp eq(%52, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %58 = bool.cmp eq(%54, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %59 = bool.and %57, %58 : i1, i1
      %60 = bool.or %56, %59 : i1, i1
      %61 = bool.not %60 : i1
      %62 = cast.tofelt %61 : i1, !felt.type<"bn254">
      constrain.eq %62, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %63 = struct.readm %arg0[@adv_2_3] : <@Main<[]>>, !felt.type<"bn254">
      %64 = bool.cmp eq(%63, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %65 = struct.readm %arg0[@adv_3_3] : <@Main<[]>>, !felt.type<"bn254">
      %66 = bool.cmp eq(%65, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %67 = bool.and %64, %66 : i1, i1
      %68 = bool.cmp eq(%63, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %69 = bool.cmp eq(%65, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %70 = bool.and %68, %69 : i1, i1
      %71 = bool.or %67, %70 : i1, i1
      %72 = bool.not %71 : i1
      %73 = cast.tofelt %72 : i1, !felt.type<"bn254">
      constrain.eq %73, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %74 = struct.readm %arg0[@adv_4_3] : <@Main<[]>>, !felt.type<"bn254">
      %75 = bool.cmp eq(%74, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %76 = bool.cmp eq(%74, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %77 = bool.or %75, %76 : i1, i1
      %78 = bool.not %77 : i1
      %79 = cast.tofelt %78 : i1, !felt.type<"bn254">
      constrain.eq %79, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %80 = struct.readm %arg0[@adv_5_3] : <@Main<[]>>, !felt.type<"bn254">
      %81 = bool.cmp eq(%80, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %82 = bool.cmp eq(%80, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %83 = bool.or %81, %82 : i1, i1
      %84 = bool.not %83 : i1
      %85 = cast.tofelt %84 : i1, !felt.type<"bn254">
      constrain.eq %85, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %86 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %87 = bool.cmp eq(%86, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %88 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %89 = bool.cmp eq(%88, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %90 = bool.and %87, %89 : i1, i1
      %91 = bool.cmp eq(%86, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %92 = bool.cmp eq(%88, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %93 = bool.and %91, %92 : i1, i1
      %94 = bool.or %90, %93 : i1, i1
      %95 = bool.not %94 : i1
      %96 = cast.tofelt %95 : i1, !felt.type<"bn254">
      constrain.eq %96, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %97 = struct.readm %arg0[@adv_2_4] : <@Main<[]>>, !felt.type<"bn254">
      %98 = bool.cmp eq(%97, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %99 = struct.readm %arg0[@adv_3_4] : <@Main<[]>>, !felt.type<"bn254">
      %100 = bool.cmp eq(%99, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %101 = bool.and %98, %100 : i1, i1
      %102 = bool.cmp eq(%97, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %103 = bool.cmp eq(%99, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %104 = bool.and %102, %103 : i1, i1
      %105 = bool.or %101, %104 : i1, i1
      %106 = bool.not %105 : i1
      %107 = cast.tofelt %106 : i1, !felt.type<"bn254">
      constrain.eq %107, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %108 = struct.readm %arg0[@adv_5_4] : <@Main<[]>>, !felt.type<"bn254">
      %109 = bool.cmp eq(%108, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %110 = bool.cmp eq(%108, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %111 = bool.or %109, %110 : i1, i1
      %112 = bool.not %111 : i1
      %113 = cast.tofelt %112 : i1, !felt.type<"bn254">
      constrain.eq %113, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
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
