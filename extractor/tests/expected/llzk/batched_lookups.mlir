module attributes {llzk.lang = "halo2", llzk.main = !struct.type<@Main<[]>>} {
  struct.def @Main {
    function.def @compute(%arg0: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) -> !struct.type<@Main<[]>> attributes {function.allow_non_native_field_ops, function.allow_witness} {
      %self = struct.new : <@Main<[]>>
      function.return %self : !struct.type<@Main<[]>>
    }
    function.def @constrain(%arg0: !struct.type<@Main<[]>>, %arg1: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) attributes {function.allow_constraint, function.allow_non_native_field_ops, function.allow_verif_ops} {
      %0 = struct.readm %arg0[@adv_5_0] : <@Main<[]>>, !felt.type<"bn254">
      %1 = struct.readm %arg0[@adv_6_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %0, %1 : !felt.type<"bn254">, !felt.type<"bn254">
      %2 = struct.readm %arg0[@adv_6_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %2, %arg1 : !felt.type<"bn254">, !felt.type<"bn254">
      %3 = struct.readm %arg0[@adv_5_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11 = felt.const  11 : <"bn254">
      %4 = bool.cmp eq(%3, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %5 = struct.readm %arg0[@adv_5_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17 = felt.const  17 : <"bn254">
      %6 = bool.cmp eq(%5, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %7 = bool.or %4, %6 : i1, i1
      %8 = bool.not %7 : i1
      %9 = cast.tofelt %8 : i1, !felt.type<"bn254">
      %felt_const_0 = felt.const  0 : <"bn254">
      constrain.eq %9, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %10 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7 = felt.const  7 : <"bn254">
      %11 = bool.cmp eq(%10, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %12 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_0 = felt.const  11 : <"bn254">
      %13 = bool.cmp eq(%12, %felt_const_11_0) : !felt.type<"bn254">, !felt.type<"bn254">
      %14 = bool.and %11, %13 : i1, i1
      %15 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13 = felt.const  13 : <"bn254">
      %16 = bool.cmp eq(%15, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %17 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_1 = felt.const  17 : <"bn254">
      %18 = bool.cmp eq(%17, %felt_const_17_1) : !felt.type<"bn254">, !felt.type<"bn254">
      %19 = bool.and %16, %18 : i1, i1
      %20 = bool.or %14, %19 : i1, i1
      %21 = bool.not %20 : i1
      %22 = cast.tofelt %21 : i1, !felt.type<"bn254">
      %felt_const_0_2 = felt.const  0 : <"bn254">
      constrain.eq %22, %felt_const_0_2 : !felt.type<"bn254">, !felt.type<"bn254">
      %23 = struct.readm %arg0[@adv_2_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_3 = felt.const  7 : <"bn254">
      %24 = bool.cmp eq(%23, %felt_const_7_3) : !felt.type<"bn254">, !felt.type<"bn254">
      %25 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_4 = felt.const  11 : <"bn254">
      %26 = bool.cmp eq(%25, %felt_const_11_4) : !felt.type<"bn254">, !felt.type<"bn254">
      %27 = bool.and %24, %26 : i1, i1
      %28 = struct.readm %arg0[@adv_2_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_5 = felt.const  13 : <"bn254">
      %29 = bool.cmp eq(%28, %felt_const_13_5) : !felt.type<"bn254">, !felt.type<"bn254">
      %30 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_6 = felt.const  17 : <"bn254">
      %31 = bool.cmp eq(%30, %felt_const_17_6) : !felt.type<"bn254">, !felt.type<"bn254">
      %32 = bool.and %29, %31 : i1, i1
      %33 = bool.or %27, %32 : i1, i1
      %34 = bool.not %33 : i1
      %35 = cast.tofelt %34 : i1, !felt.type<"bn254">
      %felt_const_0_7 = felt.const  0 : <"bn254">
      constrain.eq %35, %felt_const_0_7 : !felt.type<"bn254">, !felt.type<"bn254">
      %36 = struct.readm %arg0[@adv_5_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_8 = felt.const  11 : <"bn254">
      %37 = bool.cmp eq(%36, %felt_const_11_8) : !felt.type<"bn254">, !felt.type<"bn254">
      %38 = struct.readm %arg0[@adv_5_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_9 = felt.const  17 : <"bn254">
      %39 = bool.cmp eq(%38, %felt_const_17_9) : !felt.type<"bn254">, !felt.type<"bn254">
      %40 = bool.or %37, %39 : i1, i1
      %41 = bool.not %40 : i1
      %42 = cast.tofelt %41 : i1, !felt.type<"bn254">
      %felt_const_0_10 = felt.const  0 : <"bn254">
      constrain.eq %42, %felt_const_0_10 : !felt.type<"bn254">, !felt.type<"bn254">
      %43 = struct.readm %arg0[@adv_4_1] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_11 = felt.const  7 : <"bn254">
      %44 = bool.cmp eq(%43, %felt_const_7_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %45 = struct.readm %arg0[@adv_4_1] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_12 = felt.const  13 : <"bn254">
      %46 = bool.cmp eq(%45, %felt_const_13_12) : !felt.type<"bn254">, !felt.type<"bn254">
      %47 = bool.or %44, %46 : i1, i1
      %48 = bool.not %47 : i1
      %49 = cast.tofelt %48 : i1, !felt.type<"bn254">
      %felt_const_0_13 = felt.const  0 : <"bn254">
      constrain.eq %49, %felt_const_0_13 : !felt.type<"bn254">, !felt.type<"bn254">
      %50 = struct.readm %arg0[@adv_5_1] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_14 = felt.const  11 : <"bn254">
      %51 = bool.cmp eq(%50, %felt_const_11_14) : !felt.type<"bn254">, !felt.type<"bn254">
      %52 = struct.readm %arg0[@adv_5_1] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_15 = felt.const  17 : <"bn254">
      %53 = bool.cmp eq(%52, %felt_const_17_15) : !felt.type<"bn254">, !felt.type<"bn254">
      %54 = bool.or %51, %53 : i1, i1
      %55 = bool.not %54 : i1
      %56 = cast.tofelt %55 : i1, !felt.type<"bn254">
      %felt_const_0_16 = felt.const  0 : <"bn254">
      constrain.eq %56, %felt_const_0_16 : !felt.type<"bn254">, !felt.type<"bn254">
      %57 = struct.readm %arg0[@adv_5_2] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_17 = felt.const  11 : <"bn254">
      %58 = bool.cmp eq(%57, %felt_const_11_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %59 = struct.readm %arg0[@adv_5_2] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_18 = felt.const  17 : <"bn254">
      %60 = bool.cmp eq(%59, %felt_const_17_18) : !felt.type<"bn254">, !felt.type<"bn254">
      %61 = bool.or %58, %60 : i1, i1
      %62 = bool.not %61 : i1
      %63 = cast.tofelt %62 : i1, !felt.type<"bn254">
      %felt_const_0_19 = felt.const  0 : <"bn254">
      constrain.eq %63, %felt_const_0_19 : !felt.type<"bn254">, !felt.type<"bn254">
      %64 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_20 = felt.const  7 : <"bn254">
      %65 = bool.cmp eq(%64, %felt_const_7_20) : !felt.type<"bn254">, !felt.type<"bn254">
      %66 = struct.readm %arg0[@adv_1_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_21 = felt.const  11 : <"bn254">
      %67 = bool.cmp eq(%66, %felt_const_11_21) : !felt.type<"bn254">, !felt.type<"bn254">
      %68 = bool.and %65, %67 : i1, i1
      %69 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_22 = felt.const  13 : <"bn254">
      %70 = bool.cmp eq(%69, %felt_const_13_22) : !felt.type<"bn254">, !felt.type<"bn254">
      %71 = struct.readm %arg0[@adv_1_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_23 = felt.const  17 : <"bn254">
      %72 = bool.cmp eq(%71, %felt_const_17_23) : !felt.type<"bn254">, !felt.type<"bn254">
      %73 = bool.and %70, %72 : i1, i1
      %74 = bool.or %68, %73 : i1, i1
      %75 = bool.not %74 : i1
      %76 = cast.tofelt %75 : i1, !felt.type<"bn254">
      %felt_const_0_24 = felt.const  0 : <"bn254">
      constrain.eq %76, %felt_const_0_24 : !felt.type<"bn254">, !felt.type<"bn254">
      %77 = struct.readm %arg0[@adv_2_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_25 = felt.const  7 : <"bn254">
      %78 = bool.cmp eq(%77, %felt_const_7_25) : !felt.type<"bn254">, !felt.type<"bn254">
      %79 = struct.readm %arg0[@adv_3_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_26 = felt.const  11 : <"bn254">
      %80 = bool.cmp eq(%79, %felt_const_11_26) : !felt.type<"bn254">, !felt.type<"bn254">
      %81 = bool.and %78, %80 : i1, i1
      %82 = struct.readm %arg0[@adv_2_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_27 = felt.const  13 : <"bn254">
      %83 = bool.cmp eq(%82, %felt_const_13_27) : !felt.type<"bn254">, !felt.type<"bn254">
      %84 = struct.readm %arg0[@adv_3_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_28 = felt.const  17 : <"bn254">
      %85 = bool.cmp eq(%84, %felt_const_17_28) : !felt.type<"bn254">, !felt.type<"bn254">
      %86 = bool.and %83, %85 : i1, i1
      %87 = bool.or %81, %86 : i1, i1
      %88 = bool.not %87 : i1
      %89 = cast.tofelt %88 : i1, !felt.type<"bn254">
      %felt_const_0_29 = felt.const  0 : <"bn254">
      constrain.eq %89, %felt_const_0_29 : !felt.type<"bn254">, !felt.type<"bn254">
      %90 = struct.readm %arg0[@adv_4_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_30 = felt.const  7 : <"bn254">
      %91 = bool.cmp eq(%90, %felt_const_7_30) : !felt.type<"bn254">, !felt.type<"bn254">
      %92 = struct.readm %arg0[@adv_4_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_31 = felt.const  13 : <"bn254">
      %93 = bool.cmp eq(%92, %felt_const_13_31) : !felt.type<"bn254">, !felt.type<"bn254">
      %94 = bool.or %91, %93 : i1, i1
      %95 = bool.not %94 : i1
      %96 = cast.tofelt %95 : i1, !felt.type<"bn254">
      %felt_const_0_32 = felt.const  0 : <"bn254">
      constrain.eq %96, %felt_const_0_32 : !felt.type<"bn254">, !felt.type<"bn254">
      %97 = struct.readm %arg0[@adv_5_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_33 = felt.const  11 : <"bn254">
      %98 = bool.cmp eq(%97, %felt_const_11_33) : !felt.type<"bn254">, !felt.type<"bn254">
      %99 = struct.readm %arg0[@adv_5_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_34 = felt.const  17 : <"bn254">
      %100 = bool.cmp eq(%99, %felt_const_17_34) : !felt.type<"bn254">, !felt.type<"bn254">
      %101 = bool.or %98, %100 : i1, i1
      %102 = bool.not %101 : i1
      %103 = cast.tofelt %102 : i1, !felt.type<"bn254">
      %felt_const_0_35 = felt.const  0 : <"bn254">
      constrain.eq %103, %felt_const_0_35 : !felt.type<"bn254">, !felt.type<"bn254">
      %104 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_36 = felt.const  7 : <"bn254">
      %105 = bool.cmp eq(%104, %felt_const_7_36) : !felt.type<"bn254">, !felt.type<"bn254">
      %106 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_37 = felt.const  11 : <"bn254">
      %107 = bool.cmp eq(%106, %felt_const_11_37) : !felt.type<"bn254">, !felt.type<"bn254">
      %108 = bool.and %105, %107 : i1, i1
      %109 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_38 = felt.const  13 : <"bn254">
      %110 = bool.cmp eq(%109, %felt_const_13_38) : !felt.type<"bn254">, !felt.type<"bn254">
      %111 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_39 = felt.const  17 : <"bn254">
      %112 = bool.cmp eq(%111, %felt_const_17_39) : !felt.type<"bn254">, !felt.type<"bn254">
      %113 = bool.and %110, %112 : i1, i1
      %114 = bool.or %108, %113 : i1, i1
      %115 = bool.not %114 : i1
      %116 = cast.tofelt %115 : i1, !felt.type<"bn254">
      %felt_const_0_40 = felt.const  0 : <"bn254">
      constrain.eq %116, %felt_const_0_40 : !felt.type<"bn254">, !felt.type<"bn254">
      %117 = struct.readm %arg0[@adv_2_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_41 = felt.const  7 : <"bn254">
      %118 = bool.cmp eq(%117, %felt_const_7_41) : !felt.type<"bn254">, !felt.type<"bn254">
      %119 = struct.readm %arg0[@adv_3_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_42 = felt.const  11 : <"bn254">
      %120 = bool.cmp eq(%119, %felt_const_11_42) : !felt.type<"bn254">, !felt.type<"bn254">
      %121 = bool.and %118, %120 : i1, i1
      %122 = struct.readm %arg0[@adv_2_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_43 = felt.const  13 : <"bn254">
      %123 = bool.cmp eq(%122, %felt_const_13_43) : !felt.type<"bn254">, !felt.type<"bn254">
      %124 = struct.readm %arg0[@adv_3_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_44 = felt.const  17 : <"bn254">
      %125 = bool.cmp eq(%124, %felt_const_17_44) : !felt.type<"bn254">, !felt.type<"bn254">
      %126 = bool.and %123, %125 : i1, i1
      %127 = bool.or %121, %126 : i1, i1
      %128 = bool.not %127 : i1
      %129 = cast.tofelt %128 : i1, !felt.type<"bn254">
      %felt_const_0_45 = felt.const  0 : <"bn254">
      constrain.eq %129, %felt_const_0_45 : !felt.type<"bn254">, !felt.type<"bn254">
      %130 = struct.readm %arg0[@adv_5_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_46 = felt.const  11 : <"bn254">
      %131 = bool.cmp eq(%130, %felt_const_11_46) : !felt.type<"bn254">, !felt.type<"bn254">
      %132 = struct.readm %arg0[@adv_5_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_47 = felt.const  17 : <"bn254">
      %133 = bool.cmp eq(%132, %felt_const_17_47) : !felt.type<"bn254">, !felt.type<"bn254">
      %134 = bool.or %131, %133 : i1, i1
      %135 = bool.not %134 : i1
      %136 = cast.tofelt %135 : i1, !felt.type<"bn254">
      %felt_const_0_48 = felt.const  0 : <"bn254">
      constrain.eq %136, %felt_const_0_48 : !felt.type<"bn254">, !felt.type<"bn254">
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
