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
      %3 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7 = felt.const  7 : <"bn254">
      %4 = bool.cmp eq(%3, %felt_const_7) : !felt.type<"bn254">, !felt.type<"bn254">
      %5 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11 = felt.const  11 : <"bn254">
      %6 = bool.cmp eq(%5, %felt_const_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %7 = bool.and %4, %6 : i1, i1
      %8 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13 = felt.const  13 : <"bn254">
      %9 = bool.cmp eq(%8, %felt_const_13) : !felt.type<"bn254">, !felt.type<"bn254">
      %10 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17 = felt.const  17 : <"bn254">
      %11 = bool.cmp eq(%10, %felt_const_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %12 = bool.and %9, %11 : i1, i1
      %13 = bool.or %7, %12 : i1, i1
      %14 = bool.not %13 : i1
      %15 = cast.tofelt %14 : i1, !felt.type<"bn254">
      %felt_const_0 = felt.const  0 : <"bn254">
      constrain.eq %15, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %16 = struct.readm %arg0[@adv_2_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_0 = felt.const  7 : <"bn254">
      %17 = bool.cmp eq(%16, %felt_const_7_0) : !felt.type<"bn254">, !felt.type<"bn254">
      %18 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_1 = felt.const  11 : <"bn254">
      %19 = bool.cmp eq(%18, %felt_const_11_1) : !felt.type<"bn254">, !felt.type<"bn254">
      %20 = bool.and %17, %19 : i1, i1
      %21 = struct.readm %arg0[@adv_2_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_2 = felt.const  13 : <"bn254">
      %22 = bool.cmp eq(%21, %felt_const_13_2) : !felt.type<"bn254">, !felt.type<"bn254">
      %23 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_3 = felt.const  17 : <"bn254">
      %24 = bool.cmp eq(%23, %felt_const_17_3) : !felt.type<"bn254">, !felt.type<"bn254">
      %25 = bool.and %22, %24 : i1, i1
      %26 = bool.or %20, %25 : i1, i1
      %27 = bool.not %26 : i1
      %28 = cast.tofelt %27 : i1, !felt.type<"bn254">
      %felt_const_0_4 = felt.const  0 : <"bn254">
      constrain.eq %28, %felt_const_0_4 : !felt.type<"bn254">, !felt.type<"bn254">
      %29 = struct.readm %arg0[@adv_5_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_5 = felt.const  11 : <"bn254">
      %30 = bool.cmp eq(%29, %felt_const_11_5) : !felt.type<"bn254">, !felt.type<"bn254">
      %31 = struct.readm %arg0[@adv_5_0] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_6 = felt.const  17 : <"bn254">
      %32 = bool.cmp eq(%31, %felt_const_17_6) : !felt.type<"bn254">, !felt.type<"bn254">
      %33 = bool.or %30, %32 : i1, i1
      %34 = bool.not %33 : i1
      %35 = cast.tofelt %34 : i1, !felt.type<"bn254">
      %felt_const_0_7 = felt.const  0 : <"bn254">
      constrain.eq %35, %felt_const_0_7 : !felt.type<"bn254">, !felt.type<"bn254">
      %36 = struct.readm %arg0[@adv_4_1] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_8 = felt.const  7 : <"bn254">
      %37 = bool.cmp eq(%36, %felt_const_7_8) : !felt.type<"bn254">, !felt.type<"bn254">
      %38 = struct.readm %arg0[@adv_4_1] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_9 = felt.const  13 : <"bn254">
      %39 = bool.cmp eq(%38, %felt_const_13_9) : !felt.type<"bn254">, !felt.type<"bn254">
      %40 = bool.or %37, %39 : i1, i1
      %41 = bool.not %40 : i1
      %42 = cast.tofelt %41 : i1, !felt.type<"bn254">
      %felt_const_0_10 = felt.const  0 : <"bn254">
      constrain.eq %42, %felt_const_0_10 : !felt.type<"bn254">, !felt.type<"bn254">
      %43 = struct.readm %arg0[@adv_5_1] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_11 = felt.const  11 : <"bn254">
      %44 = bool.cmp eq(%43, %felt_const_11_11) : !felt.type<"bn254">, !felt.type<"bn254">
      %45 = struct.readm %arg0[@adv_5_1] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_12 = felt.const  17 : <"bn254">
      %46 = bool.cmp eq(%45, %felt_const_17_12) : !felt.type<"bn254">, !felt.type<"bn254">
      %47 = bool.or %44, %46 : i1, i1
      %48 = bool.not %47 : i1
      %49 = cast.tofelt %48 : i1, !felt.type<"bn254">
      %felt_const_0_13 = felt.const  0 : <"bn254">
      constrain.eq %49, %felt_const_0_13 : !felt.type<"bn254">, !felt.type<"bn254">
      %50 = struct.readm %arg0[@adv_5_2] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_14 = felt.const  11 : <"bn254">
      %51 = bool.cmp eq(%50, %felt_const_11_14) : !felt.type<"bn254">, !felt.type<"bn254">
      %52 = struct.readm %arg0[@adv_5_2] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_15 = felt.const  17 : <"bn254">
      %53 = bool.cmp eq(%52, %felt_const_17_15) : !felt.type<"bn254">, !felt.type<"bn254">
      %54 = bool.or %51, %53 : i1, i1
      %55 = bool.not %54 : i1
      %56 = cast.tofelt %55 : i1, !felt.type<"bn254">
      %felt_const_0_16 = felt.const  0 : <"bn254">
      constrain.eq %56, %felt_const_0_16 : !felt.type<"bn254">, !felt.type<"bn254">
      %57 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_17 = felt.const  7 : <"bn254">
      %58 = bool.cmp eq(%57, %felt_const_7_17) : !felt.type<"bn254">, !felt.type<"bn254">
      %59 = struct.readm %arg0[@adv_1_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_18 = felt.const  11 : <"bn254">
      %60 = bool.cmp eq(%59, %felt_const_11_18) : !felt.type<"bn254">, !felt.type<"bn254">
      %61 = bool.and %58, %60 : i1, i1
      %62 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_19 = felt.const  13 : <"bn254">
      %63 = bool.cmp eq(%62, %felt_const_13_19) : !felt.type<"bn254">, !felt.type<"bn254">
      %64 = struct.readm %arg0[@adv_1_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_20 = felt.const  17 : <"bn254">
      %65 = bool.cmp eq(%64, %felt_const_17_20) : !felt.type<"bn254">, !felt.type<"bn254">
      %66 = bool.and %63, %65 : i1, i1
      %67 = bool.or %61, %66 : i1, i1
      %68 = bool.not %67 : i1
      %69 = cast.tofelt %68 : i1, !felt.type<"bn254">
      %felt_const_0_21 = felt.const  0 : <"bn254">
      constrain.eq %69, %felt_const_0_21 : !felt.type<"bn254">, !felt.type<"bn254">
      %70 = struct.readm %arg0[@adv_2_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_22 = felt.const  7 : <"bn254">
      %71 = bool.cmp eq(%70, %felt_const_7_22) : !felt.type<"bn254">, !felt.type<"bn254">
      %72 = struct.readm %arg0[@adv_3_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_23 = felt.const  11 : <"bn254">
      %73 = bool.cmp eq(%72, %felt_const_11_23) : !felt.type<"bn254">, !felt.type<"bn254">
      %74 = bool.and %71, %73 : i1, i1
      %75 = struct.readm %arg0[@adv_2_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_24 = felt.const  13 : <"bn254">
      %76 = bool.cmp eq(%75, %felt_const_13_24) : !felt.type<"bn254">, !felt.type<"bn254">
      %77 = struct.readm %arg0[@adv_3_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_25 = felt.const  17 : <"bn254">
      %78 = bool.cmp eq(%77, %felt_const_17_25) : !felt.type<"bn254">, !felt.type<"bn254">
      %79 = bool.and %76, %78 : i1, i1
      %80 = bool.or %74, %79 : i1, i1
      %81 = bool.not %80 : i1
      %82 = cast.tofelt %81 : i1, !felt.type<"bn254">
      %felt_const_0_26 = felt.const  0 : <"bn254">
      constrain.eq %82, %felt_const_0_26 : !felt.type<"bn254">, !felt.type<"bn254">
      %83 = struct.readm %arg0[@adv_4_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_27 = felt.const  7 : <"bn254">
      %84 = bool.cmp eq(%83, %felt_const_7_27) : !felt.type<"bn254">, !felt.type<"bn254">
      %85 = struct.readm %arg0[@adv_4_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_28 = felt.const  13 : <"bn254">
      %86 = bool.cmp eq(%85, %felt_const_13_28) : !felt.type<"bn254">, !felt.type<"bn254">
      %87 = bool.or %84, %86 : i1, i1
      %88 = bool.not %87 : i1
      %89 = cast.tofelt %88 : i1, !felt.type<"bn254">
      %felt_const_0_29 = felt.const  0 : <"bn254">
      constrain.eq %89, %felt_const_0_29 : !felt.type<"bn254">, !felt.type<"bn254">
      %90 = struct.readm %arg0[@adv_5_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_30 = felt.const  11 : <"bn254">
      %91 = bool.cmp eq(%90, %felt_const_11_30) : !felt.type<"bn254">, !felt.type<"bn254">
      %92 = struct.readm %arg0[@adv_5_3] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_31 = felt.const  17 : <"bn254">
      %93 = bool.cmp eq(%92, %felt_const_17_31) : !felt.type<"bn254">, !felt.type<"bn254">
      %94 = bool.or %91, %93 : i1, i1
      %95 = bool.not %94 : i1
      %96 = cast.tofelt %95 : i1, !felt.type<"bn254">
      %felt_const_0_32 = felt.const  0 : <"bn254">
      constrain.eq %96, %felt_const_0_32 : !felt.type<"bn254">, !felt.type<"bn254">
      %97 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_33 = felt.const  7 : <"bn254">
      %98 = bool.cmp eq(%97, %felt_const_7_33) : !felt.type<"bn254">, !felt.type<"bn254">
      %99 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_34 = felt.const  11 : <"bn254">
      %100 = bool.cmp eq(%99, %felt_const_11_34) : !felt.type<"bn254">, !felt.type<"bn254">
      %101 = bool.and %98, %100 : i1, i1
      %102 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_35 = felt.const  13 : <"bn254">
      %103 = bool.cmp eq(%102, %felt_const_13_35) : !felt.type<"bn254">, !felt.type<"bn254">
      %104 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_36 = felt.const  17 : <"bn254">
      %105 = bool.cmp eq(%104, %felt_const_17_36) : !felt.type<"bn254">, !felt.type<"bn254">
      %106 = bool.and %103, %105 : i1, i1
      %107 = bool.or %101, %106 : i1, i1
      %108 = bool.not %107 : i1
      %109 = cast.tofelt %108 : i1, !felt.type<"bn254">
      %felt_const_0_37 = felt.const  0 : <"bn254">
      constrain.eq %109, %felt_const_0_37 : !felt.type<"bn254">, !felt.type<"bn254">
      %110 = struct.readm %arg0[@adv_2_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_7_38 = felt.const  7 : <"bn254">
      %111 = bool.cmp eq(%110, %felt_const_7_38) : !felt.type<"bn254">, !felt.type<"bn254">
      %112 = struct.readm %arg0[@adv_3_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_39 = felt.const  11 : <"bn254">
      %113 = bool.cmp eq(%112, %felt_const_11_39) : !felt.type<"bn254">, !felt.type<"bn254">
      %114 = bool.and %111, %113 : i1, i1
      %115 = struct.readm %arg0[@adv_2_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_13_40 = felt.const  13 : <"bn254">
      %116 = bool.cmp eq(%115, %felt_const_13_40) : !felt.type<"bn254">, !felt.type<"bn254">
      %117 = struct.readm %arg0[@adv_3_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_41 = felt.const  17 : <"bn254">
      %118 = bool.cmp eq(%117, %felt_const_17_41) : !felt.type<"bn254">, !felt.type<"bn254">
      %119 = bool.and %116, %118 : i1, i1
      %120 = bool.or %114, %119 : i1, i1
      %121 = bool.not %120 : i1
      %122 = cast.tofelt %121 : i1, !felt.type<"bn254">
      %felt_const_0_42 = felt.const  0 : <"bn254">
      constrain.eq %122, %felt_const_0_42 : !felt.type<"bn254">, !felt.type<"bn254">
      %123 = struct.readm %arg0[@adv_5_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_11_43 = felt.const  11 : <"bn254">
      %124 = bool.cmp eq(%123, %felt_const_11_43) : !felt.type<"bn254">, !felt.type<"bn254">
      %125 = struct.readm %arg0[@adv_5_4] : <@Main<[]>>, !felt.type<"bn254">
      %felt_const_17_44 = felt.const  17 : <"bn254">
      %126 = bool.cmp eq(%125, %felt_const_17_44) : !felt.type<"bn254">, !felt.type<"bn254">
      %127 = bool.or %124, %126 : i1, i1
      %128 = bool.not %127 : i1
      %129 = cast.tofelt %128 : i1, !felt.type<"bn254">
      %felt_const_0_45 = felt.const  0 : <"bn254">
      constrain.eq %129, %felt_const_0_45 : !felt.type<"bn254">, !felt.type<"bn254">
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
