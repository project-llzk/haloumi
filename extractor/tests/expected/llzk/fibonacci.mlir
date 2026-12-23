module attributes {llzk.lang = "halo2", llzk.main = !struct.type<@Main<[]>>} {
  struct.def @Main {
    struct.member @out_0 : !felt.type<"bn254"> {llzk.pub}
    function.def @compute(%arg0: !felt.type<"bn254"> {llzk.pub = #llzk.pub}, %arg1: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) -> !struct.type<@Main<[]>> attributes {function.allow_non_native_field_ops, function.allow_witness} {
      %self = struct.new : <@Main<[]>>
      function.return %self : !struct.type<@Main<[]>>
    }
    function.def @constrain(%arg0: !struct.type<@Main<[]>>, %arg1: !felt.type<"bn254"> {llzk.pub = #llzk.pub}, %arg2: !felt.type<"bn254"> {llzk.pub = #llzk.pub}) attributes {function.allow_constraint, function.allow_non_native_field_ops, function.allow_verif_ops} {
      %0 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %1 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %2 = felt.add %0, %1 : !felt.type<"bn254">, !felt.type<"bn254">
      %3 = struct.readm %arg0[@adv_2_0] : <@Main<[]>>, !felt.type<"bn254">
      %4 = felt.neg %3 : !felt.type<"bn254">
      %5 = felt.add %2, %4 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0 = felt.const  0 : <"bn254">
      constrain.eq %5, %felt_const_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %6 = struct.readm %arg0[@adv_0_1] : <@Main<[]>>, !felt.type<"bn254">
      %7 = struct.readm %arg0[@adv_1_1] : <@Main<[]>>, !felt.type<"bn254">
      %8 = felt.add %6, %7 : !felt.type<"bn254">, !felt.type<"bn254">
      %9 = struct.readm %arg0[@adv_2_1] : <@Main<[]>>, !felt.type<"bn254">
      %10 = felt.neg %9 : !felt.type<"bn254">
      %11 = felt.add %8, %10 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_0 = felt.const  0 : <"bn254">
      constrain.eq %11, %felt_const_0_0 : !felt.type<"bn254">, !felt.type<"bn254">
      %12 = struct.readm %arg0[@adv_0_2] : <@Main<[]>>, !felt.type<"bn254">
      %13 = struct.readm %arg0[@adv_1_2] : <@Main<[]>>, !felt.type<"bn254">
      %14 = felt.add %12, %13 : !felt.type<"bn254">, !felt.type<"bn254">
      %15 = struct.readm %arg0[@adv_2_2] : <@Main<[]>>, !felt.type<"bn254">
      %16 = felt.neg %15 : !felt.type<"bn254">
      %17 = felt.add %14, %16 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_1 = felt.const  0 : <"bn254">
      constrain.eq %17, %felt_const_0_1 : !felt.type<"bn254">, !felt.type<"bn254">
      %18 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %19 = struct.readm %arg0[@adv_1_3] : <@Main<[]>>, !felt.type<"bn254">
      %20 = felt.add %18, %19 : !felt.type<"bn254">, !felt.type<"bn254">
      %21 = struct.readm %arg0[@adv_2_3] : <@Main<[]>>, !felt.type<"bn254">
      %22 = felt.neg %21 : !felt.type<"bn254">
      %23 = felt.add %20, %22 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_2 = felt.const  0 : <"bn254">
      constrain.eq %23, %felt_const_0_2 : !felt.type<"bn254">, !felt.type<"bn254">
      %24 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %25 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %26 = felt.add %24, %25 : !felt.type<"bn254">, !felt.type<"bn254">
      %27 = struct.readm %arg0[@adv_2_4] : <@Main<[]>>, !felt.type<"bn254">
      %28 = felt.neg %27 : !felt.type<"bn254">
      %29 = felt.add %26, %28 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_3 = felt.const  0 : <"bn254">
      constrain.eq %29, %felt_const_0_3 : !felt.type<"bn254">, !felt.type<"bn254">
      %30 = struct.readm %arg0[@adv_0_5] : <@Main<[]>>, !felt.type<"bn254">
      %31 = struct.readm %arg0[@adv_1_5] : <@Main<[]>>, !felt.type<"bn254">
      %32 = felt.add %30, %31 : !felt.type<"bn254">, !felt.type<"bn254">
      %33 = struct.readm %arg0[@adv_2_5] : <@Main<[]>>, !felt.type<"bn254">
      %34 = felt.neg %33 : !felt.type<"bn254">
      %35 = felt.add %32, %34 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_4 = felt.const  0 : <"bn254">
      constrain.eq %35, %felt_const_0_4 : !felt.type<"bn254">, !felt.type<"bn254">
      %36 = struct.readm %arg0[@adv_0_6] : <@Main<[]>>, !felt.type<"bn254">
      %37 = struct.readm %arg0[@adv_1_6] : <@Main<[]>>, !felt.type<"bn254">
      %38 = felt.add %36, %37 : !felt.type<"bn254">, !felt.type<"bn254">
      %39 = struct.readm %arg0[@adv_2_6] : <@Main<[]>>, !felt.type<"bn254">
      %40 = felt.neg %39 : !felt.type<"bn254">
      %41 = felt.add %38, %40 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_5 = felt.const  0 : <"bn254">
      constrain.eq %41, %felt_const_0_5 : !felt.type<"bn254">, !felt.type<"bn254">
      %42 = struct.readm %arg0[@adv_0_7] : <@Main<[]>>, !felt.type<"bn254">
      %43 = struct.readm %arg0[@adv_1_7] : <@Main<[]>>, !felt.type<"bn254">
      %44 = felt.add %42, %43 : !felt.type<"bn254">, !felt.type<"bn254">
      %45 = struct.readm %arg0[@adv_2_7] : <@Main<[]>>, !felt.type<"bn254">
      %46 = felt.neg %45 : !felt.type<"bn254">
      %47 = felt.add %44, %46 : !felt.type<"bn254">, !felt.type<"bn254">
      %felt_const_0_6 = felt.const  0 : <"bn254">
      constrain.eq %47, %felt_const_0_6 : !felt.type<"bn254">, !felt.type<"bn254">
      %48 = struct.readm %arg0[@adv_0_0] : <@Main<[]>>, !felt.type<"bn254">
      %49 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %48, %49 : !felt.type<"bn254">, !felt.type<"bn254">
      %50 = struct.readm %arg0[@adv_0_1] : <@Main<[]>>, !felt.type<"bn254">
      %51 = struct.readm %arg0[@adv_3_1] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %50, %51 : !felt.type<"bn254">, !felt.type<"bn254">
      %52 = struct.readm %arg0[@adv_0_2] : <@Main<[]>>, !felt.type<"bn254">
      %53 = struct.readm %arg0[@adv_2_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %52, %53 : !felt.type<"bn254">, !felt.type<"bn254">
      %54 = struct.readm %arg0[@adv_0_3] : <@Main<[]>>, !felt.type<"bn254">
      %55 = struct.readm %arg0[@adv_2_1] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %54, %55 : !felt.type<"bn254">, !felt.type<"bn254">
      %56 = struct.readm %arg0[@adv_0_4] : <@Main<[]>>, !felt.type<"bn254">
      %57 = struct.readm %arg0[@adv_2_2] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %56, %57 : !felt.type<"bn254">, !felt.type<"bn254">
      %58 = struct.readm %arg0[@adv_0_5] : <@Main<[]>>, !felt.type<"bn254">
      %59 = struct.readm %arg0[@adv_2_3] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %58, %59 : !felt.type<"bn254">, !felt.type<"bn254">
      %60 = struct.readm %arg0[@adv_0_6] : <@Main<[]>>, !felt.type<"bn254">
      %61 = struct.readm %arg0[@adv_2_4] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %60, %61 : !felt.type<"bn254">, !felt.type<"bn254">
      %62 = struct.readm %arg0[@adv_0_7] : <@Main<[]>>, !felt.type<"bn254">
      %63 = struct.readm %arg0[@adv_2_5] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %62, %63 : !felt.type<"bn254">, !felt.type<"bn254">
      %64 = struct.readm %arg0[@adv_1_0] : <@Main<[]>>, !felt.type<"bn254">
      %65 = struct.readm %arg0[@adv_3_1] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %64, %65 : !felt.type<"bn254">, !felt.type<"bn254">
      %66 = struct.readm %arg0[@adv_1_1] : <@Main<[]>>, !felt.type<"bn254">
      %67 = struct.readm %arg0[@adv_2_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %66, %67 : !felt.type<"bn254">, !felt.type<"bn254">
      %68 = struct.readm %arg0[@adv_1_2] : <@Main<[]>>, !felt.type<"bn254">
      %69 = struct.readm %arg0[@adv_2_1] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %68, %69 : !felt.type<"bn254">, !felt.type<"bn254">
      %70 = struct.readm %arg0[@adv_1_3] : <@Main<[]>>, !felt.type<"bn254">
      %71 = struct.readm %arg0[@adv_2_2] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %70, %71 : !felt.type<"bn254">, !felt.type<"bn254">
      %72 = struct.readm %arg0[@adv_1_4] : <@Main<[]>>, !felt.type<"bn254">
      %73 = struct.readm %arg0[@adv_2_3] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %72, %73 : !felt.type<"bn254">, !felt.type<"bn254">
      %74 = struct.readm %arg0[@adv_1_5] : <@Main<[]>>, !felt.type<"bn254">
      %75 = struct.readm %arg0[@adv_2_4] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %74, %75 : !felt.type<"bn254">, !felt.type<"bn254">
      %76 = struct.readm %arg0[@adv_1_6] : <@Main<[]>>, !felt.type<"bn254">
      %77 = struct.readm %arg0[@adv_2_5] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %76, %77 : !felt.type<"bn254">, !felt.type<"bn254">
      %78 = struct.readm %arg0[@adv_1_7] : <@Main<[]>>, !felt.type<"bn254">
      %79 = struct.readm %arg0[@adv_2_6] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %78, %79 : !felt.type<"bn254">, !felt.type<"bn254">
      %80 = struct.readm %arg0[@adv_2_7] : <@Main<[]>>, !felt.type<"bn254">
      %81 = struct.readm %arg0[@out_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %80, %81 : !felt.type<"bn254">, !felt.type<"bn254">
      %82 = struct.readm %arg0[@adv_3_0] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %82, %arg1 : !felt.type<"bn254">, !felt.type<"bn254">
      %83 = struct.readm %arg0[@adv_3_1] : <@Main<[]>>, !felt.type<"bn254">
      constrain.eq %83, %arg2 : !felt.type<"bn254">, !felt.type<"bn254">
      function.return
    }
    struct.member @adv_0_0 : !felt.type<"bn254">
    struct.member @adv_1_0 : !felt.type<"bn254">
    struct.member @adv_2_0 : !felt.type<"bn254">
    struct.member @adv_0_1 : !felt.type<"bn254">
    struct.member @adv_1_1 : !felt.type<"bn254">
    struct.member @adv_2_1 : !felt.type<"bn254">
    struct.member @adv_0_2 : !felt.type<"bn254">
    struct.member @adv_1_2 : !felt.type<"bn254">
    struct.member @adv_2_2 : !felt.type<"bn254">
    struct.member @adv_0_3 : !felt.type<"bn254">
    struct.member @adv_1_3 : !felt.type<"bn254">
    struct.member @adv_2_3 : !felt.type<"bn254">
    struct.member @adv_0_4 : !felt.type<"bn254">
    struct.member @adv_1_4 : !felt.type<"bn254">
    struct.member @adv_2_4 : !felt.type<"bn254">
    struct.member @adv_0_5 : !felt.type<"bn254">
    struct.member @adv_1_5 : !felt.type<"bn254">
    struct.member @adv_2_5 : !felt.type<"bn254">
    struct.member @adv_0_6 : !felt.type<"bn254">
    struct.member @adv_1_6 : !felt.type<"bn254">
    struct.member @adv_2_6 : !felt.type<"bn254">
    struct.member @adv_0_7 : !felt.type<"bn254">
    struct.member @adv_1_7 : !felt.type<"bn254">
    struct.member @adv_2_7 : !felt.type<"bn254">
    struct.member @adv_3_0 : !felt.type<"bn254">
    struct.member @adv_3_1 : !felt.type<"bn254">
  }
}
