#!/bin/bash
# The paper's honesty instrument for the Singer-norm tree.
#
# Trust boundary: the forbidden-token scan is a heuristic over this project's sources; the gate
# assumes the pinned toolchain, Mathlib and lake configuration; it audits only REQUIRED.
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")" || exit 1
LIB="SingerNorm"
REQUIRED="SingerNorm.unitsPow SingerNorm.mem_unitsPow SingerNorm.Aunits SingerNorm.Lunits SingerNorm.Kunits SingerNorm.Aunits_le_Kunits SingerNorm.nu SingerNorm.nu_apply SingerNorm.nu_mem_Kunits SingerNorm.nu_mem_Aunits_of_mem_Lunits SingerNorm.nuBar SingerNorm.nuBar_mk SingerNorm.H SingerNorm.mem_H_iff SingerNorm.mem_fibre_iff SingerNorm.card_pow_eq_one_eq_gcd SingerNorm.card_units SingerNorm.card_roots SingerNorm.card_unitsPow SingerNorm.P SingerNorm.mem_P SingerNorm.Lunits_le_P SingerNorm.arith_mul SingerNorm.arith_two SingerNorm.card_P SingerNorm.card_H_mul SingerNorm.card_H SingerNorm.tr3 SingerNorm.Kset SingerNorm.mem_Kset SingerNorm.add_pow_q SingerNorm.add_pow_q2 SingerNorm.tr3_add SingerNorm.tr3_zero SingerNorm.zero_mem_Kset SingerNorm.one_mem_Kset SingerNorm.add_mem_Kset SingerNorm.mul_mem_Kset SingerNorm.inv_mem_Kset SingerNorm.neg_mem_Kset SingerNorm.Kadd SingerNorm.mem_Kadd SingerNorm.tr3_mem_Kset SingerNorm.tr3_mul SingerNorm.card_Kset SingerNorm.gauss SingerNorm.singer_sum SingerNorm.add_pow_frob SingerNorm.Ksub SingerNorm.mem_Ksub SingerNorm.pow_q_sq SingerNorm.tr2 SingerNorm.norm2 SingerNorm.tr2_add SingerNorm.tr2_mem SingerNorm.norm2_mem SingerNorm.two_ne_zero_of_odd SingerNorm.count_in_Ksub SingerNorm.count_in_K SingerNorm.frob_neg SingerNorm.odd_pow_of_ne_two SingerNorm.half_sq_of_odd SingerNorm.isSquare_of_mem_Ksub SingerNorm.card_fibre SingerNorm.two_pow_frob SingerNorm.normToK SingerNorm.trToK SingerNorm.sum_comp_eq_sum_card_mul SingerNorm.tr2_surj SingerNorm.hasse_davenport_two SingerNorm.tr3Add SingerNorm.tr3Add_apply SingerNorm.card_Kadd SingerNorm.exists_tr3_ne_zero SingerNorm.tr3_surjective_on_Kset SingerNorm.exists_tr3_eq_one SingerNorm.card_ker_tr3 SingerNorm.card_trace_zero_E SingerNorm.card_trace_zero_K SingerNorm.card_traceZero_units SingerNorm.card_line_E SingerNorm.two_le_pow SingerNorm.card_unitsPow_cube SingerNorm.TraceZeroUnits SingerNorm.traceZeroSmul SingerNorm.traceZeroMulAction SingerNorm.card_traceZero_orbits SingerNorm.mulCharFintype SingerNorm.card_mulChar SingerNorm.sum_char_eq_zero SingerNorm.sum_char_one SingerNorm.eq_zero_of_fourier SingerNorm.eq_of_fourier_eq SingerNorm.eq_of_fourier_eq_int SingerNorm.char_sum_fibre SingerNorm.normImage SingerNorm.char_sum_normImage SingerNorm.fourier_at_A SingerNorm.prodCoeff SingerNorm.twoAminusBB SingerNorm.sum_prodCoeff SingerNorm.char_prodCoeff SingerNorm.sum_twoAminusBB SingerNorm.char_twoAminusBB SingerNorm.eq_twoAminusBB SingerNorm.lineB SingerNorm.orbit_eq_of_mk_eq SingerNorm.card_lineB SingerNorm.card_quotient SingerNorm.sum_twoAminusBB_lineB SingerNorm.sum_normImage SingerNorm.pow_three SingerNorm.ksubUnitsEquiv SingerNorm.card_Ksub_cubic SingerNorm.smul_eq_self_imp_one SingerNorm.card_orbit SingerNorm.sum_traceZero_eq_card_mul SingerNorm.sum_traceZero_indicator SingerNorm.sum_orbits_eq_gauss_div SingerNorm.sum_line_K SingerNorm.sum_line_E SingerNorm.line_sum_identity SingerNorm.tr3K SingerNorm.tr3K_apply SingerNorm.FactorsThroughTrace SingerNorm.normE SingerNorm.trE SingerNorm.normE_mul SingerNorm.trE_add SingerNorm.pow_card_six SingerNorm.normE_mem SingerNorm.trE_mem SingerNorm.chiTransport SingerNorm.chiTransport_apply SingerNorm.normE_surjective SingerNorm.chiTransport_ne_one SingerNorm.chiTransport_trivial SingerNorm.psiTransport SingerNorm.psiTransport_apply SingerNorm.trAbs SingerNorm.tr3_trE_eq_trAbs SingerNorm.tr3_B_eq_trAbs SingerNorm.tr_chain SingerNorm.tr2_mem_Kset_m SingerNorm.Kset_three_of_mem SingerNorm.tr2K SingerNorm.tr2K_mem SingerNorm.psiB SingerNorm.psiTransport_factors SingerNorm.gauss_transport SingerNorm.line_sum_identity_transport SingerNorm.chiField SingerNorm.chiField_apply_unit SingerNorm.chiField_trivial SingerNorm.chiField_ne_one SingerNorm.normElement SingerNorm.normClass SingerNorm.chiField_normClass SingerNorm.normElement_val SingerNorm.transCoeff SingerNorm.transCoeff_char SingerNorm.normClass_chiTransport SingerNorm.lineB_sum SingerNorm.transCoeff_char_twoAminusBB SingerNorm.transCoeff_aug SingerNorm.transCoeff_eq_twoAminusBB SingerNorm.mulShift SingerNorm.mulShift_apply SingerNorm.sum_mulShift SingerNorm.mulShift_char SingerNorm.normElement_mul SingerNorm.normClass_mul SingerNorm.transCoeffMul SingerNorm.transCoeffMul_eq SingerNorm.transCoeffMul_eq_mulShift_twoAminusBB SingerNorm.exists_transCoeffMul SingerNorm.conv SingerNorm.conv_apply SingerNorm.sum_conv SingerNorm.conv_char SingerNorm.exists_zeroOne_of_two_values SingerNorm.valuation_arithmetic SingerNorm.transCoeffInv SingerNorm.lineCount SingerNorm.lineCount_eq_count SingerNorm.char_lineCount SingerNorm.congruence_final SingerNorm.not_p_dvd_card SingerNorm.card_coprime_p SingerNorm.padic_step SingerNorm.padic_step_div SingerNorm.ceil_half_le SingerNorm.half_le_of_two_mul SingerNorm.padic_step_core SingerNorm.separable_cyclotomic_zmod SingerNorm.squarefree_cyclotomic_zmod SingerNorm.heightOneVal SingerNorm.heightOneVal_mul SingerNorm.heightOneVal_nonneg SingerNorm.heightOneVal_zero SingerNorm.padic_step_dedekind"
SOURCES="$(find $LIB -name '*.lean' | sort | tr '\n' ' ') $LIB.lean"
[ -e .lake/packages/mathlib ] || lake exe cache get || { echo "FAIL: could not fetch Mathlib cache"; exit 1; }
if grep -nE "\bsorry\b|\badmit\b|native_decide|\baxiom\b|#eval|\brun_cmd\b|\binitialize\b|\bIO\b|\bdebug\.|\bmacro|\belab|\bsyntax\b|\bnotation\b|\binfix|\bprefix\b|\bpostfix\b|import Lean|open Lean|\bset_option\b" $SOURCES; then
  echo "FAIL: forbidden token"; exit 1; fi
build=$(lake build $LIB 2>&1); bstatus=$?
printf '%s\n' "$build" | tail -3
[ "$bstatus" -eq 0 ] || { printf '%s\n' "$build"; echo "FAIL: build"; exit 1; }
chk=".gatecheck_$$.lean"; trap 'rm -f "$chk"' EXIT
{ echo "import $LIB"; for t in $REQUIRED; do echo "#print axioms $t"; done; } > "$chk"
out=$(lake env lean "$chk" 2>&1); status=$?
printf '%s\n' "$out"
[ "$status" -eq 0 ] || { echo "FAIL: axiom report"; exit 1; }
echo "$out" | grep -qE "(^|:)[[:space:]]*error" && { echo "FAIL: Lean reported an error"; exit 1; }
flat=$(printf '%s\n' "$out" | awk '/^'"'"'/{if(buf!="")print buf; buf=$0; next} {buf=buf" "$0} END{if(buf!="")print buf}')
reports=$(printf '%s\n' "$flat" | grep -E "depends on axioms|does not depend on any axioms")
n=0
for t in $REQUIRED; do
  te=$(printf '%s' "$t" | sed 's/[.]/\\./g')
  c=$(printf '%s\n' "$reports" | grep -cE "^'$te' (depends on axioms|does not depend)")
  [ "$c" -eq 1 ] || { echo "FAIL: expected one axiom report for $t, found $c"; exit 1; }
  n=$((n+1))
done
[ "$(printf '%s\n' "$reports" | grep -c .)" -eq "$n" ] || { echo "FAIL: unexpected extra reports"; exit 1; }
bad=$(printf '%s\n' "$reports" | grep "depends on axioms" | sed 's/.*depends on axioms: *\[//; s/\].*//' \
      | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -v '^$' | sort -u \
      | grep -vE '^(propext|Classical\.choice|Quot\.sound)$')
[ -n "$bad" ] && { echo "FAIL: nonstandard axioms: $bad"; exit 1; }
echo "PASS ($n declarations, standard axioms only)"
