#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

python3 scripts/lean_gate.py \
  --root . \
  --module Erdos411.Main \
  --module Erdos411.Witnesses \
  --theorem Erdos411.no_solution_of_odd_or_le_two \
  --theorem Erdos411.even_and_ge_four_of_eventual_doubling \
  --theorem Erdos411.no_solution_r_eq_one \
  --theorem Erdos411.cambie_family_is_solution \
  --theorem Erdos411.transient_two_pow_three_pow_solution \
  --theorem Erdos411.g_two_pow_mul_odd \
  --theorem Erdos411.valuation_budget_and_product_identity \
  --theorem Erdos411.minimal_period_eq_r \
  --theorem Erdos411.odd_not_four_dvd_totient_iff \
  --theorem Erdos411.stepVal_eq_two_iff \
  --theorem Erdos411.universal_prime_power_bottleneck \
  --theorem Erdos411.r2_iff_totient_eq \
  --theorem Erdos411.odd_r2_eq_coprime_totient \
  --theorem Erdos411.r2_prime_and_cyclic_structure \
  --theorem Erdos411.odd_r2_eq_card_le_four \
  --theorem Erdos411.r2_classification_primeFactors_le_four \
  --theorem Erdos411.r2_classification_prime_powers_and_semiprimes \
  --theorem Erdos411.erdos_411_r2_iff_cambie_of_card_le_four \
  --theorem Erdos411.totient_mul_prod_primeFactors \
  --theorem Erdos411.primorial_totient_lower_bound \
  --theorem Erdos411.three_dvd_next_imp_all_primes_two_mod_three \
  --theorem Erdos411.penultimate_gcd_dvd_bottleneck \
  --theorem Erdos411.higher_period_bottleneck_gt_ten_pow_sixty \
  --theorem Erdos411.higher_period_eventually_gt_ten_pow_sixty \
  --theorem Erdos411.Witnesses.g_defeq_upstream \
  --theorem Erdos411.Witnesses.isEventualDoubling_defeq_upstream \
  --theorem Erdos411.Witnesses.g_small_values \
  --theorem Erdos411.Witnesses.odd_part_cycles_sanity \
  --theorem Erdos411.Witnesses.witness_four \
  --theorem Erdos411.Witnesses.witness_ten \
  --theorem Erdos411.Witnesses.witness_ninety_four \
  --theorem Erdos411.Witnesses.witness_eighteen_transient \
  --theorem Erdos411.Witnesses.witness_r2_card_le_four_ten \
  --theorem Erdos411.Witnesses.witness_odd_r2_solutions \
  --theorem Erdos411.Witnesses.witness_odd_and_r1_impossibility \
  --theorem Erdos411.Witnesses.witness_primorial_bound_385

python3 checks/411_check.py --self-test
python3 checks/411_check.py
cc -O2 search/search_cycles.c -o /tmp/s411_cyc && /tmp/s411_cyc --self-test
cc -O2 search/search_r2_egyptian.c -o /tmp/s411_eg && /tmp/s411_eg --self-test
rm -f /tmp/s411_cyc /tmp/s411_eg
