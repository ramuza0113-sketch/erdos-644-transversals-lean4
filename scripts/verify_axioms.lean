import Erdos644

/-!
# Automated Kernel Axiom Audit for `Erdos644`

Prints the kernel axioms used by every main theorem in `Erdos644`.
Only standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) may appear;
`sorryAx` and `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`) must be completely absent.
-/

#print axioms Erdos644.isValidBound_two_mul
#print axioms Erdos644.isValidBound_of_succ
#print axioms Erdos644.subfamilyTransversalBound_mono_k
#print axioms Erdos644.f_mono_succ
#print axioms Erdos644.f_mono
#print axioms Erdos644.four_candidate_global_transversal
#print axioms Erdos644.complementary_pair_four_cover_bound
#print axioms Erdos644.complementary_pair_four_cover_uniform
#print axioms Erdos644.f_le_self_of_seven_le
#print axioms Erdos644.no_intersecting_triple_weights
#print axioms Erdos644.complete_four_m_add_one_has_prop_seven_two
#print axioms Erdos644.three_m_add_two_le_f_four_m_add_one
#print axioms Erdos644.f_one_eq_two
#print axioms Erdos644.f_two_seven_eq_two
#print axioms Erdos644.f_three_seven_eq_three
#print axioms Erdos644.f_two_five_eq_three
#print axioms Erdos644.f_five_seven_eq_five
#print axioms Erdos644.isValidBound_ceil_seven_eighth
#print axioms Erdos644.f_le_ceil_seven_eighth
#print axioms Erdos644.f_nine_seven_eq_eight
#print axioms Erdos644.super_mult_counterexample_five
#print axioms Erdos644.super_mult_counterexample_nine
#print axioms Erdos644.affine_parity_hypergraph_transversal_le
#print axioms Erdos644.complete_has_prop_seven_two_of_four_mul_lt
#print axioms Erdos644.ceil_three_quarters_le_f
