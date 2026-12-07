/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP

/-!
# Verification

Prints the definitions and every formalised statement of the paper "The Alon-Tarsi conjecture at orders 2p" with its
axioms. Run with `lake env lean Verify.lean`. A finished formalisation shows only `propext`, `Classical.choice` and
`Quot.sound`; statements whose proof is not complete show `sorryAx`.
-/

-- Definitions: D_n (coefficient of ∏ x_ij in det(X)^n), W_p, L_n^e - L_n^o
#print AlonTarsiTwoP.D
#print AlonTarsiTwoP.allOnesExp
#print AlonTarsiTwoP.W
#check @AlonTarsiOrders.alonTarsiEvenOdd

-- Theorem 1.1
#check @AlonTarsiTwoP.main_congruence
#print axioms AlonTarsiTwoP.main_congruence
#check @AlonTarsiTwoP.pow_six_dvd_D
#print axioms AlonTarsiTwoP.pow_six_dvd_D
#check @AlonTarsiTwoP.alonTarsi_two_p
#print axioms AlonTarsiTwoP.alonTarsi_two_p

-- Corollary 1.2: the orders 122, 302, 326 (5 W_p mod p = 11, 109, 136)
#check @AlonTarsiTwoP.five_W_residues
#print axioms AlonTarsiTwoP.five_W_residues
#check @AlonTarsiTwoP.alonTarsi_122_302_326
#print axioms AlonTarsiTwoP.alonTarsi_122_302_326

-- Introduction: D_n and Latin squares (Janssen's identity), Wolstenholme, Glaisher (1.1)
#check @AlonTarsiTwoP.D_eq_signedLatinCount
#print axioms AlonTarsiTwoP.D_eq_signedLatinCount
#check @AlonTarsiTwoP.alonTarsiEvenOdd_eq_D
#print axioms AlonTarsiTwoP.alonTarsiEvenOdd_eq_D
#check @AlonTarsiTwoP.wolstenholme
#print axioms AlonTarsiTwoP.wolstenholme
#check @AlonTarsiTwoP.glaisher
#print axioms AlonTarsiTwoP.glaisher

-- Section 2
#check @AlonTarsiTwoP.four_quadrant
#print axioms AlonTarsiTwoP.four_quadrant
#check @AlonTarsiTwoP.compression
#print axioms AlonTarsiTwoP.compression
#check @AlonTarsiTwoP.digit_trace
#print axioms AlonTarsiTwoP.digit_trace
#check @AlonTarsiTwoP.dimE_eq
#print axioms AlonTarsiTwoP.dimE_eq
#check @AlonTarsiTwoP.dimE_modEq
#print axioms AlonTarsiTwoP.dimE_modEq
#check @AlonTarsiTwoP.compound_mul
#print axioms AlonTarsiTwoP.compound_mul
#check @AlonTarsiTwoP.hodgeConj_compound
#print axioms AlonTarsiTwoP.hodgeConj_compound
#check @AlonTarsiTwoP.particle_hole
#print axioms AlonTarsiTwoP.particle_hole
#check @AlonTarsiTwoP.trace_rho
#print axioms AlonTarsiTwoP.trace_rho
#check @AlonTarsiTwoP.Theta_transpose
#print axioms AlonTarsiTwoP.Theta_transpose
#check @AlonTarsiTwoP.rho_perm_mul_Theta
#print axioms AlonTarsiTwoP.rho_perm_mul_Theta
#check @AlonTarsiTwoP.rho_perm_mul_sigma_Theta
#print axioms AlonTarsiTwoP.rho_perm_mul_sigma_Theta
#check @AlonTarsiTwoP.fock_model
#print axioms AlonTarsiTwoP.fock_model
#check @AlonTarsiTwoP.Theta_fEmb
#print axioms AlonTarsiTwoP.Theta_fEmb
#check @AlonTarsiTwoP.trace_wordEval_Theta
#print axioms AlonTarsiTwoP.trace_wordEval_Theta

-- Section 3 (Theorem 3.1, Lemmas 3.2 to 3.4, (3.1), Proposition 3.5, Lemmas 3.6, 3.7, Proposition 3.8, Lemma 3.9)
#check @AlonTarsiTwoP.pure_traces
#print axioms AlonTarsiTwoP.pure_traces
#check @AlonTarsiTwoP.orbit_sums_stabilizer
#print axioms AlonTarsiTwoP.orbit_sums_stabilizer
#check @AlonTarsiTwoP.orbit_sums_pGroup
#print axioms AlonTarsiTwoP.orbit_sums_pGroup
#check @AlonTarsiTwoP.three_cycles
#print axioms AlonTarsiTwoP.three_cycles
-- Lemma 3.4 (affine counts)
#check @AlonTarsiTwoP.InvAux.Ncount_eq
#print axioms AlonTarsiTwoP.InvAux.Ncount_eq
#check @AlonTarsiTwoP.InvAux.count_rel
#print axioms AlonTarsiTwoP.InvAux.count_rel
#check @AlonTarsiTwoP.cycle_expansion
#print axioms AlonTarsiTwoP.cycle_expansion
#check @AlonTarsiTwoP.det_one_sub_blockCyclic
#print axioms AlonTarsiTwoP.det_one_sub_blockCyclic
#check @AlonTarsiTwoP.J_eval_neg
#print axioms AlonTarsiTwoP.J_eval_neg
#check @AlonTarsiTwoP.R_eq_neg_J
#print axioms AlonTarsiTwoP.R_eq_neg_J
#check @AlonTarsiTwoP.pure_recursion
#print axioms AlonTarsiTwoP.pure_recursion
#check @AlonTarsiTwoP.group_determinant
#print axioms AlonTarsiTwoP.group_determinant
#check @AlonTarsiTwoP.group_determinant_trinomial
#print axioms AlonTarsiTwoP.group_determinant_trinomial
#check @AlonTarsiTwoP.harmonic_sum
#print axioms AlonTarsiTwoP.harmonic_sum
#check @AlonTarsiTwoP.S_modEq
#print axioms AlonTarsiTwoP.S_modEq
#check @AlonTarsiTwoP.det_circulant_eq_prod
#print axioms AlonTarsiTwoP.det_circulant_eq_prod
#check @AlonTarsiTwoP.tri_coeff
#print axioms AlonTarsiTwoP.tri_coeff
#check @AlonTarsiTwoP.two_u_eq
#print axioms AlonTarsiTwoP.two_u_eq
#check @AlonTarsiTwoP.two_Yz_eq_neg_tableNZ
#print axioms AlonTarsiTwoP.two_Yz_eq_neg_tableNZ
#check @AlonTarsiTwoP.two_Yz_eq
#print axioms AlonTarsiTwoP.two_Yz_eq
#check @AlonTarsiTwoP.PureRec.six_F3
#print axioms AlonTarsiTwoP.PureRec.six_F3
#check @AlonTarsiTwoP.PureRec.Bz_eq
#print axioms AlonTarsiTwoP.PureRec.Bz_eq
#check @AlonTarsiTwoP.single_trace
#print axioms AlonTarsiTwoP.single_trace
#check @AlonTarsiTwoP.Rtr_one_modEq_F3
#print axioms AlonTarsiTwoP.Rtr_one_modEq_F3
#check @AlonTarsiTwoP.F3_modEq
#print axioms AlonTarsiTwoP.F3_modEq
#check @AlonTarsiTwoP.TabAux.betaI_kap_eq
#print axioms AlonTarsiTwoP.TabAux.betaI_kap_eq
#check @AlonTarsiTwoP.TabAux.Dpoly_eq
#print axioms AlonTarsiTwoP.TabAux.Dpoly_eq
#check @AlonTarsiTwoP.TabAux.depth_two
#print axioms AlonTarsiTwoP.TabAux.depth_two
#check @AlonTarsiTwoP.TabAux.tri_hom
#print axioms AlonTarsiTwoP.TabAux.tri_hom
#check @AlonTarsiTwoP.tableNZ_eq
#print axioms AlonTarsiTwoP.tableNZ_eq
#check @AlonTarsiTwoP.Vsum_sub_Usum
#print axioms AlonTarsiTwoP.Vsum_sub_Usum
#check @AlonTarsiTwoP.table_sum_mod
#print axioms AlonTarsiTwoP.table_sum_mod

-- Section 4
#check @AlonTarsiTwoP.word_equality
#print axioms AlonTarsiTwoP.word_equality
#check @AlonTarsiTwoP.pContent_mul
#print axioms AlonTarsiTwoP.pContent_mul
#check @AlonTarsiTwoP.source_content
#print axioms AlonTarsiTwoP.source_content
#check @AlonTarsiTwoP.Xi_eq_trace
#print axioms AlonTarsiTwoP.Xi_eq_trace
#check @AlonTarsiTwoP.srcB_eq
#print axioms AlonTarsiTwoP.srcB_eq
#check @AlonTarsiTwoP.srcA_perm
#print axioms AlonTarsiTwoP.srcA_perm
#check @AlonTarsiTwoP.srcB_perm
#print axioms AlonTarsiTwoP.srcB_perm
#check @AlonTarsiTwoP.srcB_coeffDvd
#print axioms AlonTarsiTwoP.srcB_coeffDvd
#check @AlonTarsiTwoP.q_eq_Psi
#print axioms AlonTarsiTwoP.q_eq_Psi
#check @AlonTarsiTwoP.coeff_Lsrc
#print axioms AlonTarsiTwoP.coeff_Lsrc
#check @AlonTarsiTwoP.word_source_content
#print axioms AlonTarsiTwoP.word_source_content
#check @AlonTarsiTwoP.orbit_count
#print axioms AlonTarsiTwoP.orbit_count
#check @AlonTarsiTwoP.routings
#print axioms AlonTarsiTwoP.routings
#check @AlonTarsiTwoP.circuitPoly_routingGraph_eval
#print axioms AlonTarsiTwoP.circuitPoly_routingGraph_eval
#check @AlonTarsiTwoP.srcA_coeffDvd
#print axioms AlonTarsiTwoP.srcA_coeffDvd
#check @AlonTarsiTwoP.frobRoot_pow
#print axioms AlonTarsiTwoP.frobRoot_pow
#check @AlonTarsiTwoP.frobenius_root_A
#print axioms AlonTarsiTwoP.frobenius_root_A
#check @AlonTarsiTwoP.frobenius_root_Xi
#print axioms AlonTarsiTwoP.frobenius_root_Xi
#check @AlonTarsiTwoP.q_eq_h
#print axioms AlonTarsiTwoP.q_eq_h
#check @AlonTarsiTwoP.three_cycle_form
#print axioms AlonTarsiTwoP.three_cycle_form
#check @AlonTarsiTwoP.sum_numCycles_three
#print axioms AlonTarsiTwoP.sum_numCycles_three
#check @AlonTarsiTwoP.coefA_nonpure
#print axioms AlonTarsiTwoP.coefA_nonpure
#check @AlonTarsiTwoP.inversion
#print axioms AlonTarsiTwoP.inversion
#check @AlonTarsiTwoP.affine_determination
#print axioms AlonTarsiTwoP.affine_determination

-- Section 6: Corollary 6.1 (dual numbers); definitions of 𝓑, λ, the radical and the ideal J
#print AlonTarsiTwoP.algB
#print AlonTarsiTwoP.lam
#print AlonTarsiTwoP.radB
#print AlonTarsiTwoP.idealJ
#check @AlonTarsiTwoP.dual_numbers
#print axioms AlonTarsiTwoP.dual_numbers
#check @AlonTarsiTwoP.radB_eq_idealJ
#print axioms AlonTarsiTwoP.radB_eq_idealJ
#check @AlonTarsiTwoP.lam_one
#print axioms AlonTarsiTwoP.lam_one
#check @AlonTarsiTwoP.two_lam_N_add_one
#print axioms AlonTarsiTwoP.two_lam_N_add_one
#check @AlonTarsiTwoP.lam_eq_zero_of_dvd
#print axioms AlonTarsiTwoP.lam_eq_zero_of_dvd
#check @AlonTarsiTwoP.word_trace
#print axioms AlonTarsiTwoP.word_trace
#check @AlonTarsiTwoP.dualPhi_word
#print axioms AlonTarsiTwoP.dualPhi_word
-- The remark after Corollary 6.1: Tr_E f(N) ≡ d f(-1) + (3/2) d f'(-1) (mod p^3)
#check @AlonTarsiTwoP.trace_aeval_N
#print axioms AlonTarsiTwoP.trace_aeval_N
