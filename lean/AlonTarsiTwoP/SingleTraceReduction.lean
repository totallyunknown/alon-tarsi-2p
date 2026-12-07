/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.PureTraces
import AlonTarsiOrders.Lucas
import AlonTarsiTwoP.Routings
import AlonTarsiOrders.CircuitDet

/-!
# The single trace modulo `p^3`: reduction to permutations with three cycles (Proposition 3.8, first part)

`J_p = J_{p,1}` is the circuit partition polynomial of the complete digraph with loops on `p` vertices
(`Jpm_one`). It factors as `J_p = (t)_p G_p` with `(t)_p = t (t+1) ⋯ (t+p-1)` and
`G_p = (t + p - 1)^{p-1} g_p` (`circuitPolyLoops_eq_mul`, from the copied factorisations `J_n = (t + n - 1)^n j_n`
and `j_n = (t)_{n-1} g_n`).

* `Gp_eval_zero_dvd`: `p^3 ∣ G_p(0)`, from the BEST theorem for `K_p^*` (`[t] j_p p^2 = p^p ((p-2)!)^p`).
* `circuitPolyLoops_eval_neg_p`: `J_p(-p) = 0` (cycle expansion, the top-degree part `det(-X)^p` and `D_p = 0`),
  hence `G_p(-p) = 0`.
* `map_ascPochhammer_prime`: `(t)_p ≡ t^p - t (mod p)`.
* `coeff_three_lucasZ`: the coefficient of `t^3` in the Lucas sum `∑_τ ∏_C f(V_C)` is `F_3`, the number of
  permutations of `𝔽_p` with three cycles none of which has sum zero.
* `Rtr_one_modEq_F3`: `R_1 ≡ -4 p^2 F_3 (mod p^3)` for `p ≥ 5`. With `R_1 = binom(2p, p) G_p(-2p)`
  (equation (3.1)), `G_p(-2p) ≡ 2 p^2 g_2 (mod p^3)` (from `G_p(-p) = 0` and `p^3 ∣ G_p(0)`), Wolstenholme and
  `g_2 ≡ -[t^3] J_p ≡ -F_3 (mod p)` (Lucas congruence `J_p ≡ ∑_τ ∏_C f(V_C)`).
-/

namespace AlonTarsiTwoP

open Finset Polynomial AlonTarsiOrders
open scoped Nat

variable {p : ℕ}

/-- `(t)_{n+1}` has `[t^1] = n!`. -/
lemma coeff_one_ascPochhammer (n : ℕ) : (ascPochhammer ℤ (n + 1)).coeff 1 = n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, mul_add, coeff_add, coeff_mul_X, ← C_eq_natCast, coeff_mul_C, ih,
      coeff_zero_eq_eval_zero, ascPochhammer_eval_zero, ite_eq_right (by omega), Nat.factorial_succ]
    push_cast; ring

/-- `(t)_n = ∏_{i < n} (t + i)`. -/
lemma ascPochhammer_eq_prod (n : ℕ) : ascPochhammer ℤ n = ∏ i ∈ range n, (X + (i : ℤ[X])) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_right, ih, prod_range_succ]

/-- `X^p - X = ∏_{a ∈ 𝔽_p} (X - a)`. -/
lemma X_pow_sub_X_eq_prod [Fact p.Prime] : (X ^ p - X : (ZMod p)[X]) = ∏ a : ZMod p, (X - C a) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp1)
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hroots
  have hcard : (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp1]; simp
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard, hroots]
  rfl

/-- `(t)_p ≡ t^p - t (mod p)`. -/
lemma map_ascPochhammer_prime [Fact p.Prime] :
    (ascPochhammer ℤ p).map (Int.castRingHom (ZMod p)) = X ^ p - X := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [X_pow_sub_X_eq_prod, ascPochhammer_eq_prod, Polynomial.map_prod,
    ← Fintype.prod_equiv (Equiv.neg (ZMod p)) (fun a => X + C a) (fun a => X - C a)
      (fun a => by simp [sub_eq_add_neg])]
  refine prod_nbij' (fun i => (i : ZMod p)) (fun a => a.val) (fun _ _ => mem_univ _)
    (fun a _ => mem_range.2 (ZMod.val_lt a)) (fun i hi => ZMod.val_natCast_of_lt (mem_range.1 hi))
    (fun a _ => ZMod.natCast_zmod_val a) (fun i _ => by simp)
/-- `G_p = (t + p - 1)^{p-1} g_p`, so that `J_p = (t)_p G_p`. -/
noncomputable def Gp (p : ℕ) : ℤ[X] := (X + ((p - 1 : ℕ) : ℤ[X])) ^ (p - 1) * ladderPoly p

lemma circuitPolyLoops_eq_mul (hp : 1 ≤ p) : circuitPolyLoops p = ascPochhammer ℤ p * Gp p := by
  rw [circuitPolyLoops_eq, circuitPolyStar_eq_mul_ladderPoly, Gp]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [ascPochhammer_succ_right, Nat.add_sub_cancel]
  push_cast
  ring

/-- BEST for `K_p^*`: `[t] j_p · p^2 = p^p ((p-2)!)^p`. -/
lemma coeff_one_circuitPolyStar (hp : 2 ≤ p) :
    (circuitPolyStar p).coeff 1 * (p : ℤ) ^ 2 = (p : ℤ) ^ p * ((p - 2)! : ℤ) ^ p := by
  have h := numEulerianCircuits_complement_fin (R := ℤ) hp (F := ∅) (by simp)
    (by intro v; simp) (by intro v; simp)
  have hiso : (complementGraph (∅ : Finset (Fin p × Fin p))).circuitPoly = circuitPolyStar p := by
    rw [circuitPolyStar]
    exact Multidigraph.circuitPoly_congr (f := id) Function.injective_id
      (Equiv.subtypeEquivRight (fun e => by simp [completeArcs])) (fun _ => rfl) (fun _ => rfl)
  rw [Multidigraph.numEulerianCircuits_eq_coeff, hiso] at h
  rw [h]
  have hL : outLaplacian ℤ (arcSetHead (∅ : Finset (Fin p × Fin p))) = 0 := by
    ext i j
    simp [outLaplacian, adjMatrix]
  rw [hL, sub_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  simp
/-- `F_3`: the permutations of `𝔽_p` with three cycles, none of which has sum zero. -/
noncomputable def F3 (p : ℕ) [Fact p.Prime] : ℕ :=
  #{τ : Equiv.Perm (ZMod p) | numCycles τ = 3 ∧ ∀ C ∈ cycleSets τ, ∑ x ∈ C, x ≠ 0}

lemma lucasWeight_eq [Fact p.Prime] (V : ZMod p) :
    lucasWeight p ℤ V = X ^ (if V = 0 then p else 1) := by
  unfold lucasWeight; split_ifs <;> simp

/-- `[t^3] Z = F_3` for `p > 3`. -/
lemma coeff_three_lucasZ [Fact p.Prime] (hp3 : 3 < p) : (lucasZ p).coeff 3 = F3 p := by
  rw [lucasZ, finsetSum_coeff, F3, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun τ _ => ?_
  simp_rw [lucasWeight_eq]
  rw [prod_pow_eq_pow_sum, coeff_X_pow]
  have key : (∑ C ∈ cycleSets τ, (if ∑ x ∈ C, x = 0 then p else 1)) = 3 ↔
      (numCycles τ = 3 ∧ ∀ C ∈ cycleSets τ, ∑ x ∈ C, x ≠ 0) := by
    rw [numCycles_eq_card_cycleSets]
    constructor
    · intro h
      have hall : ∀ C ∈ cycleSets τ, ∑ x ∈ C, x ≠ 0 := by
        intro C hC h0
        have := single_le_sum (f := fun C => if ∑ x ∈ C, x = 0 then p else 1) (fun _ _ => Nat.zero_le _) hC
        simp only [h0, ite_true] at this
        omega
      refine ⟨?_, hall⟩
      rw [← h, sum_congr rfl fun C hC => ite_eq_right (hall C hC)]; simp
    · rintro ⟨h3, hall⟩
      rw [sum_congr rfl fun C hC => ite_eq_right (hall C hC)]; simpa using h3
  by_cases h : numCycles τ = 3 ∧ ∀ C ∈ cycleSets τ, ∑ x ∈ C, x ≠ 0
  · rw [ite_eq_left (key.2 h).symm, ite_eq_left h]; simp
  · rw [ite_eq_right (fun h' => h (key.1 h'.symm)), ite_eq_right h]; simp

/-- `J_{p,1}` is the circuit partition polynomial of the complete digraph with loops. -/
lemma Jpm_one (p : ℕ) : Jpm p 1 = circuitPolyLoops p := by
  rw [Jpm, circuitPolyLoops]
  refine (Multidigraph.circuitPoly_congr (f := fun v : Fin p => ((0 : Fin 1), v)) (fun a b h => (Prod.mk.inj h).2)
    ⟨fun e => (0, e.1, e.2), fun e => (e.2.1, e.2.2), fun e => rfl, fun e => ?_⟩ (fun e => rfl) (fun e => ?_))
  · obtain ⟨i, x, y⟩ := e
    simp [Fin.fin_one_eq_zero i]
  · simp [gammaGraph, completeLoops]

lemma Gp_eval_zero_dvd (hp5 : 5 ≤ p) : (p : ℤ) ^ 3 ∣ (Gp p).eval 0 := by
  have hj : (circuitPolyStar p).coeff 1 = ((p - 2)! : ℤ) * (ladderPoly p).eval 0 := by
    rw [circuitPolyStar_eq_mul_ladderPoly, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, sum_singleton, zero_add]
    rw [coeff_zero_eq_eval_zero (ascPochhammer ℤ (p - 1)), ascPochhammer_eval_zero, ite_eq_right (by omega),
      show p - 1 = (p - 2) + 1 by omega, coeff_one_ascPochhammer, coeff_zero_eq_eval_zero]
    ring
  have hb := coeff_one_circuitPolyStar (p := p) (by omega)
  rw [hj] at hb
  have hL : (ladderPoly p).eval 0 = (p : ℤ) ^ (p - 2) * ((p - 2)! : ℤ) ^ (p - 1) := by
    have hne : ((p - 2)! : ℤ) * (p : ℤ) ^ 2 ≠ 0 := by
      have := Nat.factorial_pos (p - 2); positivity
    apply mul_left_cancel₀ hne
    rw [show (p : ℤ) ^ p = (p : ℤ) ^ 2 * (p : ℤ) ^ (p - 2) by rw [← pow_add]; congr 1; omega,
      show ((p - 2)! : ℤ) ^ p = ((p - 2)! : ℤ) * ((p - 2)! : ℤ) ^ (p - 1) by
        rw [← pow_succ']; congr 1; omega] at hb
    linear_combination hb
  rw [Gp, eval_mul, hL]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _) _
open MvPolynomial in
/-- `[X^J] det(I - X)^p = 0` for odd primes `p`: only the top-degree part `det(-X)^p` reaches `X^J`, and `D_p = 0`. -/
lemma coeff_det_one_sub_pow_p (hp : p.Prime) (hp2 : p ≠ 2) :
    ((1 - Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det ^ p).coeff (allOnesExp p) = 0 := by
  set A := -(Matrix.mvPolynomialX (Fin p) (Fin p) ℤ) with hAdef
  have hJ : (allOnesExp p).degree = p * p := by rw [Finsupp.degree_eq_sum]; simp
  have hgrade : gradeMap ((1 + A).det ^ p) =
      ((Polynomial.X : Polynomial (MvPolynomial (Fin p × Fin p) ℤ)) • A.map Polynomial.C +
        (1 : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p × Fin p) ℤ)).map Polynomial.C).det ^ p := by
    rw [map_pow, AlgHom.map_det, AlgHom.mapMatrix_apply]
    congr 2
    refine Matrix.ext fun i j => ?_
    have hA : (A i j).IsHomogeneous 1 := by
      simp only [hAdef, Matrix.neg_apply, Matrix.mvPolynomialX_apply]
      exact (isHomogeneous_X ℤ (i, j)).neg
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
    rw [gradeMap_of_isHomogeneous_one hA, mul_comm, add_comm]
    congr 1
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  have h1 := coeff_coeff_gradeMap ((1 + A).det ^ p) (p * p) (allOnesExp p)
  rw [ite_eq_left hJ, hgrade, show p * p = p * Fintype.card (Fin p) by simp,
    Polynomial.coeff_pow_of_natDegree_le (Polynomial.natDegree_det_X_add_C_le _ _),
    Polynomial.coeff_det_X_add_C_card] at h1
  rw [show (1 : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p × Fin p) ℤ)) -
      Matrix.mvPolynomialX (Fin p) (Fin p) ℤ = 1 + A by rw [hAdef, sub_eq_add_neg], ← h1, hAdef,
    Matrix.det_neg, Fintype.card_fin, mul_pow, ← pow_mul,
    ((hp.odd_of_ne_two hp2).mul (hp.odd_of_ne_two hp2)).neg_one_pow, neg_one_mul, coeff_neg]
  rw [show ((Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det ^ p).coeff (allOnesExp p) = D p from rfl,
    D_eq_zero_of_odd (hp.odd_of_ne_two hp2) hp.two_le, neg_zero]

/-- `J_p(-p) = 0`. -/
lemma circuitPolyLoops_eval_neg_p (hp : p.Prime) (hp2 : p ≠ 2) : (circuitPolyLoops p).eval (-(p : ℤ)) = 0 := by
  rw [← Jpm_one, J_eval_neg 1 le_rfl p]
  set e : Fin p × Fin p → Fin 1 × Fin p × Fin p := fun ij => (0, ij.1, ij.2) with he
  have hinj : Function.Injective e := fun a b h => by
    simp only [he, Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
  have hprod : (List.ofFn (genMats p 1)).prod =
      (MvPolynomial.rename e).mapMatrix (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ) := by
    ext i j
    simp [genMats, he, Fin.fin_one_eq_zero]
  have hdet : (1 - (List.ofFn (genMats p 1)).prod).det ^ p =
      MvPolynomial.rename e ((1 - Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det ^ p) := by
    rw [hprod, map_pow, AlgHom.map_det, map_sub, map_one]
  have hexp : Finsupp.mapDomain e (allOnesExp p) = onesExp (Fin 1 × Fin p × Fin p) := by
    ext ⟨i, x, y⟩
    rw [Fin.fin_one_eq_zero i, show ((0 : Fin 1), x, y) = e (x, y) from rfl,
      Finsupp.mapDomain_apply_of_injective hinj]
    simp [allOnesExp, onesExp]
  rw [hdet, ← hexp, MvPolynomial.coeff_rename_mapDomain e hinj, coeff_det_one_sub_pow_p hp hp2]
lemma ascPochhammer_eval_neg_nat (k n : ℕ) :
    (ascPochhammer ℤ k).eval (-(n : ℤ)) = (-1) ^ k * (n.descFactorial k : ℤ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]

lemma Gp_eval_neg_p (hp : p.Prime) (hp2 : p ≠ 2) : (Gp p).eval (-(p : ℤ)) = 0 := by
  have h := circuitPolyLoops_eval_neg_p hp hp2
  rw [circuitPolyLoops_eq_mul hp.one_le, eval_mul, ascPochhammer_eval_neg_nat, Nat.descFactorial_self] at h
  have hne : ((-1 : ℤ) ^ p * (p ! : ℤ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero p)
  exact (mul_eq_zero.1 h).resolve_left hne

/-- **Proposition 3.8, first half.** For primes `p ≥ 5`, `R_1 ≡ -4 p^2 F_3 (mod p^3)`, where `F_3` counts the
permutations of `𝔽_p` with three cycles none of which has sum zero. -/
theorem Rtr_one_modEq_F3 [hpf : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rtr p 1 ≡ -4 * (p : ℤ) ^ 2 * (F3 p : ℤ) [ZMOD (p : ℤ) ^ 3] := by
  have hp := hpf.out
  have hp2 : p ≠ 2 := by omega
  have hodd := hp.odd_of_ne_two hp2
  set G := Gp p with hGdef
  -- `R_1 = binom(2p, p) G(-2p)`
  have hR : Rtr p 1 = ((2 * p).choose p : ℤ) * G.eval (-(2 * p : ℤ)) := by
    have h := R_eq_neg_J hp hp2 1 le_rfl
    rw [Jpm_one, circuitPolyLoops_eq_mul hp.one_le, eval_mul,
      show -(2 * p : ℤ) = -((2 * p : ℕ) : ℤ) by push_cast; ring, ascPochhammer_eval_neg_nat,
      Nat.descFactorial_eq_factorial_mul_choose, hodd.neg_one_pow, pow_one] at h
    push_cast at h
    have hne : (p ! : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
    apply mul_left_cancel₀ hne
    rw [h]; ring
  -- the first coefficients of `G`
  set g0 := G.coeff 0
  set g1 := G.coeff 1
  set g2 := G.coeff 2
  have hD : (X : ℤ[X]) ^ 3 ∣ G - (C g0 + C g1 * X + C g2 * X ^ 2) := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp only [coeff_sub, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] <;> simp [g0, g1, g2]
  obtain ⟨Q, hQ⟩ := hD
  have hG : ∀ x : ℤ, G.eval x = g0 + g1 * x + g2 * x ^ 2 + x ^ 3 * Q.eval x := by
    intro x
    have := congrArg (eval x) hQ
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow] at this
    linear_combination this
  have hGp := Gp_eval_neg_p hp hp2
  rw [← hGdef, hG] at hGp
  have h0 := Gp_eval_zero_dvd (p := p) hp5
  rw [← hGdef, ← coeff_zero_eq_eval_zero] at h0
  -- `g_2 + F_3 ≡ 0 (mod p)`
  have hF : (p : ℤ) ∣ g2 + F3 p := by
    have hmap := congrArg (fun f => f.coeff 3) (map_circuitPolyLoops_prime (p := p))
    simp only [coeff_map] at hmap
    rw [coeff_three_lucasZ (by omega), circuitPolyLoops_eq_mul hp.one_le] at hmap
    have hcoef : ((ascPochhammer ℤ p * G).map (Int.castRingHom (ZMod p))).coeff 3 =
        -((g2 : ℤ) : ZMod p) := by
      rw [Polynomial.map_mul, map_ascPochhammer_prime, sub_mul, coeff_sub, coeff_X_pow_mul',
        ite_eq_right (by omega), show (3 : ℕ) = 2 + 1 by rfl, coeff_X_mul, coeff_map]
      simp [g2]
    rw [← coeff_map, hcoef] at hmap
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [map_natCast] at hmap
    linear_combination -hmap
  -- combine
  have hW := wolstenholme hp hp5
  obtain ⟨w, hw⟩ := hW
  obtain ⟨f, hf'⟩ := hF
  obtain ⟨h0', hh0⟩ := h0
  have hh0' : g0 = (p : ℤ) ^ 3 * h0' := hh0
  have hG2 := hG (-(2 * p : ℤ))
  have stepA : Rtr p 1 ≡ 2 * G.eval (-(2 * p : ℤ)) [ZMOD (p : ℤ) ^ 3] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-w * G.eval (-(2 * p : ℤ)), by rw [hR]; linear_combination (-(G.eval (-(2 * p : ℤ)))) * hw⟩
  have stepB : 2 * G.eval (-(2 * p : ℤ)) ≡ 4 * (p : ℤ) ^ 2 * g2 [ZMOD (p : ℤ) ^ 3] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨2 * h0' - 4 * Q.eval (-(p : ℤ)) + 16 * Q.eval (-(2 * p : ℤ)), ?_⟩
    linear_combination (-2) * hG2 - 4 * hGp + 2 * hh0'
  have stepC : 4 * (p : ℤ) ^ 2 * g2 ≡ -4 * (p : ℤ) ^ 2 * (F3 p : ℤ) [ZMOD (p : ℤ) ^ 3] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-4 * f, by linear_combination (-4 * (p : ℤ) ^ 2) * hf'⟩
  exact stepA.trans (stepB.trans stepC)

end AlonTarsiTwoP
