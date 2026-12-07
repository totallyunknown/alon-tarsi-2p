/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.FockModel
import AlonTarsiTwoP.CycleExpansion
import AlonTarsiTwoP.Dimension
import AlonTarsiTwoP.CountingLemmas
import AlonTarsiOrders.BEST

/-!
# Cycle partitions and the pure power traces (Sections 3.2)

For `m ≥ 1` let `Γ_{p,m}` (`gammaGraph p m`) be the directed graph with vertices `(i, x)`, `i ∈ ℤ/m` (here
`Fin m` with the cyclic successor `finRotate m`), `x ∈ [p]`, and all arcs `(i, x) → (i + 1, y)`. A routing is a
transition system of the copied library `AlonTarsiOrders.CircuitPolynomial` (a bijection from incoming to outgoing
arcs at every vertex); `J_{p,m}(t) = ∑_k a_{m,k} t^k` (`Jpm p m`) counts the routings by their number of cycles.

* `J_eval_neg` (cycle expansion): `J_{p,m}(-a) = [X_0^J ⋯ X_{m-1}^J] det(I - X_0 ⋯ X_{m-1})^a` for `a ∈ ℕ`.
* `R_eq_neg_J` (**equation (3.1)**): `(p!)^m R_m = -J_{p,m}(-2p)` with `R_m = Tr_E(N^m)` (`Rtr p m`).
* `pure_recursion` (**Proposition 3.5**) is proved in `AlonTarsiTwoP.PureRecursion`.
-/

namespace AlonTarsiTwoP

open Finset Matrix AlonTarsiOrders
open scoped Nat

variable (p : ℕ)

/-- The digraph `Γ_{p,m}`: vertices `(i, x)` with `i ∈ Fin m` (cyclically ordered) and `x ∈ Fin p`; the arc
`(i, x, y)` runs from `(i, x)` to `(i + 1, y)`. -/
def gammaGraph (m : ℕ) : Multidigraph (Fin m × Fin p) (Fin m × Fin p × Fin p) where
  tail e := (e.1, e.2.1)
  head e := (finRotate m e.1, e.2.2)

/-- `J_{p,m}(t) = ∑_k a_{m,k} t^k`: the routings of `Γ_{p,m}` counted by their number of cycles. -/
noncomputable def Jpm (m : ℕ) : Polynomial ℤ := (gammaGraph p m).circuitPoly

/-- `R_m = Tr_E(N^m)`. -/
noncomputable def Rtr (m : ℕ) : ℤ := trace (N p ^ m)

variable {p}

/-- The arc matrix of `Γ_{p,m}` is the block-cyclic matrix with the blocks `X_i`. -/
lemma arcMat_gammaGraph (m : ℕ) :
    arcMat (gammaGraph p m) =
      Matrix.of fun (ia jb : Fin m × Fin p) => if jb.1 = finRotate m ia.1 then genMats p m ia.1 ia.2 jb.2 else 0 := by
  refine Matrix.ext fun ia jb => ?_
  obtain ⟨i, x⟩ := ia
  obtain ⟨j, y⟩ := jb
  rw [arcMat, of_apply]
  by_cases h : j = finRotate m i
  · rw [ite_eq_left h, sum_eq_single (i, x, y)]
    · rfl
    · rintro ⟨i', x', y'⟩ he hne
      simp only [mem_filter, mem_univ, true_and, gammaGraph, Prod.mk.injEq] at he
      exact absurd (by rw [he.1.1, he.1.2, he.2.2]) hne
    · intro hn
      exact absurd (by simp [gammaGraph, h]) hn
  · rw [ite_eq_right h]
    refine sum_eq_zero fun e he => ?_
    simp only [mem_filter, mem_univ, true_and, gammaGraph, Prod.mk.injEq] at he
    exact absurd (by rw [← he.2.1, he.1.1]) h

/-- The cycle expansion of the determinant: for `a ∈ ℕ`,
`J_{p,m}(-a) = [X_0^J ⋯ X_{m-1}^J] det(I - X_0 ⋯ X_{m-1})^a`. -/
theorem J_eval_neg (m : ℕ) (hm : 1 ≤ m) (a : ℕ) :
    (Jpm p m).eval (-(a : ℤ)) =
      ((1 - (List.ofFn (genMats p m)).prod).det ^ a).coeff (onesExp (Fin m × Fin p × Fin p)) := by
  rw [Jpm, ← cycle_expansion, arcMat_gammaGraph, det_one_sub_blockCyclic m hm]

section CoeffAux

open MvPolynomial

section HomogK

variable {σ R : Type*} [CommRing R]

lemma gradeMap_of_isHomogeneous {q : MvPolynomial σ R} {k : ℕ} (hq : q.IsHomogeneous k) :
    gradeMap q = Polynomial.C q * Polynomial.X ^ k := by
  ext d m
  rw [coeff_coeff_gradeMap, Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d = k
  · subst hd
    rw [ite_eq_left rfl]
    by_cases hm : m.degree = d
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm, hq.coeff_eq_zero hm]
  · rw [ite_eq_right hd]
    by_cases hm : m.degree = d
    · rw [ite_eq_left hm, hq.coeff_eq_zero (by omega)]; simp
    · rw [ite_eq_right hm]; simp

/-- If all entries of `M` are forms of degree `k ≥ 1`, the coefficient of `t^d` in `det(I + tM)^e` has, at a monomial
of degree `kd`, the coefficient of that monomial in `det(I + M)^e`. -/
theorem coeff_coeff_det_one_add_X_smul_of_deg {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ R)) {k : ℕ} (hk : 0 < k) (hM : ∀ i j, (M i j).IsHomogeneous k) (e d : ℕ)
    (m : σ →₀ ℕ) (hm : m.degree = k * d) :
    (((1 + (Polynomial.X : Polynomial (MvPolynomial σ R)) • M.map Polynomial.C).det ^ e).coeff d).coeff m =
      ((1 + M).det ^ e).coeff m := by
  have h : gradeMap ((1 + M).det ^ e) = Polynomial.expand (MvPolynomial σ R) k
      ((1 + (Polynomial.X : Polynomial (MvPolynomial σ R)) • M.map Polynomial.C).det ^ e) := by
    rw [map_pow, map_pow, AlgHom.map_det, AlgHom.map_det, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply]
    congr 2
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, one_apply, map_mul,
      Polynomial.expand_X, Polynomial.expand_C]
    rw [gradeMap_of_isHomogeneous (hM i j), mul_comm]
    split_ifs <;> simp
  rw [← Polynomial.coeff_expand_mul hk, ← h, coeff_coeff_gradeMap, ite_eq_left (by rw [hm, mul_comm])]

/-- Scaling the variables by constants. -/
lemma coeff_aeval_C_mul_X' (c : σ → R) (Q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (aeval (fun i => C (c i) * X i) Q).coeff m = m.prod (fun i k => c i ^ k) * Q.coeff m := by
  classical
  conv_lhs => rw [Q.as_sum]
  have hmon : ∀ n : σ →₀ ℕ, ∀ a : R,
      aeval (fun i => C (c i) * X i) (monomial n a) = monomial n (a * n.prod (fun i k => c i ^ k)) := by
    intro n a
    rw [aeval_monomial, Finsupp.prod, Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Algebra.algebraMap_eq_smul_one,
      smul_eq_C_mul, mul_one]
    rw [monomial_eq, Finsupp.prod]
    simp only [C_mul]; ring
  rw [map_sum, coeff_sum]
  simp only [hmon, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · rw [ite_eq_left rfl, mul_comm]
  · intro n _ hn; rw [ite_eq_right hn]
  · intro hm
    simp [notMem_support_iff.1 hm]

end HomogK

lemma wordEval_replicate_false {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] (A B : Matrix n n R)
    (m : ℕ) : wordEval A B (List.replicate m false) = A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, wordEval_cons, ih, pow_succ']
    rfl

lemma rho_list_prod {R : Type*} [CommRing R] (L : List (Matrix (Fin p) (Fin p) R)) :
    rho L.prod = (L.map rho).prod := by
  induction L with
  | nil => simp [rho_one]
  | cons a L ih => rw [List.prod_cons, rho_mul, ih, List.map_cons, List.prod_cons]

lemma trace_coeffMat {ι σ : Type*} [Fintype ι] (m : σ →₀ ℕ) (X : Matrix ι ι (MvPolynomial σ ℤ)) :
    trace (coeffMat m X) = (trace X).coeff m := by
  simp [trace, coeffMat]

/-- Entries of a product of `L.length` matrices of linear forms are forms of degree `L.length`. -/
lemma isHomogeneous_list_prod {n σ R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (L : List (Matrix n n (MvPolynomial σ R))) (hL : ∀ M ∈ L, ∀ i j, (M i j).IsHomogeneous 1) :
    ∀ i j, (L.prod i j).IsHomogeneous L.length := by
  induction L with
  | nil =>
    intro i j
    simp only [List.prod_nil, List.length_nil, one_apply]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | cons M L ih =>
    intro i j
    rw [List.prod_cons, mul_apply, List.length_cons, add_comm]
    exact IsHomogeneous.sum _ _ _ fun l _ =>
      (hL M (List.mem_cons_self) i l).mul (ih (fun M' hM' => hL M' (List.mem_cons_of_mem _ hM')) l j)

lemma degree_onesExp (α : Type*) [Fintype α] : (onesExp α).degree = Fintype.card α := by
  rw [Finsupp.degree_eq_sum]; simp

end CoeffAux

open MvPolynomial in
/-- **Equation (3.1).** For an odd prime `p` and `m ≥ 1`, `(p!)^m R_m = -J_{p,m}(-2p)`. -/
theorem R_eq_neg_J (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) (hm : 1 ≤ m) :
    (p ! : ℤ) ^ m * Rtr p m = -(Jpm p m).eval (-(2 * p : ℤ)) := by
  set Z := Matrix.mvPolynomialX (Fin p) (Fin p) ℤ
  set Y := (List.ofFn (genMats p m)).prod with hYdef
  obtain ⟨-, -, -, h4⟩ := fock_model hp hp2
  have h1 := h4 (List.replicate m false) (by simp; omega)
  rw [wordEval_replicate_false, wordEval_replicate_false, List.length_replicate] at h1
  rw [Rtr, ← h1]
  have h2 : Theta p ^ m = coeffMat (onesExp (Fin m × Fin p × Fin p)) (rho Y) := by
    have := coeffMat_prod_blocks m (fun _ : Fin m => rho Z)
    rw [show (List.ofFn fun _ : Fin m => coeffMat (onesExp (Fin p × Fin p)) (rho Z)) = List.replicate m (Theta p)
      by rw [List.ofFn_const]; rfl, List.prod_replicate] at this
    rw [← this, hYdef, rho_list_prod, List.map_ofFn]
    congr 3
    funext i
    simp only [Function.comp_apply, genMats_eq, rho_map]
    rfl
  have hhom : ∀ i j, (Y i j).IsHomogeneous m := by
    have := isHomogeneous_list_prod (List.ofFn (genMats p m)) (fun M hM i j => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hM
      exact isHomogeneous_X _ _)
    simpa using this
  rw [h2, trace_coeffMat, trace_rho, coeff_coeff_det_one_add_X_smul_of_deg Y (by omega) hhom (2 * p) (p ^ 2) _
    (by rw [degree_onesExp, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring)]
  -- the sign: `Z_0 ↦ -Z_0`
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set c : Fin (k + 1) × Fin p × Fin p → ℤ := fun v => if v.1 = 0 then -1 else 1 with hc
  set S : MvPolynomial (Fin (k + 1) × Fin p × Fin p) ℤ →ₐ[ℤ] MvPolynomial (Fin (k + 1) × Fin p × Fin p) ℤ :=
    aeval fun v : Fin (k + 1) × Fin p × Fin p => C (c v) * X v with hSdef
  have hSY : S.mapMatrix Y = -Y := by
    rw [hYdef, map_list_prod, List.map_ofFn, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ← neg_mul]
    congr 1
    · refine Matrix.ext fun x y => ?_
      simp [S, c, genMats]
    · congr 1
      refine congrArg List.ofFn (funext fun i => Matrix.ext fun x y => ?_)
      simp [S, c, genMats, Fin.succ_ne_zero]
  have hS : S ((1 + Y).det ^ (2 * p)) = (1 - Y).det ^ (2 * p) := by
    rw [map_pow, AlgHom.map_det, map_add, map_one, hSY, sub_eq_add_neg]
  have hc1 : (onesExp (Fin (k + 1) × Fin p × Fin p)).prod (fun v e => c v ^ e) = -1 := by
    have hsupp : (onesExp (Fin (k + 1) × Fin p × Fin p)).support = univ := by ext v; simp
    rw [Finsupp.prod, hsupp]
    simp only [onesExp_apply, pow_one]
    rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
    have hodd : Odd (p * p) := (hp.odd_of_ne_two hp2).mul (hp.odd_of_ne_two hp2)
    simp [hc, Fin.succ_ne_zero, Fintype.card_prod, hodd.neg_one_pow]
  have hJ := J_eval_neg (p := p) (k + 1) hm (2 * p)
  rw [← hS, coeff_aeval_C_mul_X', hc1] at hJ
  push_cast at hJ
  rw [hJ]
  ring

end AlonTarsiTwoP
