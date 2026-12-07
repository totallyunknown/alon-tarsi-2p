/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Defs
import AlonTarsiTwoP.Words

/-!
# The boundary operator and the four-quadrant formula (Section 2.1)

Let `r ≥ 1`, `n = 2r` and `V = ℤ^n`. The `r`-subsets of `[n]` are `Sub r`; for `S ∈ Sub r` the sign
`ε(S) = sort(s_1, …, s_r, t_1, …, t_r)` with `S = {s_1 < ⋯ < s_r}`, `Sᶜ = {t_1 < ⋯ < t_r}` is `eps S`.
The space `W = (Λ^r V)^{⊗ r}` has the basis `e_I`, `I ∈ (Sub r)^r` (`Tup r`); operators on `W` are matrices indexed
by `Tup r`.

* `IsArray I J a`: `a` is an `r × r` array with entries in `[n]` whose `i`-th row consists of the elements of `I_i`
  and whose `j`-th column consists of the elements of `J_j` (the set `𝒜(I, J)` of the paper).
* `Q r`: the boundary operator, `Q_{J,I} = ∑_{a ∈ 𝒜(I,J)} ∏_i sort(a_{i1}, …, a_{ir}) ∏_j sort(a_{1j}, …, a_{rj})`.
* `H r`: `H e_I = ε(I) e_{Iᶜ}` with `ε(I) = ∏_i ε(I_i)`.
* `QH r = H Q H⁻¹`: the Hodge conjugate `Q^H` of `Q`.

## Main statements

* `eps_mul_eps_compl`, `H_mul_H`, `H_transpose`, `Q_transpose`: the sign relations of Section 2.1.

Proposition 2.1 (`four_quadrant`) is proved in `AlonTarsiTwoP.FourQuadrant`, which uses the sign lemmas of
`AlonTarsiTwoP.Compound`.
-/

namespace AlonTarsiTwoP

open Finset Matrix
open scoped Nat

variable (r : ℕ)

/-- The `r`-subsets of `[2r]`. -/
abbrev Sub := KSub (Fin (2 * r)) r

variable {r}

/-- The complement of an `r`-subset of `[2r]`. -/
def Sub.compl (S : Sub r) : Sub r :=
  ⟨S.1ᶜ, by rw [card_compl, Fintype.card_fin, S.2]; omega⟩

/-- `ε(S) = sort(s_1, …, s_r, t_1, …, t_r)`, where `S = {s_1 < ⋯ < s_r}` and `Sᶜ = {t_1 < ⋯ < t_r}`. -/
def eps (S : Sub r) : ℤ := shuffleSign S.1

variable (r)

/-- The index set `(Sub r)^r` of the basis `e_I` of `W = (Λ^r V)^{⊗ r}`. -/
abbrev Tup := Fin r → Sub r

variable {r}

/-- `Iᶜ = (I_1ᶜ, …, I_rᶜ)`. -/
def Tup.compl (I : Tup r) : Tup r := fun i => (I i).compl

/-- `ε(I) = ∏_i ε(I_i)`. -/
def epsTup (I : Tup r) : ℤ := ∏ i, eps (I i)

/-- `a ∈ 𝒜(I, J)`: the `i`-th row of the `r × r` array `a` consists of the elements of `I_i` and its `j`-th column
consists of the elements of `J_j`. -/
def IsArray (I J : Tup r) (a : Fin r → Fin r → Fin (2 * r)) : Prop :=
  (∀ i, univ.image (a i) = (I i).1) ∧ ∀ j, univ.image (fun i => a i j) = (J j).1

instance (I J : Tup r) : DecidablePred (IsArray I J) := fun _ => by
  unfold IsArray; infer_instance

variable (r)

/-- The boundary operator `Q` on `W`:
`Q_{J,I} = ∑_{a ∈ 𝒜(I,J)} ∏_i sort(a_{i1}, …, a_{ir}) ∏_j sort(a_{1j}, …, a_{rj})`. -/
def Q : Matrix (Tup r) (Tup r) ℤ := fun J I =>
  ∑ a ∈ univ.filter (IsArray I J), (∏ i, sortSign (a i)) * ∏ j, sortSign (fun i => a i j)

/-- The operator `H e_I = ε(I) e_{Iᶜ}` on `W`. -/
def H : Matrix (Tup r) (Tup r) ℤ := fun J I => if J = I.compl then epsTup I else 0

/-- The Hodge conjugate `Q^H = H Q H⁻¹` of the boundary operator. -/
noncomputable def QH : Matrix (Tup r) (Tup r) ℤ := H r * Q r * (H r)⁻¹

variable {r}

/-! ## Sign relations -/

/-- `sgn(A, Aᶜ) sgn(Aᶜ, A) = (-1)^(|A| |Aᶜ|)`. -/
lemma shuffleSign_mul_compl {κ : Type*} [Fintype κ] [LinearOrder κ] (A : Finset κ) : shuffleSign A * shuffleSign Aᶜ = (-1) ^ (#A * #Aᶜ) := by
  classical
  rw [shuffleSign, shuffleSign, compl_compl, ← pow_add]
  congr 1
  have h1 : #{x ∈ Aᶜ ×ˢ A | x.2 < x.1} = #{x ∈ A ×ˢ Aᶜ | x.1 < x.2} := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ <;> intro x hx <;> simp_all
  rw [h1, ← card_product, ← card_filter_add_card_filter_not (s := A ×ˢ Aᶜ) (fun x : κ × κ => x.2 < x.1)]
  congr 1
  refine card_nbij' id id ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_product, mem_compl, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · exact not_lt.2 h.le
    · exact absurd (h ▸ hx.1.1) hx.1.2
    · exact absurd h (not_lt.2 hx.2.le)
  · intro x hx
    simp only [coe_filter, mem_product, mem_compl, Set.mem_ofPred_eq, not_lt] at hx ⊢
    refine ⟨hx.1, lt_of_le_of_ne hx.2 ?_⟩
    intro h; exact hx.1.2 (h ▸ hx.1.1)
  · intro x _; rfl
  · intro x _; rfl

/-- `(-1)^(r*r) = (-1)^r`. -/
lemma neg_one_pow_mul_self (r : ℕ) : (-1 : ℤ) ^ (r * r) = (-1) ^ r := by
  rcases Nat.even_or_odd r with h | h
  · rw [h.neg_one_pow, (h.mul_right r).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul h).neg_one_pow]


/-- `ε(S) ε(Sᶜ) = (-1)^(r^2) = (-1)^r`. -/
theorem eps_mul_eps_compl (S : Sub r) : eps S * eps S.compl = (-1) ^ r := by
  rw [eps, eps, Sub.compl, shuffleSign_mul_compl, card_compl, Fintype.card_fin, S.2,
    show 2 * r - r = r by omega, neg_one_pow_mul_self]

/-- `ε(S)^2 = 1`. -/
lemma eps_sq (S : Sub r) : eps S * eps S = 1 := by
  rw [eps, shuffleSign, ← pow_add, ← two_mul, pow_mul]; simp

/-- `ε(Sᶜ) = (-1)^r ε(S)`. -/
lemma eps_compl (S : Sub r) : eps S.compl = (-1) ^ r * eps S := by
  have h := eps_mul_eps_compl S
  linear_combination (-(eps S.compl)) * eps_sq S + eps S * h

/-- `(Sᶜ)ᶜ = S`. -/
lemma Sub.compl_compl (S : Sub r) : S.compl.compl = S := by
  apply Subtype.ext; simp [Sub.compl]

/-- `(Iᶜ)ᶜ = I`. -/
lemma Tup.compl_compl (I : Tup r) : I.compl.compl = I := by
  funext i; exact Sub.compl_compl _


/-- `ε(Iᶜ) ε(I) = (-1)^r`. -/
lemma epsTup_compl_mul (I : Tup r) : epsTup I.compl * epsTup I = (-1) ^ r := by
  rw [epsTup, epsTup, ← prod_mul_distrib]
  have h : ∀ i, eps (I.compl i) * eps (I i) = (-1) ^ r := fun i => by
    rw [mul_comm]; exact eps_mul_eps_compl (I i)
  rw [Fintype.prod_congr _ _ h, prod_const, card_univ, Fintype.card_fin, ← pow_mul, neg_one_pow_mul_self]

/-- `ε(I)^2 = 1`. -/
lemma epsTup_sq (I : Tup r) : epsTup I * epsTup I = 1 := by
  rw [epsTup, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => eps_sq (I i)

/-- `ε(Iᶜ) = (-1)^r ε(I)`. -/
lemma epsTup_compl (I : Tup r) : epsTup I.compl = (-1) ^ r * epsTup I := by
  linear_combination (-(epsTup I.compl)) * epsTup_sq I + epsTup I * epsTup_compl_mul I

/-- `H^2 = (-1)^r`. -/
theorem H_mul_H : H r * H r = (-1 : ℤ) ^ r • (1 : Matrix (Tup r) (Tup r) ℤ) := by
  ext J I
  rw [mul_apply, Matrix.smul_apply, one_apply]
  simp only [H]
  rw [sum_eq_single I.compl]
  · rw [Tup.compl_compl, ite_eq_left rfl]
    by_cases hJ : J = I
    · subst hJ; rw [ite_eq_left rfl, ite_eq_left rfl, epsTup_compl_mul]; simp
    · rw [ite_eq_right hJ, ite_eq_right hJ]; simp
  · intro K _ hK; rw [ite_eq_right hK]; simp
  · intro h; exact absurd (mem_univ _) h

/-- `H^T = (-1)^r H`. -/
theorem H_transpose : (H r)ᵀ = (-1 : ℤ) ^ r • H r := by
  ext J I
  rw [transpose_apply, Matrix.smul_apply]
  simp only [H, smul_eq_mul]
  by_cases hJ : J = I.compl
  · subst hJ
    rw [ite_eq_left (Tup.compl_compl I).symm, ite_eq_left rfl, epsTup_compl]
  · have hI : I ≠ J.compl := fun h => hJ (by rw [h, Tup.compl_compl])
    rw [ite_eq_right hI, ite_eq_right hJ, mul_zero]

/-- `Q` is symmetric: transposing the arrays exchanges `𝒜(I, J)` and `𝒜(J, I)`. -/
theorem Q_transpose : (Q r)ᵀ = Q r := by
  ext J I
  rw [transpose_apply]
  simp only [Q]
  refine Finset.sum_nbij' (fun a i j => a j i) (fun a i j => a j i) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and, IsArray] at ha ⊢
    exact ⟨ha.2, ha.1⟩
  · intro a ha
    simp only [mem_filter, mem_univ, true_and, IsArray] at ha ⊢
    exact ⟨ha.2, ha.1⟩
  · intro a _; rfl
  · intro a _; rfl
  · intro a _; ring

/-- `H⁻¹ = (-1)^r H`. -/
theorem H_inv : (H r)⁻¹ = (-1 : ℤ) ^ r • H r := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, H_mul_H, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp

end AlonTarsiTwoP
