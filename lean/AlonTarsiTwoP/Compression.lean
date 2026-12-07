/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.FourQuadrant

/-!
# Compression for odd `r` and the trace formula for `D_{2p}` (Section 2.2)

Let `r` be odd and `E = Λ^r(Λ^r V)`, with the basis `e_{S_1} ∧ ⋯ ∧ e_{S_r}` indexed by the `r`-element sets
`{S_1, …, S_r}` of `r`-subsets (`ESet r`). The map `π : W → E`, `e_I ↦ e_{I_1} ∧ ⋯ ∧ e_{I_r}` is the matrix `piMat`:
`π(e_I) = sort(I) e_{set(I)}` if the entries of `I` are distinct, and `0` otherwise, where `sort` refers to a fixed
linear order on `Sub r` (any order works; we use the order transported along `subEquiv r : Sub r ≃ Fin (card (Sub r))`
and do not declare it as an instance, to avoid a clash with the inclusion order of the subtype). The operators induced by
`Q` and `H` on `E` are `Qbar = π Q s` and `Hbar = π H s`, where `s : E → W` sends `e_A` to `e_I` for the increasing
enumeration `I` of `A` (`secMat`).

* `compression` (**Lemma 2.2**): `π Q = Q̄ π`, `π H = H̄ π`; every word of positive length in `Q` and `Q^H` has the
  same trace on `W` as the corresponding word in `Q̄` and `Q̄^H = H̄ Q̄ H̄⁻¹` on `E`; every entry of `Q̄` is divisible by
  `r!`.

From now on `r = p` is an odd prime, `γ = (-1)^binom(p, 2)` (`gamma`),
`N = (γ / p!) Q̄`, `T = H̄ N H̄⁻¹`, `M = T N`.

* `digit_trace` (**equation (2.1)**): `D_{2p} = -(p!)^4 Tr_E(M^2)`.

## Proof of Lemma 2.2

For odd `r`, `Q` is antisymmetric under permutations of the tensor factors in both indices (`Q_perm_right`,
`Q_perm_left`: permuting the rows of the arrays changes the sort sign of each of the `r` columns by `sgn σ`). Every
matrix `X` that is antisymmetric in its column index (`RightAnti`) factors through `π`: `X = X s π`
(`RightAnti.mul_sec_pi`); this applies to `Q`, to `π H` and to every word of positive length in `Q` and `Q^H`, which
gives the intertwining relations and, with `π s = 1`, the equality of traces. Finally
`Q̄_{B,A} = r! Q_{sortE B, sortE A}` (`Qbar_apply`): the `r!` orderings of `B` contribute equally.
-/

namespace AlonTarsiTwoP

open Finset Matrix
open scoped Nat

variable (r : ℕ)

/-- A numbering of the `r`-subsets of `[2r]`; the basis vectors of `E` are ordered wedges with respect to it. -/
noncomputable def subEquiv : Sub r ≃ Fin (Fintype.card (Sub r)) := Fintype.equivFin (Sub r)

/-- The index set of the basis of `E = Λ^r(Λ^r V)`: the `r`-element sets of `r`-subsets of `[2r]`. -/
abbrev ESet := KSub (Sub r) r

variable {r}

/-- The numbers of the members of `A ∈ ESet r`. -/
noncomputable def ESet.numbers (A : ESet r) : KSub (Fin (Fintype.card (Sub r))) r :=
  ⟨A.1.map (subEquiv r).toEmbedding, by rw [card_map, A.2]⟩

/-- The increasing enumeration of an element of `ESet r` (with respect to `subEquiv r`), as a basis index of `W`. -/
noncomputable def sortE (A : ESet r) : Tup r := fun i => (subEquiv r).symm (A.numbers.enum i)

variable (r)

/-- The map `π : W → E`, `e_I ↦ e_{I_1} ∧ ⋯ ∧ e_{I_r} = sort(I) e_{set(I)}` (zero if two entries agree); the sort sign
refers to the numbering `subEquiv r`. -/
noncomputable def piMat : Matrix (ESet r) (Tup r) ℤ := fun A I =>
  if univ.image I = A.1 then sortSign (fun i => subEquiv r (I i)) else 0

/-- The section `s : E → W`, `e_A ↦ e_{sortE A}`. -/
noncomputable def secMat : Matrix (Tup r) (ESet r) ℤ := fun I A => if I = sortE A then 1 else 0

/-- The operator `Q̄` on `E` induced by `Q`: `Q̄ e_A = π(Q e_{sortE A})`. -/
noncomputable def Qbar : Matrix (ESet r) (ESet r) ℤ := piMat r * Q r * secMat r

/-- The operator `H̄` on `E` induced by `H`. -/
noncomputable def Hbar : Matrix (ESet r) (ESet r) ℤ := piMat r * H r * secMat r

/-- The Hodge conjugate `Q̄^H = H̄ Q̄ H̄⁻¹` on `E`. -/
noncomputable def QbarH : Matrix (ESet r) (ESet r) ℤ := Hbar r * Qbar r * (Hbar r)⁻¹

variable {r}


/-- A strictly increasing word has sort sign `1`. -/
lemma sortSign_of_strictMono {α : Type*} [LinearOrder α] {k : ℕ} {w : Fin k → α} (hw : StrictMono w) :
    sortSign w = 1 := by
  refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
  rw [ite_eq_right]
  rintro ⟨hij, hji⟩
  exact lt_asymm (hw hij) hji

/-- The increasing enumeration of `A` has image `A`. -/
lemma image_sortE (A : ESet r) : univ.image (sortE A) = A.1 := by
  ext S
  constructor
  · intro hS
    obtain ⟨i, -, rfl⟩ := mem_image.1 hS
    have := Finset.orderEmbOfFin_mem A.numbers.1 A.numbers.2 i
    simp only [ESet.numbers, mem_map, Equiv.coe_toEmbedding] at this
    obtain ⟨T, hT, hTe⟩ := this
    simp only [sortE, KSub.enum, ESet.numbers, ← hTe, Equiv.symm_apply_apply]
    exact hT
  · intro hS
    have hmem : subEquiv r S ∈ A.numbers.1 := by
      simp only [ESet.numbers, mem_map, Equiv.coe_toEmbedding]; exact ⟨S, hS, rfl⟩
    rw [← Finset.image_orderEmbOfFin_univ A.numbers.1 A.numbers.2] at hmem
    obtain ⟨i, -, hi⟩ := mem_image.1 hmem
    exact mem_image.2 ⟨i, mem_univ _, by simp only [sortE, KSub.enum, hi, Equiv.symm_apply_apply]⟩

/-- `π s = 1`: the section `e_A ↦ e_{sortE A}` is a right inverse of `π`. -/
theorem piMat_mul_secMat : piMat r * secMat r = 1 := by
  ext B A
  rw [mul_apply, one_apply, sum_eq_single (sortE A)]
  · simp only [secMat, piMat, image_sortE, ↓reduceIte, mul_one]
    by_cases hAB : A.1 = B.1
    · rw [ite_eq_left hAB, ite_eq_left (Subtype.ext hAB.symm)]
      have : (fun i => subEquiv r (sortE A i)) = fun i => A.numbers.1.orderEmbOfFin A.numbers.2 i := by
        funext i; simp [sortE, KSub.enum]
      rw [this]
      exact sortSign_of_strictMono (A.numbers.1.orderEmbOfFin A.numbers.2).strictMono
    · rw [ite_eq_right hAB, ite_eq_right (fun h => hAB (congrArg Subtype.val h).symm)]
  · intro I _ hI; simp [secMat, hI]
  · intro h; exact absurd (mem_univ _) h

/-! ## Proof of Lemma 2.2 -/

lemma IsArray.row_injective {I J : Tup r} {a : Fin r → Fin r → Fin (2 * r)} (h : IsArray I J a) (i : Fin r) :
    Function.Injective (a i) :=
  injective_of_image_eq (h.1 i) (I i).2

lemma IsArray.col_injective {I J : Tup r} {a : Fin r → Fin r → Fin (2 * r)} (h : IsArray I J a) (j : Fin r) :
    Function.Injective (fun i => a i j) :=
  injective_of_image_eq (h.2 j) (J j).2

lemma sign_pow_odd {k : ℕ} (σ : Equiv.Perm (Fin k)) (hr : Odd r) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) ^ r = Equiv.Perm.sign σ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp [hr.neg_one_pow]

/-- For odd `r`, `Q P_σ = sgn(σ) Q`: permuting the tensor factors of the column index. -/
theorem Q_perm_right (hr : Odd r) (J I : Tup r) (σ : Equiv.Perm (Fin r)) :
    Q r J (fun i => I (σ i)) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * Q r J I := by
  simp only [Q, Finset.mul_sum]
  refine Finset.sum_nbij' (fun a i => a (σ.symm i)) (fun a i => a (σ i)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and, IsArray] at ha ⊢
    exact ⟨fun i => by simpa using ha.1 (σ.symm i), fun j => by
      rw [← ha.2 j]; ext x; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨σ i, by simpa using hi⟩⟩⟩
  · intro a ha
    simp only [mem_filter, mem_univ, true_and, IsArray] at ha ⊢
    exact ⟨fun i => ha.1 (σ i), fun j => by
      rw [← ha.2 j]; ext x; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩⟩
  · intro a _; funext i; simp
  · intro a _; funext i; simp
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    have hrow : ∏ i, sortSign (a i) = ∏ i, sortSign (a (σ.symm i)) :=
      (Equiv.prod_comp σ.symm (fun i => sortSign (a i))).symm
    have hcol : ∀ j, sortSign (fun i => a i j) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        sortSign (fun i => a (σ.symm i) j) := by
      intro j
      have hinj : Function.Injective (fun i => a (σ.symm i) j) := (ha.col_injective j).comp σ.symm.injective
      have := sortSign_comp_perm (fun i => a (σ.symm i) j) hinj σ
      simp only [Equiv.symm_apply_apply] at this
      exact this
    rw [hrow, Fintype.prod_congr _ _ hcol, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      sign_pow_odd σ hr]
    ring

/-- For odd `r`, `P_σ Q = sgn(σ) Q`. -/
theorem Q_perm_left (hr : Odd r) (J I : Tup r) (σ : Equiv.Perm (Fin r)) :
    Q r (fun i => J (σ i)) I = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * Q r J I := by
  have h := congrFun (congrFun (Q_transpose (r := r)) I) (fun i => J (σ i))
  have h' := congrFun (congrFun (Q_transpose (r := r)) I) J
  rw [transpose_apply] at h h'
  exact h.trans ((Q_perm_right hr I J σ).trans (congrArg _ h'.symm))

/-- Antisymmetry in the column index: `X P_σ = sgn(σ) X`. -/
def RightAnti {ρ : Type*} (X : Matrix ρ (Tup r) ℤ) : Prop :=
  ∀ J (I : Tup r) (σ : Equiv.Perm (Fin r)), X J (fun i => I (σ i)) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * X J I

lemma rightAnti_Q (hr : Odd r) : RightAnti (Q r) := fun J I σ => Q_perm_right hr J I σ

lemma RightAnti.mul_left {ρ ρ' : Type*} [Fintype ρ] {X : Matrix ρ (Tup r) ℤ} (hX : RightAnti X)
    (Y : Matrix ρ' ρ ℤ) : RightAnti (Y * X) := by
  intro J I σ
  simp only [mul_apply, hX _ I σ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  ring

lemma RightAnti.smul {ρ : Type*} {X : Matrix ρ (Tup r) ℤ} (hX : RightAnti X) (c : ℤ) : RightAnti (c • X) := by
  intro J I σ
  simp only [Matrix.smul_apply, smul_eq_mul, hX J I σ]
  ring

lemma mul_H_apply {ρ : Type*} (X : Matrix ρ (Tup r) ℤ) (J : ρ) (I : Tup r) :
    (X * H r) J I = X J I.compl * epsTup I := by
  rw [mul_apply, Finset.sum_eq_single I.compl]
  · simp [H]
  · intro K _ hK; simp [H, hK]
  · intro h; exact absurd (mem_univ _) h

lemma epsTup_perm (I : Tup r) (σ : Equiv.Perm (Fin r)) : epsTup (fun i => I (σ i)) = epsTup I :=
  Equiv.prod_comp σ (fun i => eps (I i))

lemma RightAnti.mul_H {ρ : Type*} {X : Matrix ρ (Tup r) ℤ} (hX : RightAnti X) : RightAnti (X * H r) := by
  intro J I σ
  rw [mul_H_apply, mul_H_apply, epsTup_perm, show Tup.compl (fun i => I (σ i)) = fun i => I.compl (σ i) from rfl,
    hX J I.compl σ]
  ring

/-- The image of an element of `Tup r` with distinct entries, as a basis index of `E`. -/
def Tup.toESet (I : Tup r) (hI : Function.Injective I) : ESet r :=
  ⟨univ.image I, by rw [card_image_of_injective _ hI, card_fin]⟩

/-- A tuple with distinct entries is the increasing enumeration of its image, composed with a permutation; the sort
sign is the sign of that permutation. -/
lemma exists_sortE_perm (I : Tup r) (hI : Function.Injective I) :
    ∃ σ : Equiv.Perm (Fin r), (∀ i, I i = sortE (I.toESet hI) (σ i)) ∧
      sortSign (fun i => subEquiv r (I i)) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  set v : Fin r → Fin (Fintype.card (Sub r)) := fun i => subEquiv r (I i)
  have hv : Function.Injective v := (subEquiv r).injective.comp hI
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective v hv
  have himg : univ.image v = ((I.toESet hI).numbers).1 := by
    ext x; simp [ESet.numbers, Tup.toESet, v, Equiv.eq_symm_apply]
  refine ⟨σ, fun i => ?_, ?_⟩
  · have h1 := hσ i
    simp only [sortE, KSub.enum]
    apply (subEquiv r).injective
    rw [Equiv.apply_symm_apply]
    exact h1.trans (orderEmbOfFin_congr himg _ _ _)
  · exact sortSign_eq_sign v σ _ (OrderEmbedding.strictMono _) hσ

/-- A right antisymmetric matrix vanishes on tuples with a repeated entry. -/
lemma RightAnti.eq_zero {ρ : Type*} {X : Matrix ρ (Tup r) ℤ} (hX : RightAnti X) (J : ρ) {I : Tup r}
    (hI : ¬ Function.Injective I) : X J I = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, I i = I j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hI fun a b h => hc a b h
  have := hX J I (Equiv.swap i j)
  rw [swap_comp_eq I hij, Equiv.Perm.sign_swap hne] at this
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at this
  omega

lemma mul_secMat_apply {ρ : Type*} (X : Matrix ρ (Tup r) ℤ) (J : ρ) (A : ESet r) :
    (X * secMat r) J A = X J (sortE A) := by
  rw [mul_apply, Finset.sum_eq_single (sortE A)]
  · simp [secMat]
  · intro K _ hK; simp [secMat, hK]
  · intro h; exact absurd (mem_univ _) h

/-- A right antisymmetric matrix factors through `π`: `X = X s π`. -/
theorem RightAnti.mul_sec_pi {ρ : Type*} {X : Matrix ρ (Tup r) ℤ} (hX : RightAnti X) :
    X * (secMat r * piMat r) = X := by
  ext J I
  rw [← Matrix.mul_assoc, mul_apply]
  by_cases hI : Function.Injective I
  · obtain ⟨σ, hσ, hsign⟩ := exists_sortE_perm I hI
    rw [Finset.sum_eq_single (I.toESet hI)]
    · have hpi : piMat r (I.toESet hI) I = sortSign (fun i => subEquiv r (I i)) := by
        rw [piMat, ite_eq_left (show univ.image I = (I.toESet hI).1 from rfl)]
      rw [mul_secMat_apply, hpi, hsign]
      have : I = fun i => sortE (I.toESet hI) (σ i) := funext hσ
      conv_rhs => rw [this, hX]
      ring
    · intro A _ hA
      rw [piMat, ite_eq_right, mul_zero]
      intro h; exact hA (Subtype.ext h.symm)
    · intro h; exact absurd (mem_univ _) h
  · rw [hX.eq_zero J hI]
    refine Finset.sum_eq_zero fun A _ => ?_
    rw [piMat, ite_eq_right, mul_zero]
    intro h; exact hI (injective_of_image_eq h A.2)

lemma rightAnti_piMat : RightAnti (piMat r) := by
  intro A I σ
  rw [piMat, piMat, image_comp_perm]
  by_cases h : univ.image I = A.1
  · rw [ite_eq_left h, ite_eq_left h]
    have hI : Function.Injective I := injective_of_image_eq h A.2
    exact sortSign_comp_perm (fun i => subEquiv r (I i)) ((subEquiv r).injective.comp hI) σ
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- `Q̄_{B,A} = r! Q_{sortE B, sortE A}`. -/
lemma Qbar_apply (hr : Odd r) (B A : ESet r) : Qbar r B A = (r ! : ℤ) * Q r (sortE B) (sortE A) := by
  rw [Qbar, mul_secMat_apply, mul_apply]
  have hsortE : Function.Injective (sortE B) := injective_of_image_eq (image_sortE B) B.2
  have hpi1 : sortSign (fun i => subEquiv r (sortE B i)) = 1 := by
    have : (fun i => subEquiv r (sortE B i)) = fun i => B.numbers.1.orderEmbOfFin B.numbers.2 i := by
      funext i; simp [sortE, KSub.enum]
    rw [this]
    exact sortSign_of_strictMono (B.numbers.1.orderEmbOfFin B.numbers.2).strictMono
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun J : Tup r => univ.image J = B.1)]
  have h0 : ∑ J ∈ univ.filter (fun J : Tup r => ¬ univ.image J = B.1), piMat r B J * Q r J (sortE A) = 0 :=
    Finset.sum_eq_zero fun J hJ => by rw [piMat, ite_eq_right (mem_filter.1 hJ).2, zero_mul]
  rw [h0, add_zero]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      piMat r B (fun i => sortE B (σ i)) * Q r (fun i => sortE B (σ i)) (sortE A) = Q r (sortE B) (sortE A) := by
    intro σ
    rw [piMat, image_comp_perm, image_sortE, ite_eq_left rfl,
      sortSign_comp_perm (fun i => subEquiv r (sortE B i)) ((subEquiv r).injective.comp hsortE) σ, hpi1,
      Q_perm_left hr]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [← Finset.sum_bij (s := (univ : Finset (Equiv.Perm (Fin r)))) (fun σ _ => fun i => sortE B (σ i))
    (fun σ _ => mem_filter.2 ⟨mem_univ _, by rw [image_comp_perm, image_sortE]⟩)
    (fun σ _ τ _ h => Equiv.ext fun i => hsortE (congrFun h i))
    (fun J hJ => ?_) (fun σ _ => (hterm σ).symm)]
  · rw [Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · have hJ' := (mem_filter.1 hJ).2
    have hJinj : Function.Injective J := injective_of_image_eq hJ' B.2
    obtain ⟨σ, hσ, -⟩ := exists_sortE_perm J hJinj
    have hE : Tup.toESet J hJinj = B := Subtype.ext hJ'
    rw [hE] at hσ
    exact ⟨σ, mem_univ _, funext fun i => (hσ i).symm⟩

/-- **Lemma 2.2** (compression). Let `r` be odd. Then `π Q = Q̄ π` and `π H = H̄ π`; every word of positive length in
`Q` and `Q^H` has the same trace on `W` as the corresponding word in `Q̄` and `Q̄^H` on `E`; and every entry of `Q̄`
is divisible by `r!`. -/
theorem compression (hr : Odd r) :
    piMat r * Q r = Qbar r * piMat r ∧ piMat r * H r = Hbar r * piMat r ∧
      (∀ w : List Bool, w ≠ [] → trace (wordEval (Q r) (QH r) w) = trace (wordEval (Qbar r) (QbarH r) w)) ∧
      ∀ B A, (r ! : ℤ) ∣ Qbar r B A := by
  have h1 : piMat r * Q r = Qbar r * piMat r := by
    rw [Qbar, Matrix.mul_assoc, Matrix.mul_assoc, (rightAnti_Q hr).mul_sec_pi]
  have h2 : piMat r * H r = Hbar r * piMat r := by
    rw [Hbar, Matrix.mul_assoc (piMat r * H r), rightAnti_piMat.mul_H.mul_sec_pi]
  have hHH : Hbar r * Hbar r = (-1 : ℤ) ^ r • (1 : Matrix (ESet r) (ESet r) ℤ) := by
    calc Hbar r * Hbar r = Hbar r * Hbar r * (piMat r * secMat r) := by rw [piMat_mul_secMat, Matrix.mul_one]
      _ = Hbar r * (Hbar r * piMat r) * secMat r := by simp only [Matrix.mul_assoc]
      _ = piMat r * (H r * H r) * secMat r := by
          rw [← h2, ← Matrix.mul_assoc, ← h2]; simp only [Matrix.mul_assoc]
      _ = (-1 : ℤ) ^ r • (1 : Matrix (ESet r) (ESet r) ℤ) := by
          rw [H_mul_H, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, piMat_mul_secMat]
  have hHinv : (Hbar r)⁻¹ = (-1 : ℤ) ^ r • Hbar r := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, hHH, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
  have hpiHinv : piMat r * (H r)⁻¹ = (Hbar r)⁻¹ * piMat r := by
    rw [H_inv, hHinv, Matrix.mul_smul, Matrix.smul_mul, h2]
  have hQH : piMat r * QH r = QbarH r * piMat r := by
    rw [QH, QbarH, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.mul_assoc (Hbar r), h1,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (piMat r), hpiHinv]
    simp only [Matrix.mul_assoc]
  have hword : ∀ w : List Bool, piMat r * wordEval (Q r) (QH r) w = wordEval (Qbar r) (QbarH r) w * piMat r := by
    intro w
    induction w with
    | nil => simp
    | cons b w ih =>
      rw [wordEval_cons, wordEval_cons, ← Matrix.mul_assoc]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h1, Matrix.mul_assoc, ih, Matrix.mul_assoc]
      · simp only [↓reduceIte]
        rw [hQH, Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hQHanti : RightAnti (QH r) := by
    rw [QH, H_inv, Matrix.mul_smul, Matrix.mul_assoc]
    exact ((rightAnti_Q hr).mul_H.mul_left (H r)).smul _
  have hanti : ∀ w : List Bool, w ≠ [] → RightAnti (wordEval (Q r) (QH r) w) := by
    intro w hw
    induction w with
    | nil => exact absurd rfl hw
    | cons b w ih =>
      rw [wordEval_cons]
      by_cases hw' : w = []
      · subst hw'
        rw [wordEval_nil, Matrix.mul_one]
        cases b
        · exact rightAnti_Q hr
        · exact hQHanti
      · exact (ih hw').mul_left _
  refine ⟨h1, h2, fun w hw => ?_, fun B A => ⟨Q r (sortE B) (sortE A), Qbar_apply hr B A⟩⟩
  rw [← (hanti w hw).mul_sec_pi, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hword,
    Matrix.mul_assoc, piMat_mul_secMat, Matrix.mul_one]

/-- `H̄^2 = (-1)^r`, so `H̄` is invertible with `H̄⁻¹ = (-1)^r H̄`. -/
theorem Hbar_mul_Hbar (hr : Odd r) : Hbar r * Hbar r = (-1 : ℤ) ^ r • (1 : Matrix (ESet r) (ESet r) ℤ) := by
  obtain ⟨-, h2, -, -⟩ := compression hr
  calc Hbar r * Hbar r = Hbar r * Hbar r * (piMat r * secMat r) := by rw [piMat_mul_secMat, Matrix.mul_one]
    _ = Hbar r * (Hbar r * piMat r) * secMat r := by simp only [Matrix.mul_assoc]
    _ = piMat r * (H r * H r) * secMat r := by
        rw [← h2, ← Matrix.mul_assoc, ← h2]; simp only [Matrix.mul_assoc]
    _ = (-1 : ℤ) ^ r • (1 : Matrix (ESet r) (ESet r) ℤ) := by
        rw [H_mul_H, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, piMat_mul_secMat]

/-- `det H̄` is a unit. -/
theorem isUnit_det_Hbar (hr : Odd r) : IsUnit (Hbar r).det := by
  have h := congrArg Matrix.det (Hbar_mul_Hbar hr)
  rw [det_mul, det_smul, det_one, mul_one] at h
  refine IsUnit.of_mul_eq_one ((Hbar r).det * ((-1 : ℤ) ^ r) ^ Fintype.card (ESet r)) ?_
  rw [← mul_assoc, h, ← mul_pow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_pow]

/-- Conjugation by `H̄` commutes with powers: `(H̄ X H̄⁻¹)^m = H̄ X^m H̄⁻¹`. -/
theorem conj_Hbar_pow (hr : Odd r) (X : Matrix (ESet r) (ESet r) ℤ) (m : ℕ) :
    (Hbar r * X * (Hbar r)⁻¹) ^ m = Hbar r * X ^ m * (Hbar r)⁻¹ := by
  have hu := isUnit_det_Hbar hr
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_nonsing_inv _ hu]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc Hbar r * X ^ m * (Hbar r)⁻¹ * (Hbar r * X * (Hbar r)⁻¹)
        = Hbar r * X ^ m * ((Hbar r)⁻¹ * Hbar r) * X * (Hbar r)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Hbar r * (X ^ m * X) * (Hbar r)⁻¹ := by rw [nonsing_inv_mul _ hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The trace is invariant under conjugation by `H̄`. -/
theorem trace_conj_Hbar (hr : Odd r) (X : Matrix (ESet r) (ESet r) ℤ) :
    trace (Hbar r * X * (Hbar r)⁻¹) = trace X := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_Hbar hr), Matrix.one_mul]

/-! ## The operators `N`, `T`, `M` -/

/-- The sign `γ = (-1)^binom(p, 2)`. -/
def gamma (p : ℕ) : ℤ := (-1) ^ p.choose 2

variable (p : ℕ)

/-- `N = (γ / p!) Q̄`, an integral operator on `E` by Lemma 2.2. -/
noncomputable def N : Matrix (ESet p) (ESet p) ℤ := fun B A => gamma p * (Qbar p B A / (p ! : ℤ))

/-- `T = H̄ N H̄⁻¹`, the Hodge conjugate of `N`. -/
noncomputable def T : Matrix (ESet p) (ESet p) ℤ := Hbar p * N p * (Hbar p)⁻¹

/-- `M = T N`. -/
noncomputable def M : Matrix (ESet p) (ESet p) ℤ := T p * N p

/-- The dimension `d = dim E` of `E = Λ^p(Λ^p ℤ^{2p})`. -/
noncomputable def dimE : ℕ := Fintype.card (ESet p)

variable {p}

/-- **Equation (2.1).** For an odd prime `p`, `D_{2p} = -(p!)^4 Tr_E(M^2)`. -/
theorem digit_trace (hp : p.Prime) (hp2 : p ≠ 2) : D (2 * p) = -((p ! : ℤ) ^ 4) * trace (M p * M p) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨h1, h2⟩ := four_quadrant (r := p) hp.pos
  obtain ⟨-, -, hw, hdvd⟩ := compression hodd
  have hγ : gamma p * gamma p = 1 := by
    rw [gamma, ← pow_add, ← two_mul, pow_mul]; simp
  -- `Q̄ = γ p! N`
  have hQ : Qbar p = (gamma p * p !) • N p := by
    ext B A
    rw [Matrix.smul_apply, smul_eq_mul]
    show Qbar p B A = gamma p * p ! * (gamma p * (Qbar p B A / p !))
    obtain ⟨q, hq⟩ := hdvd B A
    rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
    linear_combination (-(p ! : ℤ) * q) * hγ
  have hQH : QbarH p = (gamma p * p !) • T p := by
    rw [QbarH, hQ, T, Matrix.mul_smul, Matrix.smul_mul]
  have hword : trace ((QH p * Q p) ^ 2) = trace ((QbarH p * Qbar p) ^ 2) := by
    have := hw [true, false, true, false] (by simp)
    simpa [wordEval, sq, Matrix.mul_assoc] using this
  have key : (-1 : ℤ) ^ p * D (2 * p) = (p ! : ℤ) ^ 4 * trace (M p * M p) := by
    rw [h1, h2, hword, hQ, hQH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, trace_smul,
      smul_eq_mul, M, sq, sq]
    congr 1
    linear_combination ((p ! : ℤ) ^ 4 * (gamma p * gamma p + 1)) * hγ
  rw [hodd.neg_one_pow] at key
  linear_combination -key

end AlonTarsiTwoP
