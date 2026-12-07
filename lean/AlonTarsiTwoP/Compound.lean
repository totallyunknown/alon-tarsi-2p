/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Boundary

/-!
# Compound matrices, the Hodge star and the particle-hole identity

General linear algebra over a commutative ring `R` for a finite linear order `κ`; the basis of `Λ^k(R^κ)` consists of
the ordered wedges `e_C`, `C` a `k`-subset of `κ` (`KSub κ k`).

* `compound k X`: the matrix of `Λ^k(X)`, i.e. of the `k × k` minors of `X`.
* `hodgeMat k`: the integral Hodge star for `|κ| = 2k`, `⋆ e_A = ε(A) e_{Aᶜ}` with the shuffle sign `ε(A)`;
  `hodgeConj k X = ⋆ X ⋆⁻¹`.

## Main statements

* `compound_mul` (Cauchy-Binet), `compound_one`, `compound_transpose`: `Λ^k` is a functor; the proof identifies the
  compound matrix with the matrix of Mathlib's `exteriorPower.map` in the basis `Module.Basis.exteriorPower`.
* `hodgeMat_mul_self`, `isUnit_det_hodgeMat`, `hodgeConj_mul`: `⋆⋆ = (-1)^(k^2)`, and `σ = hodgeConj` is
  multiplicative.
* `sign_eq_sortSign`: the sign of a permutation of `Fin n` is `(-1)^(number of inversions)`;
  `sortSign_comp_perm`: `sort(w ∘ σ) = sgn(σ) sort(w)` for injective words;
  `sortSign_append_compl`: the sort sign of `C` followed by `Cᶜ` is the shuffle sign `ε(C)`.
* `compound_transpose_mul_pairMat_mul` (generalized Laplace expansion): the wedge pairing `P_{C,D}`, `e_C ∧ e_D =
  P_{C,D} e_κ`, satisfies `Λ^k(g)^T P Λ^k(g) = det(g) P`; `pairMat_apply`: `P_{C,D} = ε(C)` if `D = Cᶜ` and `0`
  otherwise, so `P = ⋆^T`.
* `hodgeConj_compound` (particle-hole identity): `⋆ Λ^k(g) ⋆⁻¹ = det(g) Λ^k(g^{-T})` for invertible `g` and
  `|κ| = 2k`.
-/

namespace AlonTarsiTwoP

open Finset Matrix
open scoped Nat

/-! ## Compound matrices and the Hodge star -/

section Compound

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- The matrix of `Λ^k(X)` in the basis of ordered wedges: the `k × k` minors of `X`. -/
def compound {R : Type*} [CommRing R] (k : ℕ) (X : Matrix κ κ R) : Matrix (KSub κ k) (KSub κ k) R :=
  fun B A => (X.submatrix B.enum A.enum).det

/-- The Hodge star of `Λ^k(ℤ^κ)` for `|κ| = 2k`: `⋆ f_A = sgn(A, Aᶜ) f_{Aᶜ}` (zero entries if `|κ| ≠ 2k`). -/
def hodgeMat (k : ℕ) : Matrix (KSub κ k) (KSub κ k) ℤ := fun B A => if B.1 = A.1ᶜ then shuffleSign A.1 else 0

/-- The Hodge conjugation `σ(X) = ⋆ X ⋆⁻¹` of an operator on `Λ^k(R^κ)`. -/
noncomputable def hodgeConj {R : Type*} [CommRing R] (k : ℕ) (X : Matrix (KSub κ k) (KSub κ k) R) :
    Matrix (KSub κ k) (KSub κ k) R :=
  (hodgeMat k).map (Int.castRingHom R) * X * ((hodgeMat k).map (Int.castRingHom R))⁻¹

/-! ### Cauchy-Binet

The compound matrix is the matrix of `⋀^k X` in Mathlib's basis `Module.Basis.exteriorPower` of ordered wedges, so it
is multiplicative by functoriality of `exteriorPower.map`. -/

section CauchyBinet

variable [DecidableEq κ] {R : Type*} [CommRing R]

/-- `k`-subsets as elements of Mathlib's `Set.powersetCard`. -/
def KSub.toPC {k : ℕ} : KSub κ k ≃ Set.powersetCard κ k where
  toFun A := ⟨A.1, A.2⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of `⋀^k R^κ` given by the ordered wedges of the standard basis. -/
noncomputable abbrev wedgeBasis (R : Type*) [CommRing R] (κ : Type*) [Fintype κ] [LinearOrder κ]
    [DecidableEq κ] (k : ℕ) :=
  (Pi.basisFun R κ).exteriorPower k

/-- The compound matrix is the matrix of `⋀^k X` in the basis of ordered wedges. -/
lemma compound_eq_toMatrix (k : ℕ) (X : Matrix κ κ R) :
    compound k X = (LinearMap.toMatrix (wedgeBasis R κ k) (wedgeBasis R κ k)
      (exteriorPower.map k (Matrix.toLin' X))).submatrix KSub.toPC KSub.toPC := by
  ext B A
  rw [submatrix_apply, LinearMap.toMatrix_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti, compound, ← det_transpose]
  congr 1
  ext i j
  simp [KSub.enum, KSub.toPC, Set.powersetCard.ofFinEmbEquiv_symm_apply, Matrix.toLin'_apply]

/-- **Cauchy-Binet**: the compound matrix is multiplicative, `Λ^k(XY) = Λ^k(X) Λ^k(Y)`. -/
theorem compound_mul (k : ℕ) (X Y : Matrix κ κ R) : compound k (X * Y) = compound k X * compound k Y := by
  rw [compound_eq_toMatrix, compound_eq_toMatrix, compound_eq_toMatrix, Matrix.toLin'_mul,
    exteriorPower.map_comp, LinearMap.toMatrix_comp _ (wedgeBasis R κ k), submatrix_mul_equiv]

/-- `Λ^k(1) = 1`. -/
theorem compound_one (k : ℕ) : compound k (1 : Matrix κ κ R) = 1 := by
  rw [compound_eq_toMatrix, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id,
    submatrix_one_equiv]

omit [Fintype κ] [DecidableEq κ] in
/-- `Λ^k(X^T) = Λ^k(X)^T`. -/
theorem compound_transpose (k : ℕ) (X : Matrix κ κ R) : compound k Xᵀ = (compound k X)ᵀ := by
  ext B A
  rw [transpose_apply, compound, compound, ← det_transpose, transpose_submatrix, transpose_transpose]

end CauchyBinet

/-! ### The Hodge star is invertible -/

/-- The complement of a `k`-subset of a set with `2k` elements. -/
def KSub.compl {k : ℕ} (hκ : Fintype.card κ = 2 * k) (A : KSub κ k) : KSub κ k :=
  ⟨A.1ᶜ, by rw [Finset.card_compl, hκ, A.2]; omega⟩

/-- `⋆⋆ = (-1)^(k^2)` on `Λ^k(R^κ)` for `|κ| = 2k`. -/
theorem hodgeMat_mul_self {k : ℕ} (hκ : Fintype.card κ = 2 * k) :
    hodgeMat (κ := κ) k * hodgeMat k = (-1 : ℤ) ^ (k * k) • (1 : Matrix (KSub κ k) (KSub κ k) ℤ) := by
  ext B A
  rw [mul_apply, Matrix.smul_apply, one_apply, Finset.sum_eq_single (KSub.compl hκ A)]
  · have h1 : hodgeMat (κ := κ) k (KSub.compl hκ A) A = shuffleSign A.1 := by
      simp [hodgeMat, KSub.compl]
    have h2 : hodgeMat (κ := κ) k B (KSub.compl hκ A) = if B = A then shuffleSign A.1ᶜ else 0 := by
      simp only [hodgeMat, KSub.compl, compl_compl]
      by_cases hBA : B = A
      · subst hBA; simp
      · rw [ite_eq_right (fun h => hBA (Subtype.ext h)), ite_eq_right hBA]
    rw [h1, h2]
    by_cases hBA : B = A
    · subst hBA
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm, shuffleSign_mul_compl, Finset.card_compl, B.2, hκ,
        show 2 * k - k = k by omega]
      simp
    · rw [ite_eq_right hBA, ite_eq_right hBA]; simp
  · intro C _ hC
    rw [show hodgeMat (κ := κ) k C A = 0 from ite_eq_right (fun h => hC (Subtype.ext h)), mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- The Hodge star has a unit determinant over every commutative ring. -/
theorem isUnit_det_hodgeMat {R : Type*} [CommRing R] {k : ℕ} (hκ : Fintype.card κ = 2 * k) :
    IsUnit ((hodgeMat (κ := κ) k).map (Int.castRingHom R)).det := by
  have h := congrArg Matrix.det (hodgeMat_mul_self (κ := κ) hκ)
  rw [det_mul, det_smul, det_one, mul_one] at h
  have hu : IsUnit (hodgeMat (κ := κ) k).det := by
    refine IsUnit.of_mul_eq_one ((hodgeMat (κ := κ) k).det * ((-1 : ℤ) ^ (k * k)) ^ Fintype.card (KSub κ k)) ?_
    rw [← mul_assoc, h, ← mul_pow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_pow]
  have := (Int.castRingHom R).map_det (hodgeMat (κ := κ) k)
  rw [RingHom.mapMatrix_apply] at this
  rw [← this]
  exact hu.map _

/-- The Hodge conjugation is multiplicative. -/
theorem hodgeConj_mul {R : Type*} [CommRing R] {k : ℕ} (hκ : Fintype.card κ = 2 * k)
    (X Y : Matrix (KSub κ k) (KSub κ k) R) : hodgeConj k X * hodgeConj k Y = hodgeConj k (X * Y) := by
  simp only [hodgeConj, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc ((hodgeMat k).map (Int.castRingHom R))⁻¹, nonsing_inv_mul _ (isUnit_det_hodgeMat hκ),
    Matrix.one_mul]

end Compound

/-! ## Signs of permutations and shuffles -/

/-- On `Fin n`, the sign of a permutation is Mathlib's inversion count `signAux`. -/
lemma sign_eq_signAux {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.signAux_mul, ih, Equiv.Perm.sign_swap hxy, Equiv.Perm.signAux_swap hxy]

/-- The sign of a permutation of `Fin n` is the sort sign of the word `σ(0), …, σ(n-1)`. -/
theorem sign_eq_sortSign {n : ℕ} (σ : Equiv.Perm (Fin n)) : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = sortSign σ := by
  rw [sign_eq_signAux, Equiv.Perm.signAux, Units.coe_prod, sortSign, Equiv.Perm.finPairsLT, Finset.prod_sigma,
    Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun b : Fin n => b < a)]
  have h1 : ∏ b ∈ univ.filter (fun b : Fin n => ¬ b < a), (if b < a ∧ σ a < σ b then (-1 : ℤ) else 1) = 1 :=
    Finset.prod_eq_one fun b hb => ite_eq_right (fun h => (mem_filter.1 hb).2 h.1)
  rw [h1, mul_one]
  have hs : (range a).attachFin (fun _ hm => (mem_range.1 hm).trans a.2) = univ.filter (fun b : Fin n => b < a) := by
    ext b; simp only [mem_attachFin, mem_range, mem_filter, mem_univ, true_and, Fin.lt_def]
  rw [hs]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hba : b < a := (mem_filter.1 hb).2
  have hne : σ a ≠ σ b := fun h => (ne_of_lt hba).symm (σ.injective h)
  by_cases h : σ a < σ b
  · rw [ite_eq_left h.le, ite_eq_left ⟨hba, h⟩]; rfl
  · rw [ite_eq_right (fun h' => h (lt_of_le_of_ne h' hne)), ite_eq_right (fun h' => h h'.2)]; rfl

/-- The sort sign is invariant under an order isomorphism of the letters. -/
lemma sortSign_comp_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ} (e : α ≃o β) (w : Fin k → α) :
    sortSign (fun i => e (w i)) = sortSign w := by
  simp only [sortSign, e.lt_iff_lt]

/-- A product over a `k`-subset is a product over its increasing enumeration. -/
lemma prod_KSub {κ : Type*} [LinearOrder κ] {M : Type*} [CommMonoid M] {k : ℕ} (A : KSub κ k) (f : κ → M) :
    ∏ c ∈ A.1, f c = ∏ i : Fin k, f (A.enum i) := by
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ A.1 A.2]
  rw [Finset.prod_image fun i _ j _ h => (A.1.orderEmbOfFin A.2).injective h]
  rfl

/-- `ε(C) = (-1)^#{(c, d) ∈ C × Cᶜ : d < c}` as a double product over the enumerations. -/
lemma shuffleSign_eq_prod {κ : Type*} [Fintype κ] [LinearOrder κ] {k : ℕ} (C D : KSub κ k) (hD : D.1 = C.1ᶜ) :
    shuffleSign C.1 = ∏ i : Fin k, ∏ j : Fin k, if D.enum j < C.enum i then (-1 : ℤ) else 1 := by
  have : (-1 : ℤ) ^ #{x ∈ C.1 ×ˢ C.1ᶜ | x.2 < x.1} = ∏ x ∈ C.1 ×ˢ C.1ᶜ, if x.2 < x.1 then -1 else 1 := by
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
  rw [shuffleSign, this, Finset.prod_product, prod_KSub C, ← hD]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_KSub D]

/-- The inversions of the concatenation of two increasing words are the pairs with a letter of the second word
below a letter of the first. -/
lemma sortSign_append {α : Type*} [LinearOrder α] {k l : ℕ} (u : Fin k → α) (v : Fin l → α) (hu : StrictMono u)
    (hv : StrictMono v) :
    sortSign (Fin.append u v) = ∏ i : Fin k, ∏ j : Fin l, if v j < u i then (-1 : ℤ) else 1 := by
  rw [sortSign, Fin.prod_univ_add]
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have h1 : ∀ i j : Fin k, (if Fin.castAdd l i < Fin.castAdd l j ∧ u j < u i then (-1 : ℤ) else 1) = 1 :=
    fun i j => ite_eq_right fun h => by
      have h' := h.1
      rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at h'
      exact lt_asymm (hu (Fin.lt_def.2 h')) h.2
  have h2 : ∀ (i : Fin k) (j : Fin l), (Fin.castAdd l i < Fin.natAdd k j) := fun i j => by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h3 : ∀ (i : Fin l) (j : Fin k), (if Fin.natAdd k i < Fin.castAdd l j ∧ u j < v i then (-1 : ℤ) else 1) = 1 :=
    fun i j => ite_eq_right fun h => by
      have := h.1; simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at this; omega
  have h4 : ∀ i j : Fin l, (if Fin.natAdd k i < Fin.natAdd k j ∧ v j < v i then (-1 : ℤ) else 1) = 1 :=
    fun i j => ite_eq_right fun h => by
      have h' := h.1
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at h'
      exact lt_asymm (hv (Fin.lt_def.2 (by omega))) h.2
  simp only [h1, h3, h4, prod_const_one, one_mul, mul_one, h2, true_and]

/-- The sort sign of an increasing enumeration of `C` followed by one of `Cᶜ` is the shuffle sign `ε(C)`. -/
theorem sortSign_append_compl {κ : Type*} [Fintype κ] [LinearOrder κ] {k : ℕ} (C D : KSub κ k) (hD : D.1 = C.1ᶜ) :
    sortSign (Fin.append C.enum D.enum) = shuffleSign C.1 := by
  rw [sortSign_append C.enum D.enum (C.1.orderEmbOfFin C.2).strictMono (D.1.orderEmbOfFin D.2).strictMono,
    shuffleSign_eq_prod C D hD]

/-! ## Sort signs of words -/

/-- The sort sign is invariant under a strictly monotone relabelling of the letters. -/
lemma sortSign_comp_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ} {e : α → β}
    (he : StrictMono e) (w : Fin k → α) : sortSign (fun i => e (w i)) = sortSign w := by
  simp only [sortSign, he.lt_iff_lt]

/-- An injective word is its increasing rearrangement composed with a permutation. -/
lemma exists_perm_of_injective {α : Type*} [LinearOrder α] {k : ℕ} (w : Fin k → α) (hw : Function.Injective w) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i,
      w i = (univ.image w).orderEmbOfFin (by rw [card_image_of_injective _ hw, card_fin]) (σ i) := by
  have hc : (univ.image w).card = k := by rw [card_image_of_injective _ hw, card_fin]
  set e := (univ.image w).orderIsoOfFin hc
  have hmem : ∀ i, w i ∈ univ.image w := fun i => mem_image_of_mem w (mem_univ i)
  let f : Fin k → Fin k := fun i => e.symm ⟨w i, hmem i⟩
  have hf : Function.Injective f := fun i j h => hw (by simpa [f] using congrArg Subtype.val (e.symm.injective h))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, rfl⟩), fun i => ?_⟩
  simp only [Equiv.ofBijective_apply, f]
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- The sort sign of an injective word is the sign of the permutation that sorts it. -/
lemma sortSign_eq_sign {α : Type*} [LinearOrder α] {k : ℕ} (w : Fin k → α)
    (σ : Equiv.Perm (Fin k)) (e : Fin k → α) (he : StrictMono e) (hwe : ∀ i, w i = e (σ i)) :
    sortSign w = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  rw [show w = fun i => e (σ i) from funext hwe, sortSign_comp_strictMono he, sign_eq_sortSign]

/-- `sort(w ∘ σ) = sgn(σ) sort(w)` for injective words. -/
theorem sortSign_comp_perm {α : Type*} [LinearOrder α] {k : ℕ} (w : Fin k → α) (hw : Function.Injective w)
    (σ : Equiv.Perm (Fin k)) : sortSign (fun i => w (σ i)) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * sortSign w := by
  obtain ⟨τ, hτ⟩ := exists_perm_of_injective w hw
  set e := (univ.image w).orderEmbOfFin (by rw [card_image_of_injective _ hw, card_fin])
  rw [sortSign_eq_sign w τ e e.strictMono hτ,
    sortSign_eq_sign (fun i => w (σ i)) (τ * σ) e e.strictMono (fun i => hτ (σ i)),
    Equiv.Perm.sign_mul, Units.val_mul, mul_comm]

/-- A word whose image is a `k`-set of `k` letters is injective. -/
lemma injective_of_image_eq {α : Type*} [DecidableEq α] {k : ℕ} {w : Fin k → α} {S : Finset α}
    (h : univ.image w = S) (hS : S.card = k) : Function.Injective w := by
  have : (univ.image w).card = (univ : Finset (Fin k)).card := by rw [h, hS, card_univ, Fintype.card_fin]
  intro i j hij
  exact (Finset.card_image_iff.1 this) (mem_coe.2 (mem_univ i)) (mem_coe.2 (mem_univ j)) hij

lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {k : ℕ} {s t : Finset α} (h : s = t) (hs : s.card = k)
    (ht : t.card = k) (i : Fin k) : s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  subst h; rfl

lemma swap_comp_eq {α : Type*} {k : ℕ} (I : Fin k → α) {i j : Fin k} (hij : I i = I j) :
    (fun l => I (Equiv.swap i j l)) = I := by
  funext l
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hij]
  · rw [h2, hij]
  · rfl

lemma image_comp_perm {α : Type*} [DecidableEq α] {k : ℕ} (I : Fin k → α) (σ : Equiv.Perm (Fin k)) :
    univ.image (fun i => I (σ i)) = univ.image I := by
  ext x; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

/-! ## The generalized Laplace expansion and the particle-hole identity -/

section Laplace

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {R : Type*} [CommRing R]

/-- The standard basis vectors `e_{c_1}, …, e_{c_k}` of a `k`-subset `C = {c_1 < ⋯ < c_k}`. -/
def wedgeVecs {k : ℕ} (C : KSub κ k) : Fin k → (κ → R) := fun i => Pi.single (C.enum i) 1

/-- An alternating `k`-linear form is determined by its values on the ordered standard wedges:
`f(v) = ∑_C det(v|_C) f(e_C)`. -/
theorem alternating_expand {k : ℕ} (f : (κ → R) [⋀^Fin k]→ₗ[R] R) (v : Fin k → (κ → R)) :
    f v = ∑ C : KSub κ k, (Matrix.of fun i j => v i (C.enum j)).det * f (wedgeVecs C) := by
  set Fφ := exteriorPower.alternatingMapLinearEquiv f
  set B := (Pi.basisFun R κ).exteriorPower k
  have hf : ∀ u, f u = Fφ (exteriorPower.ιMulti R k u) := fun u =>
    (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f u).symm
  rw [hf, ← B.sum_repr (exteriorPower.ιMulti R k v), map_sum]
  rw [← Equiv.sum_comp KSub.toPC]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_smul, smul_eq_mul, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, ← hf]
  simp [KSub.toPC, KSub.enum, Set.powersetCard.ofFinEmbEquiv_symm_apply, Function.comp_def]
  rfl

omit [Fintype κ] [LinearOrder κ] in
lemma append_update_left {α : Type*} {k l : ℕ} [DecidableEq (Fin k)] (v : Fin k → α) (w : Fin l → α) (i : Fin k) (x : α) :
    Fin.append (Function.update v i x) w = Function.update (Fin.append v w) (Fin.castAdd l i) x := by
  funext j
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · simp only [Fin.append_left, Function.update_apply, (Fin.castAdd_injective k l).eq_iff]
  · simp only [Fin.append_right, Function.update_apply]
    rw [ite_eq_right (fun h => ?_)]
    exact absurd (congrArg Fin.val h) (by simp; omega)

omit [Fintype κ] [LinearOrder κ] in
lemma append_update_right {α : Type*} {k l : ℕ} [DecidableEq (Fin l)] (v : Fin k → α) (w : Fin l → α) (i : Fin l) (x : α) :
    Fin.append v (Function.update w i x) = Function.update (Fin.append v w) (Fin.natAdd k i) x := by
  funext j
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · simp only [Fin.append_left, Function.update_apply]
    rw [ite_eq_right (fun h => ?_)]
    exact absurd (congrArg Fin.val h) (by simp; omega)
  · simp only [Fin.append_right, Function.update_apply, (Fin.natAdd_injective l k).eq_iff]

/-- `det(u_1, …, u_n)` for `n = |κ|` vectors in `R^κ`: the determinant of the matrix with rows `u_i`, the columns
ordered increasingly. -/
noncomputable def topDet {n : ℕ} (hn : Fintype.card κ = n) (u : Fin n → (κ → R)) : R :=
  (Matrix.of fun i j => u i (Fintype.orderIsoFinOfCardEq κ hn j)).det

/-- `topDet` as an alternating map. -/
noncomputable def topDetAlt {n : ℕ} (hn : Fintype.card κ = n) : (κ → R) [⋀^Fin n]→ₗ[R] R :=
  (detRowAlternating (n := Fin n) (R := R)).compLinearMap
    (LinearMap.funLeft R R (Fintype.orderIsoFinOfCardEq κ hn))

lemma topDetAlt_apply {n : ℕ} (hn : Fintype.card κ = n) (u : Fin n → (κ → R)) :
    topDetAlt hn u = topDet hn u := rfl

/-- `det(g u_1, …, g u_n) = det(g) det(u_1, …, u_n)`. -/
theorem topDet_mulVec {n : ℕ} (hn : Fintype.card κ = n) (g : Matrix κ κ R) (u : Fin n → (κ → R)) :
    topDet hn (fun i => g *ᵥ u i) = g.det * topDet hn u := by
  set e := (Fintype.orderIsoFinOfCardEq κ hn).toEquiv
  have h : (Matrix.of fun i j => (g *ᵥ u i) (Fintype.orderIsoFinOfCardEq κ hn j)) =
      (Matrix.of fun i j => u i (Fintype.orderIsoFinOfCardEq κ hn j)) * (g.submatrix e e)ᵀ := by
    ext i j
    simp only [of_apply, mulVec, dotProduct, mul_apply, transpose_apply, submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [e, mul_comm]
  rw [topDet, h, det_mul, det_transpose, det_submatrix_equiv_self, mul_comm]
  rfl

/-- For fixed `w`, `v ↦ det(v_1, …, v_k, w_1, …, w_l)` is alternating. -/
noncomputable def appendLeftAlt {k l : ℕ} (hn : Fintype.card κ = k + l) (w : Fin l → (κ → R)) :
    (κ → R) [⋀^Fin k]→ₗ[R] R where
  toFun v := topDet hn (Fin.append v w)
  map_update_add' v i x y := by
    show topDetAlt (R := R) hn (Fin.append (Function.update v i (x + y)) w) =
      topDetAlt hn (Fin.append (Function.update v i x) w) + topDetAlt hn (Fin.append (Function.update v i y) w)
    rw [append_update_left, append_update_left, append_update_left]
    exact (topDetAlt hn).map_update_add _ _ _ _
  map_update_smul' v i c x := by
    show topDetAlt (R := R) hn (Fin.append (Function.update v i (c • x)) w) =
      c • topDetAlt hn (Fin.append (Function.update v i x) w)
    rw [append_update_left, append_update_left]
    exact (topDetAlt hn).map_update_smul _ _ _ _
  map_eq_zero_of_eq' v i j hij hne := by
    show topDetAlt (R := R) hn (Fin.append v w) = 0
    refine (topDetAlt hn).map_eq_zero_of_eq _ (i := Fin.castAdd l i) (j := Fin.castAdd l j) ?_ ?_
    · simp [hij]
    · exact fun h => hne (Fin.castAdd_injective k l h)

/-- For fixed `v`, `w ↦ det(v_1, …, v_k, w_1, …, w_l)` is alternating. -/
noncomputable def appendRightAlt {k l : ℕ} (hn : Fintype.card κ = k + l) (v : Fin k → (κ → R)) :
    (κ → R) [⋀^Fin l]→ₗ[R] R where
  toFun w := topDet hn (Fin.append v w)
  map_update_add' w i x y := by
    show topDetAlt (R := R) hn (Fin.append v (Function.update w i (x + y))) =
      topDetAlt hn (Fin.append v (Function.update w i x)) + topDetAlt hn (Fin.append v (Function.update w i y))
    rw [append_update_right, append_update_right, append_update_right]
    exact (topDetAlt hn).map_update_add _ _ _ _
  map_update_smul' w i c x := by
    show topDetAlt (R := R) hn (Fin.append v (Function.update w i (c • x))) =
      c • topDetAlt hn (Fin.append v (Function.update w i x))
    rw [append_update_right, append_update_right]
    exact (topDetAlt hn).map_update_smul _ _ _ _
  map_eq_zero_of_eq' w i j hij hne := by
    show topDetAlt (R := R) hn (Fin.append v w) = 0
    refine (topDetAlt hn).map_eq_zero_of_eq _ (i := Fin.natAdd k i) (j := Fin.natAdd k j) ?_ ?_
    · simp [hij]
    · exact fun h => hne (Fin.natAdd_injective l k h)

/-- The wedge pairing `Λ^k × Λ^k → Λ^{2k} ≅ R` in the basis of ordered wedges: `e_C ∧ e_D = P_{C,D} e_κ`. -/
noncomputable def pairMat {k : ℕ} (hn : Fintype.card κ = k + k) : Matrix (KSub κ k) (KSub κ k) R :=
  fun C D => topDet hn (Fin.append (wedgeVecs C) (wedgeVecs D))

omit [Fintype κ] in
lemma mulVec_wedgeVecs [Fintype κ] {k : ℕ} (g : Matrix κ κ R) (B : KSub κ k) (i : Fin k) (d : κ) :
    (g *ᵥ wedgeVecs B i) d = g d (B.enum i) := by
  simp [wedgeVecs, mulVec_single]

/-- The minors of `g e_B` are the entries of the compound matrix. -/
lemma det_minor_mulVec_wedgeVecs {k : ℕ} (g : Matrix κ κ R) (B D : KSub κ k) :
    (Matrix.of fun i j => (g *ᵥ wedgeVecs B i) (D.enum j)).det = compound k g D B := by
  rw [compound, ← det_transpose]
  congr 1
  ext i j
  simp [mulVec_wedgeVecs]

/-- The wedge pairing is `GL`-invariant up to the determinant: `Λ^k(g)^T P Λ^k(g) = det(g) P`. This is the
generalized Laplace expansion of `det(g e_A, g e_B)`. -/
theorem compound_transpose_mul_pairMat_mul {k : ℕ} (hn : Fintype.card κ = k + k) (g : Matrix κ κ R) :
    (compound k g)ᵀ * pairMat hn * compound k g = g.det • pairMat hn := by
  ext A B
  have h1 : ∀ C : KSub κ k, ∑ D, pairMat hn C D * compound k g D B =
      topDet hn (Fin.append (wedgeVecs C) (fun i => g *ᵥ wedgeVecs B i)) := by
    intro C
    have := alternating_expand (appendRightAlt hn (wedgeVecs C)) (fun i => g *ᵥ wedgeVecs B i)
    rw [show appendRightAlt hn (wedgeVecs C) (fun i => g *ᵥ wedgeVecs B i) =
      topDet hn (Fin.append (wedgeVecs C) (fun i => g *ᵥ wedgeVecs B i)) from rfl] at this
    rw [this]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [det_minor_mulVec_wedgeVecs, mul_comm]
    rfl
  have h2 : ∀ W : Fin k → (κ → R), ∑ C : KSub κ k, compound k g C A * topDet hn (Fin.append (wedgeVecs C) W) =
      topDet hn (Fin.append (fun i => g *ᵥ wedgeVecs A i) W) := by
    intro W
    have := alternating_expand (appendLeftAlt hn W) (fun i => g *ᵥ wedgeVecs A i)
    rw [show appendLeftAlt hn W (fun i => g *ᵥ wedgeVecs A i) =
      topDet hn (Fin.append (fun i => g *ᵥ wedgeVecs A i) W) from rfl] at this
    rw [this]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [det_minor_mulVec_wedgeVecs]
    rfl
  have happ : Fin.append (fun i => g *ᵥ wedgeVecs A i) (fun i => g *ᵥ wedgeVecs B i) =
      fun i => g *ᵥ Fin.append (wedgeVecs A) (wedgeVecs B) i := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
  calc ((compound k g)ᵀ * pairMat hn * compound k g : Matrix (KSub κ k) (KSub κ k) R) A B
      = ∑ C, compound k g C A * ∑ D, pairMat hn C D * compound k g D B := by
        simp only [mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = topDet hn (Fin.append (fun i => g *ᵥ wedgeVecs A i) (fun i => g *ᵥ wedgeVecs B i)) := by
        simp only [h1]; exact h2 _
    _ = (g.det • pairMat hn) A B := by
        rw [happ, topDet_mulVec, Matrix.smul_apply, smul_eq_mul]
        rfl

omit [Fintype κ] in
lemma KSub.enum_mem {k : ℕ} (A : KSub κ k) (i : Fin k) : A.enum i ∈ A.1 :=
  Finset.orderEmbOfFin_mem A.1 A.2 i

omit [Fintype κ] in
lemma KSub.exists_enum_eq {k : ℕ} (A : KSub κ k) {x : κ} (hx : x ∈ A.1) : ∃ i, A.enum i = x := by
  rw [← Finset.image_orderEmbOfFin_univ A.1 A.2] at hx
  obtain ⟨i, -, hi⟩ := mem_image.1 hx
  exact ⟨i, hi⟩

omit [Fintype κ] in
lemma append_wedgeVecs {k l : ℕ} (C : KSub κ k) (D : KSub κ l) :
    Fin.append (wedgeVecs (R := R) C) (wedgeVecs D) = fun i => Pi.single (Fin.append C.enum D.enum i) 1 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [wedgeVecs]

/-- The wedge pairing in the basis of ordered wedges: `e_C ∧ e_D = ε(C) e_κ` if `D = Cᶜ`, and `0` otherwise. -/
theorem pairMat_apply {k : ℕ} (hn : Fintype.card κ = k + k) (C D : KSub κ k) :
    pairMat (R := R) hn C D = if D.1 = C.1ᶜ then (shuffleSign C.1 : R) else 0 := by
  rw [pairMat, topDet, append_wedgeVecs]
  set E := Fintype.orderIsoFinOfCardEq κ hn
  set w := Fin.append C.enum D.enum with hw
  by_cases hD : D.1 = C.1ᶜ
  · rw [ite_eq_left hD]
    have hinj : Function.Injective w := by
      intro a b hab
      induction a using Fin.addCases with
      | left i =>
        induction b using Fin.addCases with
        | left j =>
          simp only [hw, Fin.append_left] at hab
          rw [(C.1.orderEmbOfFin C.2).injective hab]
        | right j =>
          simp only [hw, Fin.append_left, Fin.append_right] at hab
          have h1 := KSub.enum_mem C i
          have h2 := KSub.enum_mem D j
          rw [hD, ← hab] at h2
          exact absurd h1 (Finset.mem_compl.1 h2)
      | right i =>
        induction b using Fin.addCases with
        | left j =>
          simp only [hw, Fin.append_left, Fin.append_right] at hab
          have h1 := KSub.enum_mem C j
          have h2 := KSub.enum_mem D i
          rw [hD, hab] at h2
          exact absurd h1 (Finset.mem_compl.1 h2)
        | right j =>
          simp only [hw, Fin.append_right] at hab
          rw [(D.1.orderEmbOfFin D.2).injective hab]
    have hbij : Function.Bijective (fun i => E.symm (w i)) :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => hinj (E.symm.injective h), by simp⟩
    set σ : Equiv.Perm (Fin (k + k)) := Equiv.ofBijective _ hbij with hσ
    have hmat : (of fun i j => (Pi.single (w i) (1 : R) : κ → R) (E j)) = σ.permMatrix R := by
      ext i j
      simp only [of_apply, Pi.single_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
        Option.some.injEq, hσ, Equiv.ofBijective_apply]
      by_cases h : E j = w i
      · rw [ite_eq_left h, ite_eq_left (by rw [← h]; simp)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← h']; simp))]
    have hsign : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = shuffleSign C.1 := by
      rw [sign_eq_sortSign]
      exact (sortSign_comp_orderIso E.symm w).trans (sortSign_append_compl C D hD)
    rw [hmat, det_permutation, ← hsign]
  · rw [ite_eq_right hD]
    have hnd : ¬ Disjoint C.1 D.1 := by
      intro hdisj
      apply hD
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · exact Finset.mem_compl.2 fun hxC => Finset.disjoint_left.1 hdisj hxC hx
      · rw [Finset.card_compl, hn, C.2, D.2]; omega
    obtain ⟨x, hxC, hxD⟩ := Finset.not_disjoint_iff.1 hnd
    obtain ⟨i, hi⟩ := KSub.exists_enum_eq C hxC
    obtain ⟨j, hj⟩ := KSub.exists_enum_eq D hxD
    refine det_zero_of_row_eq (i := Fin.castAdd k i) (j := Fin.natAdd k j) ?_ ?_
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · funext m
      simp only [of_apply, hw, Fin.append_left, Fin.append_right, hi, hj]

/-- The wedge pairing is the transposed Hodge star. -/
lemma pairMat_eq_transpose_hodgeMat {k : ℕ} (hn : Fintype.card κ = k + k) :
    pairMat (R := R) hn = ((hodgeMat k).map (Int.castRingHom R))ᵀ := by
  ext C D
  rw [pairMat_apply, transpose_apply, map_apply, hodgeMat]
  split_ifs <;> simp

/-- `⋆^T = (-1)^(k^2) ⋆`. -/
lemma hodgeMat_transpose {k : ℕ} :
    (hodgeMat (κ := κ) k)ᵀ = (-1 : ℤ) ^ (k * k) • hodgeMat k := by
  ext C D
  rw [transpose_apply, Matrix.smul_apply, hodgeMat, hodgeMat, smul_eq_mul]
  by_cases h : D.1 = C.1ᶜ
  · have h' : C.1 = D.1ᶜ := by rw [h, compl_compl]
    rw [ite_eq_left h, ite_eq_left h']
    have hm := shuffleSign_mul_compl C.1
    rw [← h, C.2, D.2] at hm
    have hsqD : shuffleSign D.1 * shuffleSign D.1 = 1 := by
      rw [shuffleSign, ← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-(shuffleSign C.1)) * hsqD + shuffleSign D.1 * hm
  · have h' : C.1 ≠ D.1ᶜ := fun h' => h (by rw [h', compl_compl])
    rw [ite_eq_right h, ite_eq_right h', mul_zero]

/-- **The particle-hole identity** for compound matrices: for `|κ| = 2k` and invertible `g`,
`⋆ Λ^k(g) ⋆⁻¹ = det(g) Λ^k(g^{-T})`. -/
theorem hodgeConj_compound {k : ℕ} (hn : Fintype.card κ = k + k) (g : Matrix κ κ R) (hg : IsUnit g.det) :
    hodgeConj k (compound k g) = g.det • compound k (g⁻¹)ᵀ := by
  have hn2 : Fintype.card κ = 2 * k := by omega
  set H := (hodgeMat (κ := κ) k).map (Int.castRingHom R) with hH
  set s : R := (-1) ^ (k * k) with hs
  have hss : s * s = 1 := by rw [hs, ← pow_add, ← two_mul, pow_mul]; simp
  have hHT : Hᵀ = s • H := by
    rw [hH, ← transpose_map, hodgeMat_transpose]
    ext C D
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, hs]
  have hkey := compound_transpose_mul_pairMat_mul (R := R) hn g
  rw [pairMat_eq_transpose_hodgeMat hn, ← hH] at hkey
  have hinvT : compound k (g⁻¹)ᵀ * (compound k g)ᵀ = 1 := by
    rw [← compound_transpose, ← compound_mul, ← transpose_mul, mul_nonsing_inv _ hg, transpose_one, compound_one]
  have h1 : Hᵀ * compound k g = g.det • (compound k (g⁻¹)ᵀ * Hᵀ) := by
    calc Hᵀ * compound k g = compound k (g⁻¹)ᵀ * ((compound k g)ᵀ * Hᵀ * compound k g) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinvT, Matrix.one_mul]
      _ = g.det • (compound k (g⁻¹)ᵀ * Hᵀ) := by rw [hkey, Matrix.mul_smul]
  rw [hHT, Matrix.smul_mul, Matrix.mul_smul, smul_comm] at h1
  have h2 : H * compound k g = g.det • (compound k (g⁻¹)ᵀ * H) := by
    have := congrArg (fun M => s • M) h1
    simp only [smul_smul, ← mul_assoc, hss, one_mul, one_smul] at this
    exact this
  rw [hodgeConj, ← hH, h2, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_det_hodgeMat hn2),
    Matrix.mul_one]

end Laplace

end AlonTarsiTwoP
