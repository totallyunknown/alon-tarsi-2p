/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Compound

/-!
# The four-quadrant formula (Proposition 2.1)

* `four_quadrant` (**Proposition 2.1**): `(-1)^r D_n = Tr_W((HQ)^4) = Tr_W((Q^H Q)^2)` for `n = 2r`.

The proof follows the paper. A Latin square of order `2r` is split into four `r × r` quadrants (`topIdx`, `botIdx`,
`quads`). The sort sign of a row or column of the square is the product of the sort signs of its two halves and the
shuffle sign of the set of the first half (`sortSign_of_halves`, from `sortSign_append_gen` and
`cross_prod_eq_shuffleSign`). Expanding `Tr((HQ)^4)` over closed walks `I_1 → I_2 → I_3 → I_4 → I_1` and over the
arrays of the four `Q`-entries (`trace_pow_four`, `HQ_apply`, `qprod`), the conditions on the walk (`QCond`) say that
the arrays are the quadrants `UL`, `URᵀ`, `LR`, `LLᵀ` of a Latin square with row sets `I_2`, `I_4ᶜ` and column sets
`I_1ᶜ`, `I_3` (`qcond_latin`, `latin_qcond`, `qcond_unique`), and the weight is its row-column sign. Janssen's
identity (`alonTarsiEvenOdd_eq_D`) turns the sum of the row-column signs into `(-1)^r D_{2r}`.
-/

namespace AlonTarsiTwoP

open Finset Matrix LatinSquare AlonTarsiOrders
open scoped Nat

/-! ## Sort signs of concatenated words -/

/-- The sort sign of a concatenation: the inversions inside the two words and the pairs with a letter of the second
word below a letter of the first. -/
lemma sortSign_append_gen {α : Type*} [LinearOrder α] {k l : ℕ} (u : Fin k → α) (v : Fin l → α) :
    sortSign (Fin.append u v) = sortSign u * sortSign v * ∏ i : Fin k, ∏ j : Fin l, if v j < u i then (-1 : ℤ) else 1 := by
  rw [sortSign, Fin.prod_univ_add]
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have h2 : ∀ (i : Fin k) (j : Fin l), (Fin.castAdd l i < Fin.natAdd k j) := fun i j => by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h3 : ∀ (i : Fin l) (j : Fin k), (if Fin.natAdd k i < Fin.castAdd l j ∧ u j < v i then (-1 : ℤ) else 1) = 1 :=
    fun i j => ite_eq_right fun h => by
      have := h.1; simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at this; omega
  have h1 : ∀ i j : Fin k, (Fin.castAdd l i < Fin.castAdd l j ↔ i < j) := fun i j => by
    simp only [Fin.lt_def, Fin.val_castAdd]
  have h4 : ∀ i j : Fin l, (Fin.natAdd k i < Fin.natAdd k j ↔ i < j) := fun i j => by
    simp only [Fin.lt_def, Fin.val_natAdd]; omega
  simp only [h1, h4, h3, h2, true_and, prod_const_one, one_mul, sortSign, prod_mul_distrib]
  ring

/-- For injective words with complementary images `C` and `Cᶜ`, the cross inversions give the shuffle sign `ε(C)`. -/
lemma cross_prod_eq_shuffleSign {κ : Type*} [Fintype κ] [LinearOrder κ] {k : ℕ} (u v : Fin k → κ)
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : univ.image v = (univ.image u)ᶜ) :
    (∏ i : Fin k, ∏ j : Fin k, if v j < u i then (-1 : ℤ) else 1) = shuffleSign (univ.image u) := by
  have : (-1 : ℤ) ^ #{x ∈ univ.image u ×ˢ (univ.image u)ᶜ | x.2 < x.1} =
      ∏ x ∈ univ.image u ×ˢ (univ.image u)ᶜ, if x.2 < x.1 then -1 else 1 := by
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
  rw [shuffleSign, this, Finset.prod_product, ← huv, prod_image fun i _ j _ h => hu h]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_image fun i _ j _ h => hv h]

/-- The sort sign is invariant under `Fin.cast` of the positions. -/
lemma sortSign_cast {α : Type*} [LinearOrder α] {m n : ℕ} (h : m = n) (w : Fin n → α) :
    sortSign (fun i : Fin m => w (Fin.cast h i)) = sortSign w := by
  subst h; simp


/-! ## Halves of `[2r]` -/

section Halves

variable {r : ℕ}

/-- The `i`-th element of the first half of `[2r]`. -/
def topIdx (r : ℕ) (i : Fin r) : Fin (2 * r) := Fin.cast (two_mul r).symm (Fin.castAdd r i)

/-- The `i`-th element of the second half of `[2r]`. -/
def botIdx (r : ℕ) (i : Fin r) : Fin (2 * r) := Fin.cast (two_mul r).symm (Fin.natAdd r i)

lemma topIdx_injective : Function.Injective (topIdx r) := fun i j h => by
  simpa [topIdx, Fin.ext_iff] using h

lemma botIdx_injective : Function.Injective (botIdx r) := fun i j h => by
  simpa [botIdx, Fin.ext_iff] using h

lemma idx_cases (x : Fin (2 * r)) : (∃ i, x = topIdx r i) ∨ ∃ i, x = botIdx r i := by
  obtain ⟨z, rfl⟩ : ∃ z : Fin (r + r), x = Fin.cast (two_mul r).symm z := ⟨Fin.cast (two_mul r) x, by simp⟩
  induction z using Fin.addCases with
  | left i => exact Or.inl ⟨i, rfl⟩
  | right i => exact Or.inr ⟨i, rfl⟩

lemma prod_split {M : Type*} [CommMonoid M] (f : Fin (2 * r) → M) :
    ∏ x, f x = (∏ i, f (topIdx r i)) * ∏ i, f (botIdx r i) := by
  have h := Fin.prod_univ_add (f := fun z : Fin (r + r) => f (Fin.cast (two_mul r).symm z))
  rw [show (∏ i, f (topIdx r i)) * ∏ i, f (botIdx r i) = _ from h.symm]
  exact Fintype.prod_equiv (finCongr (two_mul r)) _ _ (fun x => by simp)

/-- A word of length `2r` is the concatenation of its two halves. -/
lemma sortSign_split {α : Type*} [LinearOrder α] (w : Fin (2 * r) → α) :
    sortSign w = sortSign (Fin.append (fun j => w (topIdx r j)) (fun j => w (botIdx r j))) := by
  rw [← sortSign_cast (two_mul r)]
  congr 1
  funext y
  obtain ⟨z, rfl⟩ : ∃ z : Fin (r + r), y = Fin.cast (two_mul r).symm z := ⟨Fin.cast (two_mul r) y, by simp⟩
  rw [Fin.cast_cast, Fin.cast_eq_self]
  induction z using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right i => rw [Fin.append_right]; rfl

/-- A word of length `2r` in `[2r]` whose halves have complementary images is injective. -/
lemma injective_of_halves (w : Fin (2 * r) → Fin (2 * r)) (S : Finset (Fin (2 * r)))
    (h1 : univ.image (fun i => w (topIdx r i)) = S) (h2 : univ.image (fun i => w (botIdx r i)) = Sᶜ) :
    Function.Injective w := by
  apply Finite.injective_iff_surjective.2
  intro y
  by_cases hy : y ∈ S
  · rw [← h1] at hy
    obtain ⟨i, -, hi⟩ := mem_image.1 hy
    exact ⟨_, hi⟩
  · rw [← mem_compl, ← h2] at hy
    obtain ⟨i, -, hi⟩ := mem_image.1 hy
    exact ⟨_, hi⟩

lemma injective_of_image_card {α : Type*} [DecidableEq α] {k : ℕ} (u : Fin k → α) (h : (univ.image u).card = k) :
    Function.Injective u := by
  have := (Finset.card_image_iff (s := (univ : Finset (Fin k))) (f := u)).1 (by rw [h, card_univ, Fintype.card_fin])
  exact fun i j hij => this (mem_coe.2 (mem_univ i)) (mem_coe.2 (mem_univ j)) hij

/-- The sort sign of a word of length `2r` whose halves have complementary images `S` and `Sᶜ`. -/
lemma sortSign_of_halves (w : Fin (2 * r) → Fin (2 * r)) (S : Sub r)
    (h1 : univ.image (fun i => w (topIdx r i)) = S.1) (h2 : univ.image (fun i => w (botIdx r i)) = S.1ᶜ) :
    sortSign w = sortSign (fun i => w (topIdx r i)) * sortSign (fun i => w (botIdx r i)) * eps S := by
  have hu := injective_of_image_card (fun i => w (topIdx r i)) (by rw [h1, S.2])
  have hv := injective_of_image_card (fun i => w (botIdx r i))
    (by rw [h2, card_compl, Fintype.card_fin, S.2]; omega)
  rw [sortSign_split, sortSign_append_gen, cross_prod_eq_shuffleSign _ _ hu hv (by rw [h1, h2]), h1, eps]

end Halves

/-! ## Proposition 2.1 -/

section FourQuadrant

variable {r : ℕ}

/-- The row-column sign `∏ rows sort · ∏ columns sort` of a square array. -/
def rcSign {n : ℕ} (L : Fin n → Fin n → Fin n) : ℤ := (∏ i, sortSign (L i)) * ∏ j, sortSign (fun i => L i j)

/-- The summand `∏_i sort(a_{i1}, …, a_{ir}) ∏_j sort(a_{1j}, …, a_{rj})` of `Q`. -/
def quadSign (a : Fin r → Fin r → Fin (2 * r)) : ℤ := (∏ i, sortSign (a i)) * ∏ j, sortSign (fun i => a i j)

open Classical in
lemma alonTarsiEvenOdd_eq_sum (n : ℕ) :
    alonTarsiEvenOdd n = ∑ L : Fin n → Fin n → Fin n, if IsLatin L then rcSign L else 0 := by
  classical
  rw [alonTarsiEvenOdd, ← sum_filter]
  rw [sum_subtype (univ.filter IsLatin) (p := IsLatin) (by simp)]
  refine Fintype.sum_congr _ _ fun L => ?_
  rw [rcSign]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;> rw [sign_eq_sortSign] <;> rfl

/-- The four quadrant arrays of the trace expansion: `a_1 = UL`, `a_2 = URᵀ`, `a_3 = LR`, `a_4 = LLᵀ`. -/
def quads (L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r)) :
    (Fin r → Fin r → Fin (2 * r)) × (Fin r → Fin r → Fin (2 * r)) × (Fin r → Fin r → Fin (2 * r)) ×
      (Fin r → Fin r → Fin (2 * r)) :=
  (fun i j => L (topIdx r i) (topIdx r j), fun i j => L (topIdx r j) (botIdx r i),
    fun i j => L (botIdx r i) (botIdx r j), fun i j => L (botIdx r j) (topIdx r i))

lemma cast_topIdx (i : Fin r) : Fin.cast (two_mul r) (topIdx r i) = Fin.castAdd r i := by simp [topIdx]

lemma cast_botIdx (i : Fin r) : Fin.cast (two_mul r) (botIdx r i) = Fin.natAdd r i := by simp [botIdx]

lemma quads_bijective : Function.Bijective (quads (r := r)) := by
  constructor
  · intro L L' h
    simp only [quads, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    funext x y
    rcases idx_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases idx_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact congrFun (congrFun h1 i) j
    · exact congrFun (congrFun h2 j) i
    · exact congrFun (congrFun h4 j) i
    · exact congrFun (congrFun h3 i) j
  · rintro ⟨a1, a2, a3, a4⟩
    refine ⟨fun x y => Fin.append (fun i => Fin.append (a1 i) (fun j => a2 j i))
      (fun i => Fin.append (fun j => a4 j i) (a3 i)) (Fin.cast (two_mul r) x) (Fin.cast (two_mul r) y), ?_⟩
    simp only [quads, cast_topIdx, cast_botIdx, Fin.append_left, Fin.append_right]

/-- The conditions of the trace expansion on the quadrants of `L`. -/
def QCond (L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r)) (I : Tup r × Tup r × Tup r × Tup r) : Prop :=
  IsArray I.2.1 I.1.compl (quads L).1 ∧ IsArray I.2.2.1 I.2.1.compl (quads L).2.1 ∧
    IsArray I.2.2.2 I.2.2.1.compl (quads L).2.2.1 ∧ IsArray I.1 I.2.2.2.compl (quads L).2.2.2

instance (L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r)) (I : Tup r × Tup r × Tup r × Tup r) :
    Decidable (QCond L I) := by unfold QCond; infer_instance

/-- The weight of the trace expansion. -/
def qWeight (L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r)) (I : Tup r × Tup r × Tup r × Tup r) : ℤ :=
  epsTup I.1.compl * epsTup I.2.1.compl * epsTup I.2.2.1.compl * epsTup I.2.2.2.compl *
    (quadSign (quads L).1 * quadSign (quads L).2.1 * quadSign (quads L).2.2.1 * quadSign (quads L).2.2.2)

lemma Sub.compl_val (S : Sub r) : S.compl.1 = S.1ᶜ := rfl

/-- The quadrant conditions make `L` a Latin square, with row-column sign the weight. -/
lemma qcond_latin (L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r)) (I : Tup r × Tup r × Tup r × Tup r)
    (h : QCond L I) : IsLatin L ∧ rcSign L = qWeight L I := by
  obtain ⟨I1, I2, I3, I4⟩ := I
  obtain ⟨⟨c1r, c1c⟩, ⟨c2r, c2c⟩, ⟨c3r, c3c⟩, ⟨c4r, c4c⟩⟩ := h
  simp only [quads, Tup.compl, Sub.compl_val] at c1r c1c c2r c2c c3r c3c c4r c4c
  have rowT : ∀ i, univ.image (fun j => L (topIdx r i) (topIdx r j)) = (I2 i).1 ∧
      univ.image (fun j => L (topIdx r i) (botIdx r j)) = (I2 i).1ᶜ := fun i => ⟨c1r i, c2c i⟩
  have rowB : ∀ i, univ.image (fun j => L (botIdx r i) (topIdx r j)) = ((I4 i).compl).1 ∧
      univ.image (fun j => L (botIdx r i) (botIdx r j)) = ((I4 i).compl).1ᶜ := fun i =>
    ⟨c4c i, by rw [Sub.compl_val, compl_compl]; exact c3r i⟩
  have colT : ∀ j, univ.image (fun i => L (topIdx r i) (topIdx r j)) = ((I1 j).compl).1 ∧
      univ.image (fun i => L (botIdx r i) (topIdx r j)) = ((I1 j).compl).1ᶜ := fun j =>
    ⟨c1c j, by rw [Sub.compl_val, compl_compl]; exact c4r j⟩
  have colB : ∀ j, univ.image (fun i => L (topIdx r i) (botIdx r j)) = (I3 j).1 ∧
      univ.image (fun i => L (botIdx r i) (botIdx r j)) = (I3 j).1ᶜ := fun j => ⟨c2r j, c3c j⟩
  refine ⟨⟨fun x => ?_, fun y => ?_⟩, ?_⟩
  · rcases idx_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact injective_of_halves _ _ (rowT i).1 (rowT i).2
    · exact injective_of_halves _ _ (rowB i).1 (rowB i).2
  · rcases idx_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact injective_of_halves _ _ (colT j).1 (colT j).2
    · exact injective_of_halves _ _ (colB j).1 (colB j).2
  · rw [rcSign, prod_split, prod_split (fun j => sortSign fun i => L i j)]
    simp only [fun i => sortSign_of_halves (L (topIdx r i)) (I2 i) (rowT i).1 (rowT i).2,
      fun i => sortSign_of_halves (L (botIdx r i)) (I4 i).compl (rowB i).1 (rowB i).2,
      fun j => sortSign_of_halves (fun x => L x (topIdx r j)) (I1 j).compl (colT j).1 (colT j).2,
      fun j => sortSign_of_halves (fun x => L x (botIdx r j)) (I3 j) (colB j).1 (colB j).2,
      prod_mul_distrib]
    rw [qWeight, epsTup_compl I2, epsTup_compl I3]
    simp only [quads, quadSign, epsTup, Tup.compl]
    have hs : ((-1 : ℤ) ^ r) * (-1) ^ r = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-(∏ i, eps (I1 i).compl) * (∏ i, eps (I2 i)) * (∏ i, eps (I3 i)) *
      (∏ i, eps (I4 i).compl) *
      ((∏ i, sortSign fun j => L (topIdx r i) (topIdx r j)) * ∏ j, sortSign fun i => L (topIdx r i) (topIdx r j)) *
      ((∏ i, sortSign fun j => L (topIdx r j) (botIdx r i)) * ∏ j, sortSign fun i => L (topIdx r j) (botIdx r i)) *
      ((∏ i, sortSign fun j => L (botIdx r i) (botIdx r j)) * ∏ j, sortSign fun i => L (botIdx r i) (botIdx r j)) *
      ((∏ i, sortSign fun j => L (botIdx r j) (topIdx r i)) * ∏ j, sortSign fun i => L (botIdx r j) (topIdx r i))) * hs


/-- The quadrant conditions determine the tuples. -/
lemma qcond_unique (L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r)) (I J : Tup r × Tup r × Tup r × Tup r)
    (hI : QCond L I) (hJ : QCond L J) : I = J := by
  obtain ⟨I1, I2, I3, I4⟩ := I
  obtain ⟨J1, J2, J3, J4⟩ := J
  obtain ⟨⟨a1, -⟩, ⟨a2, -⟩, ⟨a3, -⟩, ⟨a4, -⟩⟩ := hI
  obtain ⟨⟨b1, -⟩, ⟨b2, -⟩, ⟨b3, -⟩, ⟨b4, -⟩⟩ := hJ
  have e : ∀ (K K' : Tup r), (∀ i, (K i).1 = (K' i).1) → K = K' := fun K K' h =>
    funext fun i => Subtype.ext (h i)
  simp only [Prod.mk.injEq]
  exact ⟨e _ _ fun i => (a4 i).symm.trans (b4 i), e _ _ fun i => (a1 i).symm.trans (b1 i),
    e _ _ fun i => (a2 i).symm.trans (b2 i), e _ _ fun i => (a3 i).symm.trans (b3 i)⟩

/-- For an injective word of length `2r` in `[2r]` the images of the two halves are complementary. -/
lemma halves_compl (w : Fin (2 * r) → Fin (2 * r)) (hw : Function.Injective w) :
    univ.image (fun i => w (topIdx r i)) = (univ.image (fun i => w (botIdx r i)))ᶜ := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_compl, not_exists]
  constructor
  · rintro ⟨i, rfl⟩ j h
    have := hw h
    have h2 := congrArg (fun x : Fin (2 * r) => (x : ℕ)) this
    simp [topIdx, botIdx] at h2
    omega
  · intro h
    obtain ⟨x, rfl⟩ := (Finite.injective_iff_surjective.1 hw) y
    rcases idx_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, rfl⟩
    · exact absurd rfl (h i)

/-- The `r`-subset of the values of an injective word of length `r`. -/
def imgSub (u : Fin r → Fin (2 * r)) (hu : Function.Injective u) : Sub r :=
  ⟨univ.image u, by rw [card_image_of_injective _ hu, card_univ, Fintype.card_fin]⟩

/-- A Latin square satisfies the quadrant conditions for the row and column sets of its quadrants. -/
lemma latin_qcond (L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r)) (hL : IsLatin L) :
    ∃ I, QCond L I := by
  have hrow : ∀ x, Function.Injective (L x) := hL.row_inj
  have hcol : ∀ y, Function.Injective (fun x => L x y) := hL.col_inj
  have hinj : ∀ (w : Fin (2 * r) → Fin (2 * r)) (e : Fin r → Fin (2 * r)), Function.Injective w →
      Function.Injective e → Function.Injective (fun i => w (e i)) := fun w e hw he i j h => he (hw h)
  set I1 : Tup r := fun j => imgSub (fun i => L (botIdx r i) (topIdx r j)) (hinj _ _ (hcol _) botIdx_injective)
  set I2 : Tup r := fun i => imgSub (fun j => L (topIdx r i) (topIdx r j)) (hinj _ _ (hrow _) topIdx_injective)
  set I3 : Tup r := fun j => imgSub (fun i => L (topIdx r i) (botIdx r j)) (hinj _ _ (hcol _) topIdx_injective)
  set I4 : Tup r := fun i => imgSub (fun j => L (botIdx r i) (botIdx r j)) (hinj _ _ (hrow _) botIdx_injective)
  refine ⟨(I1, I2, I3, I4), ⟨fun i => rfl, fun j => ?_⟩, ⟨fun i => rfl, fun j => ?_⟩, ⟨fun i => rfl, fun j => ?_⟩,
    ⟨fun i => rfl, fun j => ?_⟩⟩
  · exact halves_compl (fun x => L x (topIdx r j)) (hcol _)
  · show univ.image (fun i => L (topIdx r j) (botIdx r i)) = (univ.image fun k => L (topIdx r j) (topIdx r k))ᶜ
    rw [halves_compl (L (topIdx r j)) (hrow _), compl_compl]
  · show univ.image (fun i => L (botIdx r i) (botIdx r j)) = (univ.image fun i => L (topIdx r i) (botIdx r j))ᶜ
    rw [halves_compl (fun x => L x (botIdx r j)) (hcol _), compl_compl]
  · exact halves_compl (L (botIdx r j)) (hrow _)


open Classical in
/-- For each array `L`, the sum over the tuples satisfying the quadrant conditions is the Latin row-column sign. -/
lemma sum_qcond (L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r)) :
    ∑ I : Tup r × Tup r × Tup r × Tup r, (if QCond L I then qWeight L I else 0) =
      if IsLatin L then rcSign L else 0 := by
  by_cases hL : IsLatin L
  · obtain ⟨I, hI⟩ := latin_qcond L hL
    rw [ite_eq_left hL, Fintype.sum_eq_single I (fun J hJ => ite_eq_right fun hJ' => hJ (qcond_unique L J I hJ' hI)),
      ite_eq_left hI, (qcond_latin L I hI).2]
  · rw [ite_eq_right hL]
    exact sum_eq_zero fun I _ => ite_eq_right fun h => hL (qcond_latin L I h).1

lemma Q_apply_eq_sum (I J : Tup r) : Q r J I = ∑ a, if IsArray I J a then quadSign a else 0 := by
  rw [Q, sum_filter]; rfl

lemma HQ_apply (J I : Tup r) : (H r * Q r) J I = epsTup J.compl * Q r J.compl I := by
  rw [mul_apply, sum_eq_single J.compl]
  · rw [H, ite_eq_left (Tup.compl_compl J).symm]
  · intro K _ hK
    rw [H, ite_eq_right (fun h => hK (by rw [h, Tup.compl_compl])), zero_mul]
  · intro h; exact absurd (mem_univ _) h

lemma trace_pow_four {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) :
    trace (M ^ 4) = ∑ a, ∑ b, ∑ c, ∑ d, M a b * M b c * M c d * M d a := by
  rw [show M ^ 4 = M * M * M * M by simp [pow_succ]]
  simp only [trace, Matrix.diag_apply, mul_apply, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  calc ∑ d, ∑ c, ∑ b, M a b * M b c * M c d * M d a = ∑ d, ∑ b, ∑ c, M a b * M b c * M c d * M d a :=
        sum_congr rfl fun d _ => sum_comm
    _ = ∑ b, ∑ d, ∑ c, M a b * M b c * M c d * M d a := sum_comm
    _ = ∑ b, ∑ c, ∑ d, M a b * M b c * M c d * M d a := sum_congr rfl fun b _ => sum_comm


/-- The product of four entries of `HQ` along a closed walk, as a sum over the arrays `L`. -/
lemma qprod (I1 I2 I3 I4 : Tup r) :
    epsTup I1.compl * Q r I1.compl I2 * (epsTup I2.compl * Q r I2.compl I3) *
      (epsTup I3.compl * Q r I3.compl I4) * (epsTup I4.compl * Q r I4.compl I1) =
    ∑ L, if QCond L (I1, I2, I3, I4) then qWeight L (I1, I2, I3, I4) else 0 := by
  rw [Q_apply_eq_sum, Q_apply_eq_sum, Q_apply_eq_sum, Q_apply_eq_sum]
  symm
  set A := Fin r → Fin r → Fin (2 * r)
  let rev : A × A × A × A ≃ A × A × A × A :=
    ⟨fun q => (q.2.2.2, q.2.2.1, q.2.1, q.1), fun q => (q.2.2.2, q.2.2.1, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.sum_bijective (fun L => rev (quads L)) (rev.bijective.comp quads_bijective)
    (fun L => if QCond L (I1, I2, I3, I4) then qWeight L (I1, I2, I3, I4) else 0)
    (fun q => if IsArray I2 I1.compl q.2.2.2 ∧ IsArray I3 I2.compl q.2.2.1 ∧ IsArray I4 I3.compl q.2.1 ∧
      IsArray I1 I4.compl q.1 then epsTup I1.compl * epsTup I2.compl * epsTup I3.compl * epsTup I4.compl *
        (quadSign q.2.2.2 * quadSign q.2.2.1 * quadSign q.2.1 * quadSign q.1) else 0) (fun L => rfl)]
  simp only [Fintype.sum_prod_type]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun a4 _ => sum_congr rfl fun a3 _ => sum_congr rfl fun a2 _ => sum_congr rfl fun a1 _ => ?_
  by_cases h1 : IsArray I2 I1.compl a1 <;> by_cases h2 : IsArray I3 I2.compl a2 <;>
    by_cases h3 : IsArray I4 I3.compl a3 <;> by_cases h4 : IsArray I1 I4.compl a4 <;> simp [h1, h2, h3, h4]
  ring

open Classical in
/-- **Proposition 2.1**, first equation: `(-1)^r D_n = Tr_W((HQ)^4)` for `n = 2r`, `r ≥ 1`. The proof splits a
Latin square of order `2r` into four `r × r` quadrants: the trace expansion runs over closed walks
`I_1 → I_2 → I_3 → I_4 → I_1` and arrays `a_1, …, a_4` (`qprod`), the quadruples of arrays are the quadrants of the
arrays `L` of order `2r` (`quads_bijective`), the conditions on `I` hold for exactly one `I` if `L` is Latin and for
none otherwise (`sum_qcond`), and the weight is the row-column sign of `L` (`qcond_latin`). Janssen's identity turns
the row-column signs into `D_n`. -/
theorem four_quadrant_HQ (hr : 0 < r) : (-1 : ℤ) ^ r * D (2 * r) = trace ((H r * Q r) ^ 4) := by
  symm
  calc trace ((H r * Q r) ^ 4) = ∑ I1 : Tup r, ∑ I2 : Tup r, ∑ I3 : Tup r, ∑ I4 : Tup r,
        ∑ L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r),
        (if QCond L (I1, I2, I3, I4) then qWeight L (I1, I2, I3, I4) else 0) := by
        rw [trace_pow_four]; simp only [HQ_apply, qprod]
    _ = ∑ I : Tup r × Tup r × Tup r × Tup r, ∑ L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r),
          (if QCond L I then qWeight L I else 0) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r), ∑ I : Tup r × Tup r × Tup r × Tup r,
          (if QCond L I then qWeight L I else 0) := sum_comm
    _ = ∑ L : Fin (2 * r) → Fin (2 * r) → Fin (2 * r), if IsLatin L then rcSign L else 0 :=
        sum_congr rfl fun L _ => sum_qcond L
    _ = alonTarsiEvenOdd (2 * r) := (alonTarsiEvenOdd_eq_sum _).symm
    _ = (-1) ^ r * D (2 * r) := by
        rw [alonTarsiEvenOdd_eq_D]
        congr 1
        have e : 2 * r * (2 * r - 1) / 2 = r * (2 * r - 1) := by
          rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
        have hodd : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
        rw [e, pow_mul]
        rcases Nat.even_or_odd r with h | h
        · rw [h.neg_one_pow, one_pow]
        · rw [h.neg_one_pow, hodd.neg_one_pow]

end FourQuadrant

/-! ## The second equation -/

variable {r : ℕ}

/-- `Q^H Q = (-1)^r (HQ)^2`. -/
lemma QH_mul_Q : QH r * Q r = (-1 : ℤ) ^ r • (H r * Q r * (H r * Q r)) := by
  rw [QH, H_inv, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- **Proposition 2.1** (four-quadrant formula). For `n = 2r`, `r ≥ 1`,
`(-1)^r D_n = Tr_W((HQ)^4) = Tr_W((Q^H Q)^2)`. -/
theorem four_quadrant (hr : 0 < r) :
    (-1 : ℤ) ^ r * D (2 * r) = trace ((H r * Q r) ^ 4) ∧
      trace ((H r * Q r) ^ 4) = trace ((QH r * Q r) ^ 2) := by
  refine ⟨four_quadrant_HQ hr, ?_⟩
  rw [QH_mul_Q, smul_pow, trace_smul, ← pow_mul, show r * 2 = 2 * r by ring, pow_mul]
  simp only [neg_one_sq, one_pow, one_smul]
  congr 1
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq (H r * Q r)]

end AlonTarsiTwoP
