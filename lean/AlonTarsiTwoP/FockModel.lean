/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Fock

/-!
# Proof of Lemma 2.4 (the exterior algebra model)

Let `f_I` (`fEmb I`) be the basis vector of `ℱ` belonging to `e_I`. This file proves Lemma 2.4 in four steps.

1. *Leibniz expansion* (`Theta_apply_eq_sum`): `Θ_{B,A}` is the signed number of permutations of the `p^2` cells that
   preserve the colours and use every variable `z_{ji}` once (`FGood`).
2. *Support* (`Theta_support`): if `Θ_{B,A} ≠ 0`, every position occurs `p` times in `A` and in `B`, so
   `A = f_I` and `B = f_J`.
3. *Arrays* (`Theta_fEmb`): for `A = f_I`, `B = f_J` the contributing permutations correspond to the arrays of
   `𝒜(I, J)` (`arrOf`, `permOf`); the sign of the reordering of the cells is
   `γ ∏_i sort(row i) ∏_j sort(column j)` (`arrSign_eq`): pairs of cells in one row or one column give the sort signs,
   pairs in different rows and columns give `(-1)^{binom(p,2)^2} = γ`. Hence `Θ f_I = γ ∑_J Q_{J,I} f_J`.
4. *Hodge star and traces*: `⋆ f_I = γ ε(I) f_{Iᶜ}` (`shuffleSign_fEmb`). With the embedding matrix `E`
   (`embMat`, `Eᵀ E = 1`) this gives `Θ = E (γ Q) Eᵀ` and `σ(Θ) = E (γ Q^H) Eᵀ` (`Theta_eq_conj`,
   `sigma_Theta_eq_conj`), so words in `Θ`, `σ(Θ)` are `E (γ^m w(Q, Q^H)) Eᵀ`; Lemma 2.2 (`compression`) and
   `Q̄ = γ p! N` give the trace formula (`trace_wordEval_Theta`).

## Main statements

* `fock_model` (**Lemma 2.4**).
-/

namespace AlonTarsiTwoP
open Finset Matrix
open scoped Nat

variable {p : ℕ}

/-- A permutation contributing to `Θ_{B,A}`: it preserves the colours and uses every variable `z_{ji}` once. -/
def FGood (B A : FIdx p) (σ : Equiv.Perm (Fin (p ^ 2))) : Prop :=
  (∀ k, (ofLex (B.enum (σ k))).2 = (ofLex (A.enum k)).2) ∧
    Function.Bijective (fun k => ((ofLex (B.enum (σ k))).1, (ofLex (A.enum k)).1))

instance (B A : FIdx p) : DecidablePred (FGood B A) := fun _ => by unfold FGood; infer_instance

lemma card_filter_eq_one_iff {α β : Type*} [Fintype α] [DecidableEq β] (v : α → β) (w : β) :
    #{k | v k = w} = 1 ↔ ∃! k, v k = w := by
  rw [card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have h : ∀ k, v k = w ↔ k = a := fun k => by
      have := congrArg (k ∈ ·) ha; simpa using this
    exact ⟨a, (h a).2 rfl, fun y hy => (h y).1 hy⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, by ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact ⟨hu k, fun h => h ▸ ha⟩⟩

lemma sum_single_eq_allOnesExp_iff {n : ℕ} (v : Fin n → Fin p × Fin p) :
    ∑ k, Finsupp.single (v k) 1 = allOnesExp p ↔ Function.Bijective v := by
  classical
  rw [Function.bijective_iff_existsUnique, Finsupp.ext_iff]
  refine forall_congr' fun w => ?_
  rw [allOnesExp_apply, Finsupp.finsetSum_apply, ← card_filter_eq_one_iff]
  simp only [Finsupp.single_apply, sum_boole, Nat.cast_id]

/-- The Leibniz expansion of `Θ_{B,A}`. -/
theorem Theta_apply_eq_sum (B A : FIdx p) :
    Theta p B A = ∑ σ : Equiv.Perm (Fin (p ^ 2)), if FGood B A σ then ((Equiv.Perm.sign σ : ℤˣ) : ℤ) else 0 := by
  classical
  simp only [Theta, rho, compound, det_apply, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hc : ∀ k, (ofLex (B.enum (σ k))).2 = (ofLex (A.enum k)).2
  · have hprod : ∏ k, (tensorId (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)).submatrix B.enum A.enum (σ k) k =
        MvPolynomial.monomial (∑ k, Finsupp.single ((ofLex (B.enum (σ k))).1, (ofLex (A.enum k)).1) 1) 1 := by
      rw [MvPolynomial.monomial_sum_one]
      refine prod_congr rfl fun k _ => ?_
      simp [tensorId, hc k]
      rfl
    rw [hprod, MvPolynomial.coeff_monomial]
    simp only [sum_single_eq_allOnesExp_iff, FGood, hc, implies_true, true_and]
    split_ifs <;> simp
  · obtain ⟨k, hk⟩ := not_forall.1 hc
    rw [prod_eq_zero (mem_univ k) (by simp [tensorId, hk])]
    simp [FGood, hc]


lemma mem_fEmb (I : Tup p) (x : FBasis p) : x ∈ (fEmb I).1 ↔ (ofLex x).2 ∈ (I (ofLex x).1).1 := by
  simp [fEmb]

lemma card_fst_eq (j : Fin p) : #{w : Fin p × Fin p | w.1 = j} = p := by
  rw [card_filter, Fintype.sum_prod_type]; simp [apply_ite, sum_ite_eq']

lemma card_snd_eq (i : Fin p) : #{w : Fin p × Fin p | w.2 = i} = p := by
  rw [card_filter, Fintype.sum_prod_type]; simp

lemma KSub.enum_injective {κ : Type*} [LinearOrder κ] {k : ℕ} (A : KSub κ k) : Function.Injective A.enum :=
  (A.1.orderEmbOfFin A.2).injective

lemma KSub.enum_strictMono {κ : Type*} [LinearOrder κ] {k : ℕ} (A : KSub κ k) : StrictMono A.enum :=
  (A.1.orderEmbOfFin A.2).strictMono

lemma FBasis.ext {x y : FBasis p} (h1 : (ofLex x).1 = (ofLex y).1) (h2 : (ofLex x).2 = (ofLex y).2) : x = y :=
  ofLex.injective (Prod.ext h1 h2)

lemma FBasis.eq_toLex {x : FBasis p} {i : Fin p} {c : Fin (2 * p)} (h1 : (ofLex x).1 = i) (h2 : (ofLex x).2 = c) :
    x = toLex (i, c) :=
  FBasis.ext (by simpa using h1) (by simpa using h2)

lemma card_pos_eq (A : FIdx p) (i : Fin p) :
    #{x ∈ A.1 | (ofLex x).1 = i} = #{k : Fin (p ^ 2) | (ofLex (A.enum k)).1 = i} := by
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ A.1 A.2]
  rw [filter_image, card_image_of_injective _ (A.1.orderEmbOfFin A.2).injective]
  rfl

lemma exists_fEmb_of_card (A : FIdx p) (h : ∀ i, #{x ∈ A.1 | (ofLex x).1 = i} = p) : ∃ I : Tup p, A = fEmb I := by
  refine ⟨fun i => ⟨univ.filter fun c => toLex (i, c) ∈ A.1, ?_⟩, ?_⟩
  · refine Eq.trans ?_ (h i)
    refine card_nbij' (fun c => toLex (i, c)) (fun x => (ofLex x).2) ?_ ?_ ?_ ?_
    · intro c hc; simpa using hc
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [← FBasis.eq_toLex hx.2 rfl]; exact hx.1
    · intro c _; simp
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      exact (FBasis.eq_toLex hx.2 rfl).symm
  · apply Subtype.ext; ext x
    rw [mem_fEmb]
    simp

lemma card_filter_comp_bijective {α β : Type*} [Fintype α] [Fintype β] {v : α → β} (hv : Function.Bijective v)
    (P : β → Prop) [DecidablePred P] : #{k | P (v k)} = #{w | P w} := by
  set e := Equiv.ofBijective v hv
  refine card_nbij' e e.symm ?_ ?_ ?_ ?_
  · intro k hk; simpa [e] using hk
  · intro w hw
    simp only [coe_filter, Set.mem_ofPred_eq] at hw ⊢
    rw [show v (e.symm w) = w from Equiv.ofBijective_apply_symm_apply v hv w]; exact ⟨mem_univ _, hw.2⟩
  · intro k _; simp
  · intro w _; simp

lemma exists_good_of_Theta_ne_zero {B A : FIdx p} (h : Theta p B A ≠ 0) : ∃ σ, FGood B A σ := by
  by_contra hn
  push Not at hn
  exact h (by rw [Theta_apply_eq_sum]; exact sum_eq_zero fun σ _ => ite_eq_right_iff.2 fun h' => absurd h' (hn σ))

/-- `Θ_{B,A} ≠ 0` forces `A = f_I` and `B = f_J`. -/
theorem Theta_support {B A : FIdx p} (h : Theta p B A ≠ 0) : (∃ J, B = fEmb J) ∧ ∃ I, A = fEmb I := by
  obtain ⟨σ, -, hb⟩ := exists_good_of_Theta_ne_zero h
  constructor
  · refine exists_fEmb_of_card B fun j => ?_
    rw [card_pos_eq, ← card_filter_comp_bijective σ.bijective (fun k => (ofLex (B.enum k)).1 = j),
      card_filter_comp_bijective hb (fun w => w.1 = j)]
    exact card_fst_eq j
  · refine exists_fEmb_of_card A fun i => ?_
    rw [card_pos_eq, card_filter_comp_bijective hb (fun w => w.2 = i)]
    exact card_snd_eq i

def arrSign (a : Fin p → Fin p → Fin (2 * p)) : ℤ :=
  ∏ c : Fin p × Fin p, ∏ d : Fin p × Fin p,
    if toLex (c.1, a c.1 c.2) < toLex (d.1, a d.1 d.2) ∧ toLex (d.2, a d.1 d.2) < toLex (c.2, a c.1 c.2) then -1
    else 1

lemma card_lt_pairs : #{x : Fin p × Fin p | x.1 < x.2} = p.choose 2 := by
  simpa using Fintype.card_product_filter_lt (α := Fin p)

lemma prod_lt_pairs (s : ℤ) :
    ∏ c : Fin p, ∏ d : Fin p, (if c < d then s else 1) = s ^ p.choose 2 := by
  rw [← card_lt_pairs, ← Finset.prod_product' (f := fun c d => if c < d then s else 1)]
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
  rfl

theorem arrSign_eq (a : Fin p → Fin p → Fin (2 * p)) :
    arrSign a = gamma p * ((∏ i, sortSign (a i)) * ∏ j, sortSign (fun i => a i j)) := by
  have hpt : ∀ c d : Fin p × Fin p,
      (if toLex (c.1, a c.1 c.2) < toLex (d.1, a d.1 d.2) ∧ toLex (d.2, a d.1 d.2) < toLex (c.2, a c.1 c.2) then
        (-1 : ℤ) else 1) =
      (if c.1 < d.1 ∧ d.2 < c.2 then -1 else 1) *
        ((if c.1 = d.1 ∧ d.2 < c.2 ∧ a c.1 c.2 < a d.1 d.2 then -1 else 1) *
          (if c.2 = d.2 ∧ c.1 < d.1 ∧ a d.1 d.2 < a c.1 c.2 then -1 else 1)) := by
    rintro ⟨c1, c2⟩ ⟨d1, d2⟩
    simp only [Prod.Lex.toLex_lt_toLex]
    by_cases h1 : c1 = d1
    · subst h1
      by_cases h2 : c2 = d2
      · subst h2; simp
      · simp only [lt_irrefl, false_or, true_and, false_and, and_false, ite_false, mul_one, one_mul]
        rcases lt_or_gt_of_ne h2 with h | h
        · simp [not_lt.2 h.le, Ne.symm h2]
        · simp [h]
    · by_cases h2 : c2 = d2
      · subst h2
        simp only [h1, false_and, lt_irrefl, false_or, true_and, ite_false, one_mul, and_false, or_false]
      · simp only [h1, h2, Ne.symm h2, false_and, or_false, ite_false, mul_one]
  simp_rw [arrSign, hpt, prod_mul_distrib]
  have hX : ∏ c : Fin p × Fin p, ∏ d : Fin p × Fin p, (if c.1 < d.1 ∧ d.2 < c.2 then (-1 : ℤ) else 1) =
      gamma p := by
    simp only [Fintype.prod_prod_type]
    have h1 : ∀ c1 : Fin p, ∏ c2 : Fin p, ∏ d1 : Fin p, ∏ d2 : Fin p,
        (if c1 < d1 ∧ d2 < c2 then (-1 : ℤ) else 1) = ∏ d1, if c1 < d1 then (-1 : ℤ) ^ p.choose 2 else 1 := by
      intro c1
      rw [Finset.prod_comm]
      refine prod_congr rfl fun d1 _ => ?_
      by_cases h : c1 < d1
      · simp only [h, true_and, ite_true]
        rw [Finset.prod_comm]; exact prod_lt_pairs (-1)
      · simp [h]
    simp_rw [h1]
    rw [prod_lt_pairs, ← pow_mul, neg_one_pow_mul_self]; rfl
  have hR : ∏ c : Fin p × Fin p, ∏ d : Fin p × Fin p,
      (if c.1 = d.1 ∧ d.2 < c.2 ∧ a c.1 c.2 < a d.1 d.2 then (-1 : ℤ) else 1) = ∏ i, sortSign (a i) := by
    simp only [Fintype.prod_prod_type]
    refine prod_congr rfl fun c1 _ => ?_
    have : ∀ c2 : Fin p, ∏ d1 : Fin p, ∏ d2 : Fin p,
        (if c1 = d1 ∧ d2 < c2 ∧ a c1 c2 < a d1 d2 then (-1 : ℤ) else 1) =
          ∏ d2 : Fin p, (if d2 < c2 ∧ a c1 c2 < a c1 d2 then (-1 : ℤ) else 1) := by
      intro c2
      rw [prod_eq_single c1]
      · simp
      · intro d1 _ hd; simp [Ne.symm hd]
      · simp
    simp_rw [this]
    rw [sortSign, Finset.prod_comm]
  have hC : ∏ c : Fin p × Fin p, ∏ d : Fin p × Fin p,
      (if c.2 = d.2 ∧ c.1 < d.1 ∧ a d.1 d.2 < a c.1 c.2 then (-1 : ℤ) else 1) =
        ∏ j, sortSign (fun i => a i j) := by
    simp only [Fintype.prod_prod_type]
    have : ∀ c1 c2 d1 : Fin p, ∏ d2 : Fin p,
        (if c2 = d2 ∧ c1 < d1 ∧ a d1 d2 < a c1 c2 then (-1 : ℤ) else 1) =
          (if c1 < d1 ∧ a d1 c2 < a c1 c2 then (-1 : ℤ) else 1) := by
      intro c1 c2 d1
      rw [prod_eq_single c2]
      · simp
      · intro d2 _ hd; simp [Ne.symm hd]
      · simp
    simp_rw [this]
    rw [Finset.prod_comm]
    rfl
  rw [hX, hR, hC]


/-! ### Arrays and contributing permutations -/

section Arrays

variable {I J : Tup p}

/-- The ordered-wedge enumeration of a `p^2`-subset as an equivalence onto the subtype. -/
noncomputable def eEnum (A : FIdx p) : Fin (p ^ 2) ≃ A.1 := (A.1.orderIsoOfFin A.2).toEquiv

lemma eEnum_coe (A : FIdx p) (k : Fin (p ^ 2)) : ((eEnum A k : A.1) : FBasis p) = A.enum k := by
  simp [eEnum, KSub.enum, Finset.coe_orderIsoOfFin_apply]

lemma src_mem {a : Fin p → Fin p → Fin (2 * p)} (ha : IsArray I J a) (c : Fin p × Fin p) :
    toLex (c.1, a c.1 c.2) ∈ (fEmb I).1 := by
  rw [mem_fEmb, ofLex_toLex, ← ha.1 c.1]; exact mem_image_of_mem _ (mem_univ _)

lemma tgt_mem {a : Fin p → Fin p → Fin (2 * p)} (ha : IsArray I J a) (c : Fin p × Fin p) :
    toLex (c.2, a c.1 c.2) ∈ (fEmb J).1 := by
  rw [mem_fEmb, ofLex_toLex, ← ha.2 c.2]; exact mem_image_of_mem (fun i => a i c.2) (mem_univ _)

lemma card_fEmb_coe (I : Tup p) : Fintype.card (fEmb I).1 = Fintype.card (Fin p × Fin p) := by
  rw [Fintype.card_coe, (fEmb I).2, Fintype.card_prod, Fintype.card_fin, sq]

/-- The cells of an array as the elements of `f_I`: `(i, j) ↦ (i, a_{ij})`. -/
noncomputable def srcEquiv {a : Fin p → Fin p → Fin (2 * p)} (ha : IsArray I J a) : Fin p × Fin p ≃ (fEmb I).1 :=
  Equiv.ofBijective (fun c => ⟨toLex (c.1, a c.1 c.2), src_mem ha c⟩) (by
    rw [Fintype.bijective_iff_injective_and_card, card_fEmb_coe]
    refine ⟨?_, rfl⟩
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h' := congrArg (fun x => ofLex x.1) h
    simp only [ofLex_toLex, Prod.mk.injEq] at h'
    obtain ⟨rfl, h2⟩ := h'
    exact Prod.ext rfl (ha.row_injective i h2))

/-- The cells of an array as the elements of `f_J`: `(i, j) ↦ (j, a_{ij})`. -/
noncomputable def tgtEquiv {a : Fin p → Fin p → Fin (2 * p)} (ha : IsArray I J a) : Fin p × Fin p ≃ (fEmb J).1 :=
  Equiv.ofBijective (fun c => ⟨toLex (c.2, a c.1 c.2), tgt_mem ha c⟩) (by
    rw [Fintype.bijective_iff_injective_and_card, card_fEmb_coe]
    refine ⟨?_, rfl⟩
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h' := congrArg (fun x => ofLex x.1) h
    simp only [ofLex_toLex, Prod.mk.injEq] at h'
    obtain ⟨rfl, h2⟩ := h'
    exact Prod.ext (ha.col_injective j h2) rfl)

/-- The permutation of `Fin (p^2)` belonging to an array. -/
noncomputable def permOf {a : Fin p → Fin p → Fin (2 * p)} (ha : IsArray I J a) : Equiv.Perm (Fin (p ^ 2)) :=
  (eEnum (fEmb I)).trans ((srcEquiv ha).symm.trans ((tgtEquiv ha).trans (eEnum (fEmb J)).symm))

lemma enum_eq_src {a : Fin p → Fin p → Fin (2 * p)} (ha : IsArray I J a) (k : Fin (p ^ 2)) :
    (fEmb I).enum k = toLex (((srcEquiv ha).symm (eEnum _ k)).1,
      a ((srcEquiv ha).symm (eEnum _ k)).1 ((srcEquiv ha).symm (eEnum _ k)).2) := by
  rw [← eEnum_coe]
  conv_lhs => rw [← (srcEquiv ha).apply_symm_apply (eEnum _ k)]
  rfl

lemma enum_permOf {a : Fin p → Fin p → Fin (2 * p)} (ha : IsArray I J a) (k : Fin (p ^ 2)) :
    (fEmb J).enum (permOf ha k) = toLex (((srcEquiv ha).symm (eEnum _ k)).2,
      a ((srcEquiv ha).symm (eEnum _ k)).1 ((srcEquiv ha).symm (eEnum _ k)).2) := by
  rw [← eEnum_coe]
  simp only [permOf, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

lemma good_permOf {a : Fin p → Fin p → Fin (2 * p)} (ha : IsArray I J a) :
    FGood (fEmb J) (fEmb I) (permOf ha) := by
  constructor
  · intro k; rw [enum_permOf ha, enum_eq_src ha]; simp
  · have : (fun k => ((ofLex ((fEmb J).enum (permOf ha k))).1, (ofLex ((fEmb I).enum k)).1)) =
        fun k => Prod.swap ((srcEquiv ha).symm (eEnum _ k)) := by
      funext k; rw [enum_permOf ha, enum_eq_src ha]; simp; rfl
    rw [this]
    exact Prod.swap_bijective.comp ((srcEquiv ha).symm.bijective.comp (eEnum _).bijective)

/-- The array belonging to a contributing permutation: `a_{ij}` is the colour of the cell moved from position `i` to
position `j`. -/
noncomputable def arrOf {σ : Equiv.Perm (Fin (p ^ 2))} (hσ : FGood (fEmb J) (fEmb I) σ) :
    Fin p → Fin p → Fin (2 * p) :=
  fun i j => (ofLex ((fEmb I).enum ((Equiv.ofBijective _ hσ.2).symm (j, i)))).2

lemma ofBij_symm_spec {σ : Equiv.Perm (Fin (p ^ 2))} (hσ : FGood (fEmb J) (fEmb I) σ) (i j : Fin p) :
    (ofLex ((fEmb J).enum (σ ((Equiv.ofBijective _ hσ.2).symm (j, i))))).1 = j ∧
      (ofLex ((fEmb I).enum ((Equiv.ofBijective _ hσ.2).symm (j, i)))).1 = i := by
  have := Equiv.ofBijective_apply_symm_apply _ hσ.2 (j, i)
  simpa using this

lemma enum_arrOf {σ : Equiv.Perm (Fin (p ^ 2))} (hσ : FGood (fEmb J) (fEmb I) σ) (i j : Fin p) :
    (fEmb I).enum ((Equiv.ofBijective _ hσ.2).symm (j, i)) = toLex (i, arrOf hσ i j) :=
  FBasis.eq_toLex (ofBij_symm_spec hσ i j).2 rfl

lemma enum_sigma_arrOf {σ : Equiv.Perm (Fin (p ^ 2))} (hσ : FGood (fEmb J) (fEmb I) σ) (i j : Fin p) :
    (fEmb J).enum (σ ((Equiv.ofBijective _ hσ.2).symm (j, i))) = toLex (j, arrOf hσ i j) :=
  FBasis.eq_toLex (ofBij_symm_spec hσ i j).1 (hσ.1 _)

lemma isArray_arrOf {σ : Equiv.Perm (Fin (p ^ 2))} (hσ : FGood (fEmb J) (fEmb I) σ) : IsArray I J (arrOf hσ) := by
  set e := Equiv.ofBijective _ hσ.2
  constructor
  · intro i
    have hinj : Function.Injective (fun j => arrOf hσ i j) := by
      intro j j' h
      have h2 := (fEmb I).enum_injective ((enum_arrOf hσ i j).trans ((congrArg (fun c => toLex (i, c)) h).trans
        (enum_arrOf hσ i j').symm))
      have := congrArg Prod.fst (e.symm.injective h2)
      exact this
    refine eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      obtain ⟨j, -, rfl⟩ := mem_image.1 hc
      have hm := (fEmb I).enum_mem (e.symm (j, i))
      rw [enum_arrOf hσ i j, mem_fEmb] at hm
      simpa using hm
    · rw [card_image_of_injective _ hinj, (I i).2, card_univ, Fintype.card_fin]
  · intro j
    have hinj : Function.Injective (fun i => arrOf hσ i j) := by
      intro i i' h
      have h2 := (fEmb J).enum_injective ((enum_sigma_arrOf hσ i j).trans
        ((congrArg (fun c => toLex (j, c)) h).trans (enum_sigma_arrOf hσ i' j).symm))
      have := congrArg Prod.snd (e.symm.injective (σ.injective h2))
      exact this
    refine eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      obtain ⟨i, -, rfl⟩ := mem_image.1 hc
      have hm := (fEmb J).enum_mem (σ (e.symm (j, i)))
      rw [enum_sigma_arrOf hσ i j, mem_fEmb] at hm
      simpa using hm
    · rw [card_image_of_injective _ hinj, (J j).2, card_univ, Fintype.card_fin]

lemma permOf_arrOf {σ : Equiv.Perm (Fin (p ^ 2))} (hσ : FGood (fEmb J) (fEmb I) σ) (ha : IsArray I J (arrOf hσ)) :
    permOf ha = σ := by
  set e := Equiv.ofBijective _ hσ.2
  ext k : 1
  apply (fEmb J).enum_injective
  have hk : e.symm ((ofLex ((fEmb J).enum (σ k))).1, (ofLex ((fEmb I).enum k)).1) = k :=
    Equiv.ofBijective_symm_apply_apply _ hσ.2 k
  have hc : (srcEquiv ha).symm (eEnum _ k) =
      ((ofLex ((fEmb I).enum k)).1, (ofLex ((fEmb J).enum (σ k))).1) := by
    rw [Equiv.symm_apply_eq]
    apply Subtype.ext
    rw [eEnum_coe]
    show (fEmb I).enum k = toLex (_, arrOf hσ _ _)
    rw [← enum_arrOf hσ, hk]
  rw [enum_permOf ha, hc]
  simp only
  rw [← enum_sigma_arrOf hσ, hk]

lemma arrOf_permOf {a : Fin p → Fin p → Fin (2 * p)} (ha : IsArray I J a) : arrOf (good_permOf ha) = a := by
  funext i j
  set k0 := (eEnum (fEmb I)).symm (srcEquiv ha (i, j))
  have hc : (srcEquiv ha).symm (eEnum _ k0) = (i, j) := by simp [k0]
  have hk : (Equiv.ofBijective _ (good_permOf ha).2).symm (j, i) = k0 := by
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, enum_permOf ha, enum_eq_src ha, hc]; simp
  rw [arrOf, hk, enum_eq_src ha, hc]; simp

lemma sign_eq_arrSign {σ : Equiv.Perm (Fin (p ^ 2))} (hσ : FGood (fEmb J) (fEmb I) σ) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = arrSign (arrOf hσ) := by
  set e' : Fin p × Fin p ≃ Fin (p ^ 2) := (Equiv.prodComm _ _).trans (Equiv.ofBijective _ hσ.2).symm with he'
  rw [sign_eq_sortSign, ← sortSign_comp_strictMono (fEmb J).enum_strictMono, sortSign, arrSign, ← e'.prod_comp]
  refine prod_congr rfl fun c _ => ?_
  rw [← e'.prod_comp]
  refine prod_congr rfl fun d _ => ?_
  have h : e' c < e' d ↔ (fEmb I).enum (e' c) < (fEmb I).enum (e' d) :=
    ((fEmb I).enum_strictMono.lt_iff_lt).symm
  have hA : ∀ c : Fin p × Fin p, (fEmb I).enum (e' c) = toLex (c.1, arrOf hσ c.1 c.2) := fun c =>
    enum_arrOf hσ c.1 c.2
  have hB : ∀ c : Fin p × Fin p, (fEmb J).enum (σ (e' c)) = toLex (c.2, arrOf hσ c.1 c.2) := fun c =>
    enum_sigma_arrOf hσ c.1 c.2
  simp only [h, hA, hB]

end Arrays

/-- **Lemma 2.4**, first part: `Θ f_I = γ ∑_J Q_{J,I} f_J`. -/
theorem Theta_fEmb (I J : Tup p) : Theta p (fEmb J) (fEmb I) = gamma p * Q p J I := by
  rw [Theta_apply_eq_sum, Q, mul_sum, ← sum_filter]
  simp_rw [← arrSign_eq]
  refine sum_bij' (fun σ hσ => arrOf (mem_filter.1 hσ).2) (fun a ha => permOf (mem_filter.1 ha).2) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ; exact mem_filter.2 ⟨mem_univ _, isArray_arrOf _⟩
  · intro a ha; exact mem_filter.2 ⟨mem_univ _, good_permOf _⟩
  · intro σ hσ; exact permOf_arrOf _ _
  · intro a ha; exact arrOf_permOf _
  · intro σ hσ; exact sign_eq_arrSign _

lemma shuffleSign_eq_prod_all {κ : Type*} [Fintype κ] [LinearOrder κ] (S : Finset κ) :
    shuffleSign S = ∏ x, ∏ y, if x ∈ S ∧ y ∉ S ∧ y < x then (-1 : ℤ) else 1 := by
  rw [shuffleSign, ← Fintype.prod_prod_type' (f := fun x y => if x ∈ S ∧ y ∉ S ∧ y < x then (-1 : ℤ) else 1),
    Finset.prod_ite, prod_const, prod_const_one, mul_one]
  congr 2
  ext x; simp [and_assoc]


lemma fEmb_compl (I : Tup p) : (fEmb I.compl).1 = (fEmb I).1ᶜ := by
  ext x; simp [mem_fEmb, Tup.compl, Sub.compl]

lemma prod_FBasis {M : Type*} [CommMonoid M] (g : FBasis p → M) :
    ∏ y, g y = ∏ i : Fin p, ∏ a : Fin (2 * p), g (toLex (i, a)) := by
  rw [← Fintype.prod_prod_type' (f := fun i a => g (toLex (i, a)))]
  exact (Fintype.prod_equiv toLex (fun y => g (toLex y)) g (fun _ => rfl)).symm

/-- `⋆ f_I = γ ε(I) f_{Iᶜ}` for odd `p`. -/
theorem shuffleSign_fEmb (hp : Odd p) (I : Tup p) : shuffleSign (fEmb I).1 = gamma p * epsTup I := by
  rw [shuffleSign_eq_prod_all]
  simp only [prod_FBasis, mem_fEmb, ofLex_toLex, Prod.Lex.toLex_lt_toLex]
  have hpt : ∀ (i : Fin p) (a : Fin (2 * p)) (j : Fin p) (b : Fin (2 * p)),
      (if a ∈ (I i).1 ∧ b ∉ (I j).1 ∧ (j < i ∨ j = i ∧ b < a) then (-1 : ℤ) else 1) =
        (if j < i then (if a ∈ (I i).1 ∧ b ∉ (I j).1 then -1 else 1) else 1) *
          (if j = i then (if a ∈ (I i).1 ∧ b ∉ (I i).1 ∧ b < a then -1 else 1) else 1) := by
    intro i a j b
    by_cases hji : j < i
    · simp [hji, ne_of_lt hji]
    · by_cases he : j = i
      · subst he; simp
      · simp [hji, he]
  simp_rw [hpt, prod_mul_distrib]
  congr 1
  · -- the pairs in different rows
    have h1 : ∀ i j : Fin p, ∏ a : Fin (2 * p), ∏ b : Fin (2 * p),
        (if j < i then (if a ∈ (I i).1 ∧ b ∉ (I j).1 then (-1 : ℤ) else 1) else 1) =
          if j < i then -1 else 1 := by
      intro i j
      by_cases hji : j < i
      · simp only [hji, ite_true]
        have : ∀ a : Fin (2 * p), ∏ b : Fin (2 * p), (if a ∈ (I i).1 ∧ b ∉ (I j).1 then (-1 : ℤ) else 1) =
            if a ∈ (I i).1 then (-1) ^ p else 1 := by
          intro a
          by_cases ha : a ∈ (I i).1
          · simp only [ha, true_and, ite_true]
            rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
            congr 1
            rw [Finset.filter_not, Finset.card_sdiff_of_subset (filter_subset _ _)]
            simp [(I j).2]; omega
          · simp [ha]
        simp_rw [this]
        rw [Finset.prod_ite, prod_const, prod_const_one, mul_one, ← pow_mul]
        simp only [filter_mem_eq_inter, univ_inter, (I i).2]
        exact (hp.mul hp).neg_one_pow
      · simp [hji]
    have h2 : ∀ i : Fin p, ∏ a : Fin (2 * p), ∏ j : Fin p, ∏ b : Fin (2 * p),
        (if j < i then (if a ∈ (I i).1 ∧ b ∉ (I j).1 then (-1 : ℤ) else 1) else 1) =
          ∏ j : Fin p, if j < i then -1 else 1 := fun i => by
      rw [Finset.prod_comm]; exact prod_congr rfl fun j _ => h1 i j
    rw [prod_congr rfl fun i _ => h2 i, Finset.prod_comm, prod_lt_pairs]
    rfl
  · rw [epsTup]
    refine prod_congr rfl fun i _ => ?_
    rw [eps, shuffleSign_eq_prod_all]
    refine prod_congr rfl fun a _ => ?_
    rw [prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp


/-! ### The trace formula -/

variable (p) in
/-- The embedding `e_I ↦ f_I` of `W` into `ℱ` as a matrix. -/
def embMat : Matrix (FIdx p) (Tup p) ℤ := fun B I => if B = fEmb I then 1 else 0

lemma fEmb_injective : Function.Injective (fEmb (p := p)) := by
  intro I J h
  funext i
  apply Subtype.ext
  ext c
  have := congrArg (fun A : FIdx p => toLex (i, c) ∈ A.1) h
  simpa [mem_fEmb] using this

lemma embMat_mul_apply (X : Matrix (Tup p) (Tup p) ℤ) (J I : Tup p) : (embMat p * X) (fEmb J) I = X J I := by
  rw [mul_apply, sum_eq_single J]
  · simp [embMat]
  · intro J' _ hJ'; simp [embMat, fEmb_injective.ne (Ne.symm hJ')]
  · simp

lemma conj_embMat_apply (X : Matrix (Tup p) (Tup p) ℤ) (J I : Tup p) :
    (embMat p * X * (embMat p)ᵀ) (fEmb J) (fEmb I) = X J I := by
  rw [mul_apply, sum_eq_single I]
  · simp [embMat, embMat_mul_apply]
  · intro I' _ hI'; simp [embMat, fEmb_injective.ne (Ne.symm hI')]
  · simp

lemma conj_embMat_apply_of_not (X : Matrix (Tup p) (Tup p) ℤ) {B A : FIdx p}
    (h : ¬((∃ J, B = fEmb J) ∧ ∃ I, A = fEmb I)) : (embMat p * X * (embMat p)ᵀ) B A = 0 := by
  rw [not_and_or] at h
  rw [mul_apply]
  refine sum_eq_zero fun I' _ => ?_
  rcases h with h | h
  · push Not at h
    rw [mul_apply, sum_eq_zero fun J _ => by simp [embMat, h J], zero_mul]
  · push Not at h
    simp [embMat, h I']

/-- `Θ = E (γ Q) Eᵀ` for the embedding `E` of `W` into `ℱ`. -/
theorem Theta_eq_conj : Theta p = embMat p * (gamma p • Q p) * (embMat p)ᵀ := by
  ext B A
  by_cases h : (∃ J, B = fEmb J) ∧ ∃ I, A = fEmb I
  · obtain ⟨⟨J, rfl⟩, ⟨I, rfl⟩⟩ := h
    rw [conj_embMat_apply, Theta_fEmb, Matrix.smul_apply, smul_eq_mul]
  · rw [conj_embMat_apply_of_not _ h]
    by_contra hne
    exact h (Theta_support hne)

lemma embMat_transpose_mul : (embMat p)ᵀ * embMat p = 1 := by
  ext J I
  rw [mul_apply, one_apply, sum_eq_single (fEmb J)]
  · simp [embMat, fEmb_injective.eq_iff]
  · intro B _ hB; simp [embMat, hB]
  · simp

lemma gamma_mul_self : gamma p * gamma p = 1 := by
  rw [gamma, ← pow_add, ← two_mul, pow_mul]; simp

/-- `⋆ E = E (γ H)`: the Hodge star restricts to `γ H` on `W`. -/
lemma hodgeMat_mul_embMat (hp : Odd p) :
    hodgeMat (κ := FBasis p) (p ^ 2) * embMat p = embMat p * (gamma p • H p) := by
  ext B I
  rw [mul_apply, sum_eq_single (fEmb I), mul_apply, sum_eq_single I.compl]
  · simp only [embMat, Matrix.smul_apply, H, smul_eq_mul, hodgeMat]
    by_cases hB : B = fEmb I.compl
    · subst hB; rw [ite_eq_left (fEmb_compl I), shuffleSign_fEmb hp]; simp
    · have hB' : B.1 ≠ (fEmb I).1ᶜ := fun h => hB (Subtype.ext (h.trans (fEmb_compl I).symm))
      rw [ite_eq_right hB', ite_eq_right hB]; simp
  · intro J _ hJ; simp [H, hJ]
  · simp
  · intro A _ hA; simp [embMat, hA]
  · simp

lemma conj_embMat_mul (X Y : Matrix (Tup p) (Tup p) ℤ) :
    embMat p * X * (embMat p)ᵀ * (embMat p * Y * (embMat p)ᵀ) = embMat p * (X * Y) * (embMat p)ᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (embMat p)ᵀ (embMat p), embMat_transpose_mul, Matrix.one_mul]

lemma trace_conj_embMat (X : Matrix (Tup p) (Tup p) ℤ) : trace (embMat p * X * (embMat p)ᵀ) = trace X := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, embMat_transpose_mul, Matrix.one_mul]

lemma wordEval_conj (X Y : Matrix (Tup p) (Tup p) ℤ) (w : List Bool) (hw : w ≠ []) :
    wordEval (embMat p * X * (embMat p)ᵀ) (embMat p * Y * (embMat p)ᵀ) w = embMat p * wordEval X Y w * (embMat p)ᵀ := by
  induction w with
  | nil => exact absurd rfl hw
  | cons b w ih =>
    rw [wordEval_cons, wordEval_cons]
    by_cases hw' : w = []
    · subst hw'; cases b <;> simp
    · rw [ih hw']; cases b <;> simp [conj_embMat_mul]

lemma wordEval_smul {n : Type*} [Fintype n] [DecidableEq n] (c : ℤ) (A B : Matrix n n ℤ) (w : List Bool) :
    wordEval (c • A) (c • B) w = c ^ w.length • wordEval A B w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [wordEval_cons, wordEval_cons, ih, List.length_cons, pow_succ']
    cases b
    · show c • A * (c ^ w.length • wordEval A B w) = (c * c ^ w.length) • (A * wordEval A B w)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · show c • B * (c ^ w.length • wordEval A B w) = (c * c ^ w.length) • (B * wordEval A B w)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- `σ(Θ) = E (γ Q^H) Eᵀ`. -/
theorem sigma_Theta_eq_conj (hp : Odd p) : sigmaF (Theta p) = embMat p * (gamma p • QH p) * (embMat p)ᵀ := by
  set S := hodgeMat (κ := FBasis p) (p ^ 2)
  set E := embMat p
  have hodd4 : Odd (p ^ 2 * p ^ 2) := (hp.pow).mul hp.pow
  have hmap : S.map (Int.castRingHom ℤ) = S := by ext; simp
  have hSS : S * S = -1 := by
    rw [hodgeMat_mul_self card_FBasis, hodd4.neg_one_pow, neg_smul, one_smul]
  have hSinv : S⁻¹ = -S := inv_eq_right_inv (by rw [mul_neg, hSS, neg_neg])
  have hST : Sᵀ = -S := by rw [hodgeMat_transpose, hodd4.neg_one_pow, neg_smul, one_smul]
  have hSE : S * E = E * (gamma p • H p) := hodgeMat_mul_embMat hp
  have hES : Eᵀ * S = -((gamma p • H p)ᵀ * Eᵀ) := by
    have := congrArg transpose hSE
    rw [transpose_mul, transpose_mul, hST, Matrix.mul_neg] at this
    rw [← this, neg_neg]
  have hHT : (H p)ᵀ = -H p := by rw [H_transpose, hp.neg_one_pow, neg_smul, one_smul]
  have hHinv : (H p)⁻¹ = -H p := by rw [H_inv, hp.neg_one_pow, neg_smul, one_smul]
  have hγ := gamma_mul_self (p := p)
  rw [sigmaF, hodgeConj, hmap, hSinv, Theta_eq_conj]
  calc S * (E * (gamma p • Q p) * Eᵀ) * -S = -((S * E) * (gamma p • Q p) * (Eᵀ * S)) := by
        simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = E * (gamma p • QH p) * Eᵀ := by
        rw [hSE, hES, QH, hHinv, transpose_smul, hHT]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_assoc, smul_neg]
        rw [show gamma p * (gamma p * gamma p) = gamma p by rw [hγ, mul_one]]

/-- `Q̄ = γ p! N` and `Q̄^H = γ p! T`. -/
lemma Qbar_eq_smul_N (hp : Odd p) : Qbar p = (gamma p * p !) • N p := by
  obtain ⟨-, -, -, hdvd⟩ := compression hp
  ext B A
  rw [Matrix.smul_apply, smul_eq_mul]
  show Qbar p B A = gamma p * p ! * (gamma p * (Qbar p B A / p !))
  obtain ⟨q, hq⟩ := hdvd B A
  rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
  linear_combination (-(p ! : ℤ) * q) * gamma_mul_self (p := p)

lemma QbarH_eq_smul_T (hp : Odd p) : QbarH p = (gamma p * p !) • T p := by
  rw [QbarH, Qbar_eq_smul_N hp, T, Matrix.mul_smul, Matrix.smul_mul]

/-- **Lemma 2.4**, trace formula: `Tr_ℱ w(Θ, σ(Θ)) = (p!)^m Tr_E w(N, T)` for words of positive length `m`. -/
theorem trace_wordEval_Theta (hp : p.Prime) (hp2 : p ≠ 2) (w : List Bool) (hw : w ≠ []) :
    trace (wordEval (Theta p) (sigmaF (Theta p)) w) = (p ! : ℤ) ^ w.length * trace (wordEval (N p) (T p) w) := by
  have hodd := hp.odd_of_ne_two hp2
  rw [sigma_Theta_eq_conj hodd, Theta_eq_conj, wordEval_conj _ _ w hw, trace_conj_embMat, wordEval_smul,
    trace_smul, (compression hodd).2.2.1 w hw, Qbar_eq_smul_N hodd, QbarH_eq_smul_T hodd, wordEval_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_pow, ← mul_assoc, gamma_mul_self, one_mul]

/-- **Lemma 2.4** (exterior algebra model). For an odd prime `p`: `Θ f_I = γ ∑_J Q_{J,I} f_J`; `Θ` vanishes on the
orthogonal complement of the span `𝒲` of the `f_I` and maps into `𝒲`; `⋆ f_I = γ ε(I) f_{Iᶜ}` (so that
`σ(Θ) = γ Q^H` on `𝒲`); and for every word `w` of positive length `m`,
`Tr_ℱ w(Θ, σ(Θ)) = (p!)^m Tr_E w(N, T)`. -/
theorem fock_model (hp : p.Prime) (hp2 : p ≠ 2) :
    (∀ I J : Tup p, Theta p (fEmb J) (fEmb I) = gamma p * Q p J I) ∧
      (∀ B A, Theta p B A ≠ 0 → (∃ J, B = fEmb J) ∧ ∃ I, A = fEmb I) ∧
      (∀ I : Tup p, hodgeMat (p ^ 2) (fEmb I.compl) (fEmb I) = gamma p * epsTup I) ∧
      ∀ w : List Bool, w ≠ [] →
        trace (wordEval (Theta p) (sigmaF (Theta p)) w) = (p ! : ℤ) ^ w.length * trace (wordEval (N p) (T p) w) :=
  ⟨Theta_fEmb, fun _ _ h => Theta_support h, fun I => by
    rw [hodgeMat, ite_eq_left (fEmb_compl I), shuffleSign_fEmb (hp.odd_of_ne_two hp2)],
    trace_wordEval_Theta hp hp2⟩

end AlonTarsiTwoP
