/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.Lucas

/-!
# Permutations with three cycles

The three-cycle form `Ψ` of Section 4.3 is a sum over the partitions of `𝔽_p` into three parts, weighted by the
numbers `(|S_j| - 1)!` of cyclic orders; the routing counts produce sums over the permutations with three cycles. This
file connects the two (`sum_numCycles_three`):

`6 ∑_{τ, c(τ) = 3} ∏_{cycles D of τ} h(D) = ∑_{l : β ↠ Fin 3} ∏_j (|l⁻¹(j)| - 1)! h(l⁻¹(j))`.

* `card_numCycles_eq_one`: there are `(n - 1)!` cyclic permutations of an `n`-element type (from the rising factorial
  identity `sum_prod_markWeight` of the copied module `AlonTarsiOrders.Lucas`).
* `card_cycFib`: the permutations whose cycles are the fibres of a surjection `l` number `∏_j (|l⁻¹(j)| - 1)!`
  (`gluePerm` glues permutations of the fibres).
* `card_labellings`: the labellings of the cycles of `τ` by `Fin 3` number `6` if `τ` has three cycles.
-/

namespace AlonTarsiTwoP

open Finset AlonTarsiOrders Function
open scoped Nat

section Bridge

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
/-- A permutation has one cycle iff all points lie in the same cycle (for a nonempty type). -/
lemma numCycles_eq_one_iff [Nonempty β] (σ : Equiv.Perm β) : numCycles σ = 1 ↔ ∀ x y, σ.SameCycle x y := by
  rw [numCycles, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs, -⟩ x y
    exact Quotient.exact (Subsingleton.elim (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x) (Quotient.mk _ y))
  · intro h
    refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ (Classical.arbitrary β)⟩⟩
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (h _ _)

/-- There are `(n - 1)!` cyclic permutations of a type with `n ≥ 1` elements. -/
lemma card_numCycles_eq_one (hβ : 0 < Fintype.card β) :
    #{σ : Equiv.Perm β | numCycles σ = 1} = (Fintype.card β - 1)! := by
  have h := sum_prod_markWeight (β := β) (fun _ => False) (Polynomial.X : Polynomial ℤ)
  have hmw : ∀ C : Finset β, markWeight (Polynomial.X : Polynomial ℤ) #{x ∈ C | False} = Polynomial.X := by
    intro C; simp [markWeight]
  have e1 : #({x | ¬False} : Finset β) = Fintype.card β := by simp
  have e2 : #({x | False} : Finset β) = 0 := by simp
  simp only [hmw, prod_const, e1, e2, zero_add] at h
  have hc := congrArg (fun P : Polynomial ℤ => P.coeff 1) h
  rw [Polynomial.finsetSum_coeff] at hc
  simp only [Polynomial.coeff_X_pow, ← numCycles_eq_card_cycleSets] at hc
  rw [sum_boole] at hc
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card β = n + 1 := ⟨Fintype.card β - 1, by omega⟩
  rw [hn, prod_range_succ', Nat.cast_zero, add_zero, Polynomial.coeff_mul_X, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_prod] at hc
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, zero_add] at hc
  rw [hn, Nat.add_sub_cancel]
  have e : ∏ i ∈ range n, ((i + 1 : ℕ) : ℤ) = (n ! : ℤ) := by
    rw [← Nat.cast_prod, prod_range_add_one_eq_factorial]
  have hc' : (#{σ : Equiv.Perm β | 1 = numCycles σ} : ℤ) = n ! := by rw [hc, ← e]
  have : #{σ : Equiv.Perm β | 1 = numCycles σ} = #{σ : Equiv.Perm β | numCycles σ = 1} := by
    congr 1; ext σ; simp [eq_comm]
  exact_mod_cast this ▸ hc'


/-- `τ` has as cycles exactly the fibres of `l`. -/
def CycFib {ι : Type*} (l : β → ι) (τ : Equiv.Perm β) : Prop := ∀ x y, τ.SameCycle x y ↔ l x = l y

instance {ι : Type*} [DecidableEq ι] (l : β → ι) : DecidablePred (CycFib l) := fun τ => by
  unfold CycFib; infer_instance

section Glue

variable {ι : Type*} (l : β → ι) (σs : ∀ j, Equiv.Perm {x // l x = j})

omit [Fintype β] [DecidableEq β] in
/-- The permutation of `β` acting on the fibre `{l = j}` by `σs j`. -/
def gluePerm : Equiv.Perm β where
  toFun x := (σs (l x) ⟨x, rfl⟩).1
  invFun x := ((σs (l x)).symm ⟨x, rfl⟩).1
  left_inv x := by
    have h : ∀ j (a : {x // l x = j}), (((σs (l (σs j a).1)).symm ⟨(σs j a).1, rfl⟩).1) = a.1 := by
      intro j a
      have hj : l (σs j a).1 = j := (σs j a).2
      have : ∀ (k : ι) (hk : k = j) (b : {x // l x = k}) (hb : b.1 = (σs j a).1), ((σs k).symm b).1 = a.1 := by
        intro k hk b hb; subst hk
        rw [show b = σs k a from Subtype.ext hb, Equiv.symm_apply_apply]
      exact this _ hj _ rfl
    exact h (l x) ⟨x, rfl⟩
  right_inv x := by
    have h : ∀ j (a : {x // l x = j}), ((σs (l ((σs j).symm a).1)) ⟨((σs j).symm a).1, rfl⟩).1 = a.1 := by
      intro j a
      have hj : l ((σs j).symm a).1 = j := ((σs j).symm a).2
      have : ∀ (k : ι) (hk : k = j) (b : {x // l x = k}) (hb : b.1 = ((σs j).symm a).1), (σs k b).1 = a.1 := by
        intro k hk b hb; subst hk
        rw [show b = (σs k).symm a from Subtype.ext hb, Equiv.apply_symm_apply]
      exact this _ hj _ rfl
    exact h (l x) ⟨x, rfl⟩

omit [Fintype β] [DecidableEq β] in
lemma gluePerm_apply (j : ι) (a : {x // l x = j}) : gluePerm l σs a.1 = (σs j a).1 := by
  obtain ⟨x, rfl⟩ := a
  rfl

omit [Fintype β] [DecidableEq β] in
lemma gluePerm_pow_apply (n : ℕ) (j : ι) (a : {x // l x = j}) : (gluePerm l σs ^ n) a.1 = ((σs j ^ n) a).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, gluePerm_apply, pow_succ', Equiv.Perm.mul_apply]

end Glue

/-- The permutations whose cycles are the fibres of a surjection `l` number `∏_j (|l⁻¹(j)| - 1)!`. -/
lemma card_cycFib {ι : Type*} [Fintype ι] [DecidableEq ι] (l : β → ι) (hl : Surjective l) :
    #{τ : Equiv.Perm β | CycFib l τ} = ∏ j, (#{x | l x = j} - 1)! := by
  have hne : ∀ j, Nonempty {x // l x = j} := fun j => by
    obtain ⟨x, hx⟩ := hl j; exact ⟨⟨x, hx⟩⟩
  have hpres : ∀ τ : Equiv.Perm β, CycFib l τ → ∀ x, l (τ x) = l x := fun τ hτ x =>
    ((hτ x (τ x)).1 (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))).symm
  let e : {τ : Equiv.Perm β // CycFib l τ} ≃ ∀ j, {σ : Equiv.Perm {x // l x = j} // numCycles σ = 1} :=
    { toFun := fun τ j => ⟨τ.1.subtypePerm (fun x => by rw [hpres τ.1 τ.2 x]), by
        have := hne j
        rw [numCycles_eq_one_iff]
        intro a b
        rw [Equiv.Perm.sameCycle_subtypePerm]
        exact (τ.2 _ _).2 (a.2.trans b.2.symm)⟩
      invFun := fun σs => ⟨gluePerm l (fun j => (σs j).1), by
        intro x y
        constructor
        · intro h
          obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
          have := gluePerm_pow_apply l (fun j => (σs j).1) n (l x) ⟨x, rfl⟩
          rw [hn] at this
          rw [this]
          exact (((σs (l x)).1 ^ n) ⟨x, rfl⟩).2.symm
        · intro h
          have := hne (l x)
          have hall := (numCycles_eq_one_iff (σs (l x)).1).1 (σs (l x)).2 ⟨x, rfl⟩ ⟨y, h.symm⟩
          obtain ⟨n, hn⟩ := hall.exists_nat_pow_eq
          refine ⟨n, ?_⟩
          rw [zpow_natCast]
          have := gluePerm_pow_apply l (fun j => (σs j).1) n (l x) ⟨x, rfl⟩
          rw [this, hn]⟩
      left_inv := fun τ => by
        apply Subtype.ext
        ext x
        rfl
      right_inv := fun σs => by
        funext j
        apply Subtype.ext
        ext a
        simp only [Equiv.Perm.subtypePerm_apply]
        exact gluePerm_apply l (fun j => (σs j).1) j a }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_pi] at hcard
  rw [hcard]
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.card_subtype, card_numCycles_eq_one, Fintype.card_subtype]
  rw [Fintype.card_subtype]
  obtain ⟨x, hx⟩ := hl j
  exact card_pos.2 ⟨x, by simp [hx]⟩


/-- The labellings of the cycles of `τ` by `Fin 3`: `6` if `τ` has three cycles, none otherwise. -/
lemma card_labellings (τ : Equiv.Perm β) :
    #{l : β → Fin 3 | Surjective l ∧ CycFib l τ} = if numCycles τ = 3 then 6 else 0 := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid τ)
  have hQ : numCycles τ = Fintype.card Q := by rw [numCycles, Nat.card_eq_fintype_card]
  let e : {l : β → Fin 3 // Surjective l ∧ CycFib l τ} ≃ (Q ≃ Fin 3) :=
    { toFun := fun l => Equiv.ofBijective (Quotient.lift l.1 (fun x y hxy => (l.2.2 x y).1 hxy)) ⟨by
          intro q1 q2 hq
          induction q1 using Quotient.inductionOn
          induction q2 using Quotient.inductionOn
          exact Quotient.sound ((l.2.2 _ _).2 hq), by
          intro j
          obtain ⟨x, hx⟩ := l.2.1 j
          exact ⟨Quotient.mk _ x, hx⟩⟩
      invFun := fun μ => ⟨fun x => μ (Quotient.mk _ x), fun j => by
          obtain ⟨q, hq⟩ := μ.surjective j
          induction q using Quotient.inductionOn
          exact ⟨_, hq⟩, fun x y => by
          rw [μ.injective.eq_iff]
          exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩⟩
      left_inv := fun l => by apply Subtype.ext; funext x; rfl
      right_inv := fun μ => by
        ext q
        induction q using Quotient.inductionOn
        rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, hQ]
  split_ifs with h3
  · rw [Fintype.card_equiv (Fintype.equivFinOfCardEq h3), h3]; rfl
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun f => h3 (by rw [Fintype.card_congr f, Fintype.card_fin])⟩

/-- **Permutations with three cycles.** `6 ∑_{τ, c(τ) = 3} ∏_{cycles D} h(D) = ∑_l ∏_j (|S_j| - 1)! h(S_j)`, the
sum over the surjections `l : β → Fin 3` with fibres `S_j`. -/
theorem sum_numCycles_three {R : Type*} [CommRing R] (h : Finset β → R) :
    6 * ∑ τ ∈ univ.filter (fun τ : Equiv.Perm β => numCycles τ = 3), ∏ D ∈ cycleSets τ, h D =
      ∑ l ∈ univ.filter (fun l : β → Fin 3 => Surjective l),
        ∏ j : Fin 3, (((#{x | l x = j} - 1)! : ℕ) : R) * h {x | l x = j} := by
  have hcyc : ∀ (l : β → Fin 3), Surjective l → ∀ τ, CycFib l τ →
      ∏ D ∈ cycleSets τ, h D = ∏ j : Fin 3, h {x | l x = j} := by
    intro l hl τ hτ
    have hset : cycleSets τ = univ.image (fun j : Fin 3 => ({x | l x = j} : Finset β)) := by
      ext D
      simp only [cycleSets, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨l x, ?_⟩
        ext y; simp [cycleSet, hτ x y, eq_comm]
      · rintro ⟨j, rfl⟩
        obtain ⟨x, rfl⟩ := hl j
        refine ⟨x, ?_⟩
        ext y; simp [cycleSet, hτ x y, eq_comm]
    rw [hset, prod_image]
    intro i _ j _ hij
    obtain ⟨x, rfl⟩ := hl i
    have : x ∈ univ.filter (fun y => l y = l x) := by simp
    have hij' : univ.filter (fun y => l y = l x) = univ.filter (fun y => l y = j) := hij
    rw [hij'] at this
    exact (mem_filter.1 this).2
  have step1 : ∀ l ∈ univ.filter (fun l : β → Fin 3 => Surjective l),
      ∏ j : Fin 3, (((#{x | l x = j} - 1)! : ℕ) : R) * h {x | l x = j} =
        ∑ τ ∈ univ.filter (CycFib l), ∏ D ∈ cycleSets τ, h D := by
    intro l hl
    have hl' := (mem_filter.1 hl).2
    rw [sum_congr rfl fun τ hτ => hcyc l hl' τ (mem_filter.1 hτ).2, sum_const, card_cycFib l hl', nsmul_eq_mul,
      prod_mul_distrib, Nat.cast_prod]
  rw [sum_congr rfl step1]
  rw [sum_comm' (t' := univ) (s' := fun τ => univ.filter (fun l : β → Fin 3 => Surjective l ∧ CycFib l τ))
    (fun l τ => by simp)]
  simp only [sum_const, card_labellings, nsmul_eq_mul]
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  split_ifs <;> simp

end Bridge

end AlonTarsiTwoP
