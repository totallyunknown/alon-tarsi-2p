/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Two counting lemmas (Section 3.1)

* `orbit_sums_stabilizer` and `orbit_sums_pGroup` (**Lemma 3.2**, orbit sums): let a finite abelian group `G` act on a
  finite set `X` and let `f` be a `G`-invariant function with values in a commutative ring `R`. For `H ≤ G` the sum of
  `f` over the points with stabiliser `H` is `[G : H]` times the sum over one point of each of these orbits; if `|G|`
  is a power of `p`, the sum of `f` over `X` is congruent modulo `pR` to its sum over the fixed points of `G`.
  The groups in the paper are elementary abelian `p`-groups written additively, so the lemma is stated for additive
  actions.
* `three_cycles` (**Lemma 3.3**): let `P(t) = ∑_{k ≥ 1} c_k t^k` with `P(-p) = 0`, and `h ≥ 1` with `p c_1 ≡ 0` and
  `p^k c_k ≡ 0 (mod p^h)` for `k ≥ 4`. Then `P(-2p) ≡ -4 p^3 c_3 (mod p^h)`. It is stated for an arbitrary commutative
  ring `R` and element `x` in place of `p` (the paper uses `R = ℤ_(p)`), congruences being membership in the ideal
  `(x^h)`.
-/

namespace AlonTarsiTwoP

open Finset Polynomial

/-! ## Lemma 3.2 -/

section OrbitSums

variable {G X R : Type*} [AddCommGroup G] [Fintype G] [AddAction G X] [Fintype X] [CommRing R]

omit [Fintype G] in
open Classical in
/-- **Lemma 3.2** (orbit sums), first part. For a subgroup `H`, the sum of a `G`-invariant `f` over the points with
stabiliser `H` is `[G : H]` times the sum of `f` over one point (`ω.out`) of each orbit `ω` consisting of such points. -/
theorem orbit_sums_stabilizer (f : X → R) (hf : ∀ (g : G) (x : X), f (g +ᵥ x) = f x) (H : AddSubgroup G) :
    ∑ x ∈ univ.filter (fun x => AddAction.stabilizer G x = H), f x =
      H.index • ∑ ω ∈ univ.filter (fun ω : AddAction.orbitRel.Quotient G X => AddAction.stabilizer G ω.out = H),
        f ω.out := by
  let Ω := AddAction.orbitRel.Quotient G X
  have hstab : ∀ (g : G) (x : X), AddAction.stabilizer G (g +ᵥ x) = AddAction.stabilizer G x := by
    intro g x
    ext h
    simp only [AddAction.mem_stabilizer_iff]
    rw [vadd_comm h g x]
    exact ⟨fun e => by simpa using congrArg (fun y => -g +ᵥ y) e, fun e => by rw [e]⟩
  let F : X → R := fun x => if AddAction.stabilizer G x = H then f x else 0
  have hsum : ∑ x, F x = ∑ ω : Ω, ∑ x : {x : X // (Quotient.mk'' x : Ω) = ω}, F x.1 :=
    (Fintype.sum_equiv (Equiv.sigmaFiberEquiv (fun x : X => (Quotient.mk'' x : Ω))).symm F
      (fun s => F s.2.1) (fun _ => rfl)).trans
      (Fintype.sum_sigma (fun s : Σ ω : Ω, {x : X // (Quotient.mk'' x : Ω) = ω} => F s.2.1))
  have hconst : ∀ ω : Ω, ∀ x : {x : X // (Quotient.mk'' x : Ω) = ω}, F x.1 = F ω.out := by
    intro ω x
    have hx : x.1 ∈ AddAction.orbit G ω.out := by
      have : (Quotient.mk'' x.1 : Ω) = Quotient.mk'' ω.out := by rw [x.2, Quotient.out_eq']
      exact Quotient.exact' this
    obtain ⟨g, hg⟩ := hx
    simp only [F, ← hg, hstab, hf]
  have hfib : ∀ ω : Ω, Fintype.card {x : X // (Quotient.mk'' x : Ω) = ω} =
      (AddAction.stabilizer G ω.out).index := by
    intro ω
    rw [AddAction.index_stabilizer, Set.ncard_eq_toFinset_card', Fintype.card_subtype]
    congr 1
    ext x
    rw [mem_filter, Set.mem_toFinset]
    simp only [mem_univ, true_and]
    constructor
    · intro hx
      have : (Quotient.mk'' x : Ω) = Quotient.mk'' ω.out := by rw [hx, Quotient.out_eq']
      exact Quotient.exact' this
    · intro hx
      have : (Quotient.mk'' x : Ω) = Quotient.mk'' ω.out :=
        Quotient.sound' (AddAction.orbitRel_apply.mpr hx)
      rw [this, Quotient.out_eq']
  calc ∑ x ∈ univ.filter (fun x => AddAction.stabilizer G x = H), f x = ∑ x, F x := by
        rw [sum_filter]
    _ = ∑ ω : Ω, ∑ x : {x : X // (Quotient.mk'' x : Ω) = ω}, F x.1 := hsum
    _ = ∑ ω : Ω, (AddAction.stabilizer G ω.out).index • F ω.out := by
        refine sum_congr rfl fun ω _ => ?_
        rw [Fintype.sum_congr _ _ (hconst ω), sum_const, card_univ, hfib]
    _ = _ := by
        rw [smul_sum, sum_filter]
        refine sum_congr rfl fun ω _ => ?_
        by_cases h : AddAction.stabilizer G ω.out = H
        · simp [F, h]
        · simp [F, h]


/-- Auxiliary: a `G`-invariant function vanishing at the fixed points of a `p`-group has sum divisible by `p`. -/
theorem sum_eq_mul_of_pGroup (F : X → R) (hF : ∀ (g : G) (x : X), F (g +ᵥ x) = F x)
    (hF0 : ∀ x, (∀ g : G, g +ᵥ x = x) → F x = 0) {p k : ℕ} (hp : p.Prime) (hG : Fintype.card G = p ^ k) :
    ∃ y : R, ∑ x, F x = (p : R) * y := by
  classical
  let Ω := AddAction.orbitRel.Quotient G X
  have hsum : ∑ x, F x = ∑ ω : Ω, ∑ x : {x : X // (Quotient.mk'' x : Ω) = ω}, F x.1 :=
    (Fintype.sum_equiv (Equiv.sigmaFiberEquiv (fun x : X => (Quotient.mk'' x : Ω))).symm F
      (fun s => F s.2.1) (fun _ => rfl)).trans
      (Fintype.sum_sigma (fun s : Σ ω : Ω, {x : X // (Quotient.mk'' x : Ω) = ω} => F s.2.1))
  rw [hsum]
  have hconst : ∀ ω : Ω, ∀ x : {x : X // (Quotient.mk'' x : Ω) = ω}, F x.1 = F ω.out := by
    intro ω x
    have hx : x.1 ∈ AddAction.orbit G ω.out := by
      have : (Quotient.mk'' x.1 : Ω) = Quotient.mk'' ω.out := by rw [x.2, Quotient.out_eq']
      exact Quotient.exact' this
    obtain ⟨g, hg⟩ := hx
    rw [← hg, hF]
  have hcard : ∀ ω : Ω, F ω.out ≠ 0 → p ∣ Fintype.card {x : X // (Quotient.mk'' x : Ω) = ω} := by
    intro ω hω
    have hfib : Fintype.card {x : X // (Quotient.mk'' x : Ω) = ω} =
        Fintype.card (AddAction.orbit G ω.out) := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      constructor
      · intro hx
        have : (Quotient.mk'' x : Ω) = Quotient.mk'' ω.out := by rw [hx, Quotient.out_eq']
        exact Quotient.exact' this
      · intro hx
        have : (Quotient.mk'' x : Ω) = Quotient.mk'' ω.out := Quotient.sound' (AddAction.orbitRel_apply.mpr hx)
        rw [this, Quotient.out_eq']
    rw [hfib]
    have h1 := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup G ω.out
    have hd : Fintype.card (AddAction.orbit G ω.out) ∣ p ^ k := by
      rw [← hG, ← h1]; exact dvd_mul_right _ _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 hd
    rcases j with _ | j
    · exfalso
      apply hω
      apply hF0
      intro g
      rw [pow_zero, Fintype.card_eq_one_iff] at hj
      obtain ⟨a, ha⟩ := hj
      have e1 := ha ⟨g +ᵥ ω.out, g, rfl⟩
      have e2 := ha ⟨ω.out, AddAction.mem_orbit_self _⟩
      exact congrArg Subtype.val (e1.trans e2.symm)
    · rw [hj]; exact dvd_pow_self p (Nat.succ_ne_zero j)
  refine ⟨∑ ω : Ω, ((Fintype.card {x : X // (Quotient.mk'' x : Ω) = ω} / p : ℕ) : R) * F ω.out, ?_⟩
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_congr _ _ (hconst ω), sum_const, card_univ, nsmul_eq_mul]
  by_cases hω : F ω.out = 0
  · simp [hω]
  · rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (hcard ω hω)]

/-- **Lemma 3.2** (orbit sums), second part. If `|G| = p^k` for a prime `p`, the sum of a `G`-invariant `f` over `X`
is congruent modulo `pR` to its sum over the fixed points of `G`. -/
theorem orbit_sums_pGroup (f : X → R) (hf : ∀ (g : G) (x : X), f (g +ᵥ x) = f x) {p k : ℕ} (hp : p.Prime)
    (hG : Fintype.card G = p ^ k) [DecidablePred fun x : X => ∀ g : G, g +ᵥ x = x] :
    ∃ y : R, ∑ x, f x - ∑ x ∈ univ.filter (fun x : X => ∀ g : G, g +ᵥ x = x), f x = (p : R) * y := by
  have hsplit : ∑ x, f x - ∑ x ∈ univ.filter (fun x : X => ∀ g : G, g +ᵥ x = x), f x =
      ∑ x, (if ∀ g : G, g +ᵥ x = x then 0 else f x) := by
    rw [sub_eq_iff_eq_add, ← sum_filter_add_sum_filter_not univ (fun x : X => ∀ g : G, g +ᵥ x = x) f,
      add_comm, sum_ite, sum_const_zero, zero_add]
  rw [hsplit]
  refine sum_eq_mul_of_pGroup _ (fun g x => ?_) (fun x hx => by simp [hx]) hp hG
  have hiff : (∀ h : G, h +ᵥ (g +ᵥ x) = g +ᵥ x) ↔ ∀ h : G, h +ᵥ x = x := by
    constructor
    · intro H h'
      have e0 := H 0
      have e1 := H (-g)
      rw [neg_vadd_vadd] at e1
      calc h' +ᵥ x = h' +ᵥ (-g +ᵥ (g +ᵥ x)) := by rw [neg_vadd_vadd]
        _ = (h' + -g) +ᵥ (g +ᵥ x) := by rw [add_vadd]
        _ = g +ᵥ x := H _
        _ = x := e1.symm
    · intro H h'
      rw [vadd_vadd, H, H]
  simp only [hiff, hf]


end OrbitSums

/-! ## Lemma 3.3 -/

/-- **Lemma 3.3** (three cycles). Let `P = ∑_{k ≥ 1} c_k t^k` (`c_0 = 0`) with `P(-x) = 0`, and suppose `x c_1` and
`x^k c_k` for `k ≥ 4` lie in the ideal `(x^h)`. Then `P(-2x) ≡ -4 x^3 c_3` modulo `(x^h)`. -/
theorem three_cycles {R : Type*} [CommRing R] (P : Polynomial R) (x : R) (h : ℕ) (h0 : P.coeff 0 = 0)
    (hroot : P.eval (-x) = 0) (h1 : x * P.coeff 1 ∈ Ideal.span {x ^ h})
    (hk : ∀ k, 4 ≤ k → x ^ k * P.coeff k ∈ Ideal.span {x ^ h}) :
    P.eval (-2 * x) + 4 * x ^ 3 * P.coeff 3 ∈ Ideal.span {x ^ h} := by
  set I := Ideal.span {x ^ h}
  set n := P.natDegree + 5
  have hn : P.natDegree < n := by omega
  have e2 : P.eval (-2 * x) = ∑ k ∈ range n, P.coeff k * (-2 * x) ^ k := eval_eq_sum_range' hn _
  have e1 : P.eval (-x) = ∑ k ∈ range n, P.coeff k * (-x) ^ k := eval_eq_sum_range' hn _
  set g : ℕ → R := fun k => P.coeff k * ((-2 * x) ^ k - 4 * (-x) ^ k) +
    if k = 3 then 4 * x ^ 3 * P.coeff 3 else 0 with hgdef
  have h3 : (3 : ℕ) ∈ range n := by simp [n]
  have key : P.eval (-2 * x) + 4 * x ^ 3 * P.coeff 3 = 4 * P.eval (-x) + ∑ k ∈ range n, g k := by
    rw [e2, e1, hgdef, sum_add_distrib, sum_ite_eq' (range n) 3]
    simp only [h3, ↓reduceIte]
    rw [mul_sum, ← add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [key, hroot, mul_zero, zero_add]
  refine Ideal.sum_mem _ fun k _ => ?_
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk4
  · simp [g, h0]
  · have : g 1 = 2 * (x * P.coeff 1) := by simp only [g]; norm_num; ring
    rw [this]; exact I.mul_mem_left _ h1
  · have : g 2 = 0 := by simp only [g]; norm_num; ring
    rw [this]; exact I.zero_mem
  · have : g 3 = 0 := by simp only [g]; norm_num; ring
    rw [this]; exact I.zero_mem
  · have : g k = ((-2) ^ k - 4 * (-1) ^ k) * (x ^ k * P.coeff k) := by
      simp only [g, show k ≠ 3 by omega, ↓reduceIte, add_zero, mul_pow, neg_pow x]
      ring
    rw [this]; exact I.mul_mem_left _ (hk k hk4)


end AlonTarsiTwoP
