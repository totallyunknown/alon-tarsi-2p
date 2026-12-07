/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.ThreeCycleForm
import AlonTarsiTwoP.CycleCount

/-!
# Rotation-invariant routings with three cycles (towards Lemma 4.6)

For a circulant exponent matrix `M = M_m` the routings of `G_M` are counted modulo `p` by the routings commuting with
the simultaneous rotation of the two blocks. In the coordinates (position, class) of the arcs (`circGraph`,
`routArcEquiv`, `circuitPoly_circGraph`) the rotation is a translation of the position, and the commuting routings
are the skew products `skew π dfix` over the permutations `π` of the classes that exchange the two kinds of classes
(`skew_mem_transitionSystems_iff`, `aRout_three_modEq`).

* `aRout_three_modEq`: `a_3(M_m) ≡ #{π : Swaps π, c(skew π dfix) = 3} (mod p)`.
* `card_swaps_three`: these `π` are `piOf β τ` (`inl e ↦ inr (β e)`, `inr q ↦ inl (τ (β⁻¹ q))`), the cycles of
  `piOf β τ` are those of `τ` with sums `∑_{e ∈ D} (e + (β e).1)` (`sum_cycleSets_piOf`), so their number is
  `∑_β #{τ : c(τ) = 3, all cycle sums nonzero}`.
* `sum_equiv_colouring`: the `β` with a given colouring `κ = (·).1 ∘ β` number `∏_d m_d!` (`card_equiv_colouring`).
* `PsiPoly_eq_sum`: `Ψ(c) = ∑_κ G(κ) ∏_e c_{κ e}` with `G(κ) = #{τ : c(τ) = 3, ∑_{e∈D} (e + κ e) ≠ 0 on every cycle}`
  (`threeCount`), from `sum_numCycles_three` and `prod_fS_cycleSets`.
* `coefA_nonpure`: for `m` with `∑ m = p` and all `m_d < p`, `[K^{M_m}] A / p^3 ≡ 4 ∑_{κ with fibre counts m} G(κ)`;
  for the pure exponents `aeval_one_srcA` (`A(I) = [K^{pI}] A`) and `threeCount_const`.
-/

namespace AlonTarsiTwoP

open Finset MvPolynomial AlonTarsiOrders
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

/-! ## The two-block graph of a circulant exponent matrix -/

variable (p) in
/-- The classes of arcs of `G_M` for the circulant `M = M_m` under the rotation: `inl e` for the arcs
`v_b → u_{b+e}` and `inr ⟨d, s⟩` for the `s`-th of the parallel arcs `u_b → v_{b+d}`. -/
abbrev ArcCls (m : ZMod p → ℕ) := ZMod p ⊕ (Σ d : ZMod p, Fin (m d))

variable (p) in
/-- `G_{M_m}` with the arcs written as (position, class); `inl b = u_b`, `inr b = v_b`. -/
def circGraph (m : ZMod p → ℕ) : Multidigraph (ZMod p ⊕ ZMod p) (ZMod p × ArcCls p m) where
  tail x := Sum.elim (fun _ => Sum.inr x.1) (fun _ => Sum.inl x.1) x.2
  head x := Sum.elim (fun e => Sum.inl (x.1 + e)) (fun q => Sum.inr (x.1 + q.1)) x.2

lemma circExp_finZ_symm (m : ZMod p → ℕ) (b d : ZMod p) :
    m d = circExp p m (finZ.symm b) (finZ.symm (b + d)) := by
  show m d = m (finZ (finZ.symm (b + d)) - finZ (finZ.symm b))
  simp

/-- The arcs of `G_{M_m}` in (position, class) coordinates. -/
def routArcEquiv (m : ZMod p → ℕ) :
    ((Σ ij : Fin p × Fin p, Fin (circExp p m ij.1 ij.2)) ⊕ (Fin p × Fin p)) ≃ ZMod p × ArcCls p m where
  toFun
    | .inl x => (finZ x.1.1, .inr ⟨finZ x.1.2 - finZ x.1.1, x.2⟩)
    | .inr x => (finZ x.1, .inl (finZ x.2 - finZ x.1))
  invFun
    | (b, .inl e) => .inr (finZ.symm b, finZ.symm (b + e))
    | (b, .inr q) => .inl ⟨(finZ.symm b, finZ.symm (b + q.1)), Fin.cast (circExp_finZ_symm m b q.1) q.2⟩
  left_inv x := by
    rcases x with ⟨⟨i, j⟩, s⟩ | ⟨j, k⟩
    · simp only [Sum.inl.injEq]
      refine Sigma.ext (by simp) ?_
      refine (Fin.heq_ext_iff (by simp)).2 ?_
      rfl
    · simp
  right_inv x := by
    rcases x with ⟨b, e | ⟨d, s⟩⟩
    · simp
    · simp only [Prod.mk.injEq, Equiv.apply_symm_apply, true_and, Sum.inr.injEq]
      refine Sigma.ext (by simp) ?_
      refine (Fin.heq_ext_iff (by simp)).2 ?_
      rfl

lemma circuitPoly_circGraph (m : ZMod p → ℕ) :
    (circGraph p m).circuitPoly = (routingGraph (circExp p m)).circuitPoly := by
  refine Multidigraph.circuitPoly_congr (f := Sum.map finZ finZ) (Sum.map_injective.2 ⟨finZ.injective, finZ.injective⟩)
    (routArcEquiv m) ?_ ?_
  · rintro (⟨⟨i, j⟩, s⟩ | ⟨j, k⟩) <;> rfl
  · rintro (⟨⟨i, j⟩, s⟩ | ⟨j, k⟩)
    · show Sum.inr (finZ i + (finZ j - finZ i)) = Sum.inr (finZ j)
      congr 1; ring
    · show Sum.inl (finZ j + (finZ k - finZ j)) = Sum.inl (finZ k)
      congr 1; ring


/-! ## Rotation-invariant routings -/

variable (p) in
/-- The rotation of the arcs, `(b, q) ↦ (b + 1, q)`. -/
def rotArc (m : ZMod p → ℕ) : Equiv.Perm (ZMod p × ArcCls p m) :=
  Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)

lemma rotArc_pow (m : ZMod p → ℕ) (n : ℕ) (x : ZMod p × ArcCls p m) : (rotArc p m ^ n) x = (x.1 + n, x.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [rotArc, add_assoc]

variable (p) in
/-- The displacements of the classes: `e` for `inl e`, `d` for `inr ⟨d, s⟩`. -/
def dfix (m : ZMod p → ℕ) : ArcCls p m → ZMod p := Sum.elim id (fun q => q.1)

/-- `π` exchanges the two kinds of classes. -/
def Swaps {m : ZMod p → ℕ} (π : Equiv.Perm (ArcCls p m)) : Prop := ∀ x, (π x).isLeft = !x.isLeft

instance {m : ZMod p → ℕ} : DecidablePred (Swaps (p := p) (m := m)) := fun π => by
  unfold Swaps; infer_instance

/-- The skew products that are transition systems of `G'_m`. -/
lemma skew_mem_transitionSystems_iff (m : ZMod p → ℕ) (π : Equiv.Perm (ArcCls p m)) (d : ArcCls p m → ZMod p) :
    skew π d ∈ (circGraph p m).transitionSystems ↔ Swaps π ∧ d = dfix p m := by
  rw [Multidigraph.mem_transitionSystems]
  constructor
  · intro h
    have key : ∀ q, (π q).isLeft = !q.isLeft ∧ d q = dfix p m q := by
      intro q
      have hq := h (0, q)
      simp only [skew_apply, circGraph, zero_add] at hq
      rcases q with e | q <;> rcases hπ : π _ with e' | q' <;> simp_all [dfix]
    exact ⟨fun q => (key q).1, funext fun q => (key q).2⟩
  · rintro ⟨hs, rfl⟩ ⟨b, q⟩
    have hq := hs q
    simp only [skew_apply, circGraph]
    rcases q with e | q <;> rcases hπ : π _ with e' | q' <;> simp_all [dfix]

lemma skew_commute_rotArc (m : ZMod p → ℕ) (π : Equiv.Perm (ArcCls p m)) (d : ArcCls p m → ZMod p) :
    rotArc p m * skew π d = skew π d * rotArc p m := by
  ext x
  · simp [rotArc]; ring
  · simp [rotArc]

/-- Modulo `p`, `a_3(M_m)` counts the class permutations `π` exchanging the two kinds of classes whose skew product
has three cycles. -/
lemma aRout_three_modEq (m : ZMod p → ℕ) :
    ((aRout (circExp p m) 3 : ℤ) : ZMod p) =
      (#{π : Equiv.Perm (ArcCls p m) | Swaps π ∧ numCycles (skew π (dfix p m)) = 3} : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  have hinjV : Function.Injective (Sum.map (· + 1) (· + 1) : ZMod p ⊕ ZMod p → ZMod p ⊕ ZMod p) :=
    Sum.map_injective.2 ⟨add_left_injective 1, add_left_injective 1⟩
  have h := map_circuitPoly_eq_sum_commute (p := p) (circGraph p m) hinjV (rotArc p m)
    (fun x => by rcases x with ⟨b, e | q⟩ <;> rfl)
    (fun x => by rcases x with ⟨b, e | q⟩ <;> simp [circGraph, rotArc] <;> ring)
    (by ext x <;> simp [rotArc_pow])
  have hc := congrArg (fun P => P.coeff 3) h
  simp only [Polynomial.coeff_map, coeff_sum_X_pow, circuitPoly_circGraph] at hc
  rw [aRout]
  rw [eq_intCast] at hc
  rw [hc]
  simp only [eq_intCast, Int.cast_natCast]
  congr 1
  symm
  refine card_nbij (fun π => skew π (dfix p m)) ?_ ?_ ?_
  · intro π hπ
    rw [mem_coe, mem_filter] at hπ
    obtain ⟨hs, h3⟩ := hπ.2
    rw [mem_coe, mem_filter, mem_filter]
    exact ⟨⟨(skew_mem_transitionSystems_iff m π _).2 ⟨hs, rfl⟩, skew_commute_rotArc m π _⟩, h3⟩
  · intro π _ π' _ h
    ext q
    have := congrArg (fun T : Equiv.Perm (ZMod p × ArcCls p m) => (T (0, q)).2) h
    simpa using this
  · intro T hT
    rw [mem_coe, mem_filter, mem_filter] at hT
    obtain ⟨⟨hTS, hcomm⟩, h3⟩ := hT
    obtain ⟨π, d, rfl⟩ := exists_eq_skew T (fun b q => by
      have := congrArg (fun T' : Equiv.Perm (ZMod p × ArcCls p m) => T' (b, q)) hcomm
      exact this.symm)
    obtain ⟨hs, rfl⟩ := (skew_mem_transitionSystems_iff m π d).1 hTS
    exact ⟨π, by rw [mem_coe, mem_filter]; exact ⟨mem_univ _, hs, h3⟩, rfl⟩

/-! ## Class permutations and the permutations of the labels -/

/-- A skew product over `𝔽_p`, `p > 3`, has three cycles iff the base permutation has three cycles, all with nonzero
total displacement. -/
lemma numCycles_skew_eq_three_iff {Q : Type*} [Fintype Q] [DecidableEq Q] (hp3 : 3 < p) (π : Equiv.Perm Q)
    (d : Q → ZMod p) :
    numCycles (skew π d) = 3 ↔ numCycles π = 3 ∧ ∀ C ∈ cycleSets π, ∑ y ∈ C, d y ≠ 0 := by
  rw [numCycles_skew, numCycles_eq_card_cycleSets]
  constructor
  · intro h
    have hall : ∀ C ∈ cycleSets π, ∑ y ∈ C, d y ≠ 0 := by
      intro C hC h0
      have := single_le_sum (f := fun C => if ∑ y ∈ C, d y = 0 then p else 1) (fun _ _ => Nat.zero_le _) hC
      simp only [h0, ↓reduceIte] at this
      omega
    refine ⟨?_, hall⟩
    rw [sum_congr rfl fun C hC => ite_eq_right (hall C hC), sum_const, smul_eq_mul, mul_one] at h
    exact h
  · rintro ⟨h3, hall⟩
    rw [sum_congr rfl fun C hC => ite_eq_right (hall C hC), sum_const, smul_eq_mul, mul_one, h3]

section PiOf

variable {m : ZMod p → ℕ} (β : ZMod p ≃ (Σ d : ZMod p, Fin (m d))) (τ : Equiv.Perm (ZMod p))

omit [Fact p.Prime] in
/-- The class permutation `inl e ↦ inr (β e)`, `inr q ↦ inl (τ (β⁻¹ q))`. -/
def piOf : Equiv.Perm (ArcCls p m) where
  toFun := Sum.elim (fun e => Sum.inr (β e)) (fun q => Sum.inl (τ (β.symm q)))
  invFun := Sum.elim (fun e => Sum.inr (β (τ.symm e))) (fun q => Sum.inl (β.symm q))
  left_inv x := by rcases x with e | q <;> simp
  right_inv x := by rcases x with e | q <;> simp

omit [Fact p.Prime] in
@[simp] lemma piOf_inl (e : ZMod p) : piOf β τ (Sum.inl e) = Sum.inr (β e) := rfl
omit [Fact p.Prime] in
@[simp] lemma piOf_inr (q : Σ d : ZMod p, Fin (m d)) : piOf β τ (Sum.inr q) = Sum.inl (τ (β.symm q)) := rfl

omit [Fact p.Prime] in
lemma piOf_pow_inl (n : ℕ) (e : ZMod p) :
    (piOf β τ ^ (2 * n)) (Sum.inl e) = Sum.inl ((τ ^ n) e) ∧
      (piOf β τ ^ (2 * n + 1)) (Sum.inl e) = Sum.inr (β ((τ ^ n) e)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (piOf β τ ^ (2 * (n + 1))) (Sum.inl e) = Sum.inl ((τ ^ (n + 1)) e) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ', Equiv.Perm.mul_apply, ih.2, piOf_inr,
        Equiv.symm_apply_apply, pow_succ', Equiv.Perm.mul_apply]
    refine ⟨h1, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, h1, piOf_inl]

lemma sameCycle_piOf_inl (e e' : ZMod p) :
    (piOf β τ).SameCycle (Sum.inl e) (Sum.inl e') ↔ τ.SameCycle e e' := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [(piOf_pow_inl β τ k e).1, Sum.inl.injEq] at hn
      exact ⟨k, by rw [zpow_natCast, hn]⟩
    · rw [(piOf_pow_inl β τ k e).2] at hn
      exact absurd hn Sum.inr_ne_inl
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨(2 * n : ℕ), by rw [zpow_natCast, (piOf_pow_inl β τ n e).1, hn]⟩

lemma sameCycle_piOf_inr (e : ZMod p) (q : Σ d : ZMod p, Fin (m d)) :
    (piOf β τ).SameCycle (Sum.inl e) (Sum.inr q) ↔ τ.SameCycle e (β.symm q) := by
  have : Sum.inr q = piOf β τ (Sum.inl (β.symm q)) := by simp
  rw [this, Equiv.Perm.sameCycle_apply_right, sameCycle_piOf_inl]

/-- The cycle of `inl e` under `piOf β τ`: the cycle `D` of `e` under `τ`, followed by `β(D)`. -/
lemma cycleSet_piOf (e : ZMod p) :
    cycleSet (piOf β τ) (Sum.inl e) =
      (cycleSet τ e).map Function.Embedding.inl ∪ (cycleSet τ e).map (β.toEmbedding.trans Function.Embedding.inr) := by
  ext x
  rcases x with e' | q
  · simp [mem_cycleSet, sameCycle_piOf_inl]
  · simp only [mem_cycleSet, sameCycle_piOf_inr, mem_union, mem_map, Function.Embedding.inl_apply,
      reduceCtorEq, and_false, exists_false, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.inr_apply, Sum.inr.injEq, false_or]
    constructor
    · intro h; exact ⟨β.symm q, h, by simp⟩
    · rintro ⟨e'', h, rfl⟩; simpa using h

lemma sum_cycleSet_piOf (e : ZMod p) (d : ArcCls p m → ZMod p) :
    ∑ y ∈ cycleSet (piOf β τ) (Sum.inl e), d y =
      ∑ e' ∈ cycleSet τ e, (d (Sum.inl e') + d (Sum.inr (β e'))) := by
  rw [cycleSet_piOf, sum_union, sum_map, sum_map, ← sum_add_distrib]
  · rfl
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_map] at hx hx'
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hx'
    simp at h


lemma toLeft_cycleSet_piOf (e : ZMod p) : (cycleSet (piOf β τ) (Sum.inl e)).toLeft = cycleSet τ e := by
  ext e'
  simp [mem_cycleSet, sameCycle_piOf_inl]

lemma exists_cycleSet_piOf_eq (x : ArcCls p m) : ∃ e, cycleSet (piOf β τ) x = cycleSet (piOf β τ) (Sum.inl e) := by
  rcases x with e | q
  · exact ⟨e, rfl⟩
  · refine ⟨β.symm q, cycleSet_eq_iff.2 ?_⟩
    have : Sum.inr q = piOf β τ (Sum.inl (β.symm q)) := by simp
    rw [this]
    exact (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)).symm

/-- The cycles of `piOf β τ` correspond to the cycles of `τ`, with the sums of a displacement transported. -/
lemma sum_cycleSets_piOf {M : Type*} [AddCommMonoid M] (g : ZMod p → M) (d : ArcCls p m → ZMod p) :
    ∑ C ∈ cycleSets (piOf β τ), g (∑ y ∈ C, d y) =
      ∑ D ∈ cycleSets τ, g (∑ e ∈ D, (d (Sum.inl e) + d (Sum.inr (β e)))) := by
  refine sum_nbij (fun C => C.toLeft) ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨x, rfl⟩ := mem_cycleSets.1 (mem_coe.1 hC)
    obtain ⟨e, he⟩ := exists_cycleSet_piOf_eq β τ x
    rw [he, toLeft_cycleSet_piOf]
    exact cycleSet_mem_cycleSets τ e
  · intro C hC D hD h
    obtain ⟨x, rfl⟩ := mem_cycleSets.1 (mem_coe.1 hC)
    obtain ⟨y, rfl⟩ := mem_cycleSets.1 (mem_coe.1 hD)
    obtain ⟨e, he⟩ := exists_cycleSet_piOf_eq β τ x
    obtain ⟨e', he'⟩ := exists_cycleSet_piOf_eq β τ y
    simp only [he, he', toLeft_cycleSet_piOf] at h ⊢
    exact cycleSet_eq_iff.2 ((sameCycle_piOf_inl β τ e e').2 (cycleSet_eq_iff.1 h))
  · intro D hD
    obtain ⟨e, rfl⟩ := mem_cycleSets.1 (mem_coe.1 hD)
    exact ⟨_, mem_coe.2 (cycleSet_mem_cycleSets _ (Sum.inl e)), toLeft_cycleSet_piOf β τ e⟩
  · intro C hC
    obtain ⟨x, rfl⟩ := mem_cycleSets.1 hC
    obtain ⟨e, he⟩ := exists_cycleSet_piOf_eq β τ x
    rw [he, sum_cycleSet_piOf, toLeft_cycleSet_piOf]

lemma numCycles_piOf : numCycles (piOf β τ) = numCycles τ := by
  rw [numCycles_eq_card_cycleSets, numCycles_eq_card_cycleSets, card_eq_sum_ones, card_eq_sum_ones]
  exact sum_cycleSets_piOf β τ (fun _ => 1) (fun _ => 0)

lemma forall_cycleSets_piOf (d : ArcCls p m → ZMod p) :
    (∀ C ∈ cycleSets (piOf β τ), ∑ y ∈ C, d y ≠ 0) ↔
      ∀ D ∈ cycleSets τ, ∑ e ∈ D, (d (Sum.inl e) + d (Sum.inr (β e))) ≠ 0 := by
  have h := sum_cycleSets_piOf β τ (fun s => if s = 0 then 1 else 0) d
  constructor
  · intro hC
    have h0 : ∑ C ∈ cycleSets (piOf β τ), (if ∑ y ∈ C, d y = 0 then 1 else 0) = 0 :=
      sum_eq_zero fun C hc => ite_eq_right (hC C hc)
    rw [h0, eq_comm, sum_eq_zero_iff] at h
    intro D hD
    have := h D hD
    simpa using this
  · intro hD
    have h0 : ∑ D ∈ cycleSets τ, (if ∑ e ∈ D, (d (Sum.inl e) + d (Sum.inr (β e))) = 0 then 1 else 0) = 0 :=
      sum_eq_zero fun D hd => ite_eq_right (hD D hd)
    rw [h0, sum_eq_zero_iff] at h
    intro C hC
    have := h C hC
    simpa using this

end PiOf

/-- A class permutation exchanging the two kinds of classes is `piOf β τ`. -/
lemma exists_eq_piOf {m : ZMod p → ℕ} (hm : ∑ d, m d = p) (π : Equiv.Perm (ArcCls p m)) (hs : Swaps π) :
    ∃ β τ, π = piOf β τ := by
  have hr : ∀ e, (π (Sum.inl e)).isRight := fun e => by
    have := hs (Sum.inl e)
    rcases h : π (Sum.inl e) with a | b <;> simp_all
  have hl : ∀ q, (π (Sum.inr q)).isLeft := fun q => by
    have := hs (Sum.inr q)
    rcases h : π (Sum.inr q) with a | b <;> simp_all
  have hβinj : Function.Injective fun e => (π (Sum.inl e)).getRight (hr e) := by
    intro e e' h
    have h' : π (Sum.inl e) = π (Sum.inl e') := by
      rw [← Sum.inr_getRight (π (Sum.inl e)) (hr e), ← Sum.inr_getRight (π (Sum.inl e')) (hr e')]
      exact congrArg Sum.inr h
    exact Sum.inl_injective (π.injective h')
  have hcard : Fintype.card (ZMod p) = Fintype.card (Σ d : ZMod p, Fin (m d)) := by
    rw [ZMod.card, Fintype.card_sigma]; simp [hm]
  let β : ZMod p ≃ (Σ d : ZMod p, Fin (m d)) :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hβinj, hcard⟩)
  have hτinj : Function.Injective fun e => (π (Sum.inr (β e))).getLeft (hl (β e)) := by
    intro e e' h
    have h' : π (Sum.inr (β e)) = π (Sum.inr (β e')) := by
      rw [← Sum.inl_getLeft (π (Sum.inr (β e))) (hl _), ← Sum.inl_getLeft (π (Sum.inr (β e'))) (hl _)]
      exact congrArg Sum.inl h
    exact β.injective (Sum.inr_injective (π.injective h'))
  let τ : Equiv.Perm (ZMod p) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hτinj)
  refine ⟨β, τ, Equiv.ext fun x => ?_⟩
  rcases x with e | q
  · show π (Sum.inl e) = Sum.inr ((π (Sum.inl e)).getRight (hr e))
    rw [Sum.inr_getRight]
  · show π (Sum.inr q) = Sum.inl ((π (Sum.inr (β (β.symm q)))).getLeft (hl _))
    rw [Sum.inl_getLeft]
    simp

/-- The count of the class permutations with three lifted cycles, as a sum over `β`. -/
lemma card_swaps_three {m : ZMod p → ℕ} (hm : ∑ d, m d = p) (hp3 : 3 < p) :
    #{π : Equiv.Perm (ArcCls p m) | Swaps π ∧ numCycles (skew π (dfix p m)) = 3} =
      ∑ β : ZMod p ≃ (Σ d : ZMod p, Fin (m d)),
        #{τ : Equiv.Perm (ZMod p) | numCycles τ = 3 ∧ ∀ D ∈ cycleSets τ, ∑ e ∈ D, (e + (β e).1) ≠ 0} := by
  have hset : ∀ π : Equiv.Perm (ArcCls p m), (Swaps π ∧ numCycles (skew π (dfix p m)) = 3) ↔
      (Swaps π ∧ numCycles π = 3 ∧ ∀ C ∈ cycleSets π, ∑ y ∈ C, dfix p m y ≠ 0) := fun π => by
    rw [numCycles_skew_eq_three_iff hp3]
  rw [filter_congr fun π _ => hset π]
  have hsum : ∑ β : ZMod p ≃ (Σ d : ZMod p, Fin (m d)),
      #{τ : Equiv.Perm (ZMod p) | numCycles τ = 3 ∧ ∀ D ∈ cycleSets τ, ∑ e ∈ D, (e + (β e).1) ≠ 0} =
      #{x : (ZMod p ≃ (Σ d : ZMod p, Fin (m d))) × Equiv.Perm (ZMod p) |
        numCycles x.2 = 3 ∧ ∀ D ∈ cycleSets x.2, ∑ e ∈ D, (e + (x.1 e).1) ≠ 0} := by
    simp only [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  rw [hsum]
  symm
  refine card_nbij (fun x => piOf x.1 x.2) ?_ ?_ ?_
  · rintro ⟨β, τ⟩ hx
    rw [mem_coe, mem_filter] at hx
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, fun x => by rcases x with e | q <;> rfl, ?_, ?_⟩
    · rw [numCycles_piOf]; exact hx.2.1
    · rw [forall_cycleSets_piOf]; exact hx.2.2
  · rintro ⟨β, τ⟩ _ ⟨β', τ'⟩ _ h
    have hβ : β = β' := Equiv.ext fun e => by
      have := congrArg (fun π : Equiv.Perm (ArcCls p m) => π (Sum.inl e)) h
      simpa using this
    subst hβ
    have hτ : τ = τ' := Equiv.ext fun e => by
      have := congrArg (fun π : Equiv.Perm (ArcCls p m) => π (Sum.inr (β e))) h
      simpa using this
    rw [hτ]
  · intro π hπ
    rw [mem_coe, mem_filter] at hπ
    obtain ⟨-, hs, h3, hC⟩ := hπ
    obtain ⟨β, τ, rfl⟩ := exists_eq_piOf hm π hs
    refine ⟨(β, τ), ?_, rfl⟩
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [← numCycles_piOf β τ]; exact h3
    · exact (forall_cycleSets_piOf β τ (dfix p m)).1 hC

/-! ## Counting the bijections with a given colouring -/

/-- The number of bijections between two finite types. -/
lemma card_equiv_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    Fintype.card (α ≃ β) = if Fintype.card α = Fintype.card β then (Fintype.card α)! else 0 := by
  split_ifs with h
  · exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun e => h (Fintype.card_congr e)⟩

/-- Bijections over a common base are families of bijections between the fibres. -/
def equivOverEquiv {A B C : Type*} (f : A → C) (g : B → C) :
    {β : A ≃ B // ∀ a, g (β a) = f a} ≃ ∀ c, ({a // f a = c} ≃ {b // g b = c}) where
  toFun β c := β.1.subtypeEquiv (fun a => by rw [β.2 a])
  invFun σ := ⟨Equiv.ofFiberEquiv σ, Equiv.ofFiberEquiv_map σ⟩
  left_inv β := by
    apply Subtype.ext
    ext a
    rfl
  right_inv σ := by
    funext c
    ext ⟨a, ha⟩
    subst ha
    rfl

omit [Fact p.Prime] in
lemma card_fiber_sigma_fst [NeZero p] (m : ZMod p → ℕ) (d : ZMod p) :
    Fintype.card {b : Σ d : ZMod p, Fin (m d) // b.1 = d} = m d := by
  rw [Fintype.card_subtype]
  rw [show (univ.filter fun b : Σ d : ZMod p, Fin (m d) => b.1 = d) =
    (univ : Finset (Fin (m d))).map ⟨fun s => ⟨d, s⟩, fun s t h => by simpa using h⟩ by
      ext ⟨d', s⟩
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro rfl; exact ⟨s, rfl⟩
      · rintro ⟨t, h⟩; exact (congrArg Sigma.fst h).symm]
  simp

/-- The bijections `β : 𝔽_p ≃ Σ_d Fin (m d)` with colouring `d ∘ β = κ`. -/
lemma card_equiv_colouring (m : ZMod p → ℕ) (κ : ZMod p → ZMod p) :
    #{β : ZMod p ≃ (Σ d : ZMod p, Fin (m d)) | ∀ e, (β e).1 = κ e} =
      ∏ d, (if #{e | κ e = d} = m d then (m d)! else 0) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (equivOverEquiv κ (fun b : Σ d : ZMod p, Fin (m d) => b.1)),
    Fintype.card_pi]
  refine prod_congr rfl fun d _ => ?_
  rw [card_equiv_eq, card_fiber_sigma_fst, Fintype.card_subtype]
  split_ifs with h
  · rw [h]
  · rfl

/-- Summing a function of the colouring over the bijections `β`. -/
lemma sum_equiv_colouring {R : Type*} [CommRing R] (m : ZMod p → ℕ) (G : (ZMod p → ZMod p) → R) :
    ∑ β : ZMod p ≃ (Σ d : ZMod p, Fin (m d)), G (fun e => (β e).1) =
      ((∏ d, (m d)! : ℕ) : R) * ∑ κ ∈ univ.filter (fun κ : ZMod p → ZMod p => ∀ d, #{e | κ e = d} = m d), G κ := by
  rw [← sum_fiberwise (s := univ) (g := fun β : ZMod p ≃ (Σ d : ZMod p, Fin (m d)) => fun e => (β e).1)]
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun κ _ => ?_
  rw [sum_congr rfl fun β hβ => by rw [(mem_filter.1 hβ).2], sum_const, nsmul_eq_mul]
  have hc : #{β : ZMod p ≃ (Σ d : ZMod p, Fin (m d)) | (fun e => (β e).1) = κ} =
      #{β : ZMod p ≃ (Σ d : ZMod p, Fin (m d)) | ∀ e, (β e).1 = κ e} := by
    congr 1; ext β; simp [funext_iff]
  rw [hc, card_equiv_colouring]
  split_ifs with h
  · rw [prod_congr rfl fun d _ => ite_eq_left (h d)]
  · push Not at h
    obtain ⟨d, hd⟩ := h
    rw [prod_eq_zero (mem_univ d) (ite_eq_right hd), Nat.cast_zero, zero_mul]


/-! ## `Ψ` as a sum over colourings -/

lemma omegaPoly_pow_eq_sum {F : Type*} [Fintype F] [DecidableEq F] :
    omegaPoly p ^ Fintype.card F = ∑ z : F → ZMod p, ∏ w, (X (z w) : CRing p) := by
  rw [omegaPoly, ← Fintype.prod_sum (fun (_ : F) (d : ZMod p) => (X d : CRing p)), prod_const, card_univ]

lemma coeff_cGen_pow_eq_sum {F : Type*} [Fintype F] [DecidableEq F] (s : ZMod p) :
    (cGen p ^ Fintype.card F).coeff s =
      ∑ z : F → ZMod p, if ∑ w, z w = s then ∏ w, (X (z w) : CRing p) else 0 := by
  have h : cGen p ^ Fintype.card F = ∑ z : F → ZMod p,
      AddMonoidAlgebra.single (∑ w, z w) (∏ w, (X (z w) : CRing p)) := by
    rw [cGen, ← card_univ (α := F), ← prod_const, Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [AddMonoidAlgebra.prod_single]
  rw [h, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- `f_c(S) = ∑_{colourings z of S} [∑_{i ∈ S} (i + z_i) ≠ 0] ∏_i c_{z_i}`, for any enumeration `ι : F → S`. -/
lemma fS_eq_sum {F : Type*} [Fintype F] [DecidableEq F] (S : Finset (ZMod p)) (ι : F → ZMod p)
    (hι : Function.Injective ι) (hS : univ.image ι = S) :
    fS p S = ∑ z : F → ZMod p, if ∑ w, (ι w + z w) ≠ 0 then ∏ w, (X (z w) : CRing p) else 0 := by
  have hcard : S.card = Fintype.card F := by rw [← hS, card_image_of_injective _ hι, card_univ]
  have hsum : ∑ i ∈ S, i = ∑ w, ι w := by rw [← hS, sum_image fun a _ b _ h => hι h]
  rw [fS, hcard, omegaPoly_pow_eq_sum, coeff_cGen_pow_eq_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [hsum, sum_add_distrib]
  by_cases h : ∑ w, z w = -∑ w, ι w
  · rw [ite_eq_left h, ite_eq_right (by rw [h]; simp), sub_self]
  · rw [ite_eq_right h, ite_eq_left (fun h' => h (by linear_combination h')), sub_zero]

/-- The product of `f_c` over the cycles of `τ`, as a sum over the colourings `κ` of `𝔽_p`. -/
lemma prod_fS_cycleSets (τ : Equiv.Perm (ZMod p)) :
    ∏ D ∈ cycleSets τ, fS p D = ∑ κ : ZMod p → ZMod p,
      if ∀ D ∈ cycleSets τ, ∑ e ∈ D, (e + κ e) ≠ 0 then ∏ e, (X (κ e) : CRing p) else 0 := by
  classical
  set G : ∀ i : Finset (ZMod p), ({w // cycleSet τ w = i} → ZMod p) → CRing p := fun i z =>
    if (i ∈ cycleSets τ → ∑ w, (w.1 + z w) ≠ 0) then ∏ w, (X (z w) : CRing p) else 0 with hG
  have hfib : ∀ i ∈ cycleSets τ, ∀ w, cycleSet τ w = i ↔ w ∈ i := by
    intro i hi w
    obtain ⟨x, rfl⟩ := mem_cycleSets.1 hi
    rw [mem_cycleSet, cycleSet_eq_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have h := sum_prod_fiber (cycleSet τ) G
  -- the right side
  have hR : ∏ i, ∑ z, G i z = ∏ D ∈ cycleSets τ, fS p D := by
    rw [← prod_subset (subset_univ (cycleSets τ))]
    · refine prod_congr rfl fun i hi => ?_
      rw [fS_eq_sum i (fun w : {w // cycleSet τ w = i} => w.1) Subtype.val_injective]
      · refine sum_congr rfl fun z _ => ?_
        simp only [hG, hi, true_implies]
      · ext x; simp [hfib i hi x]
    · intro i _ hi
      have hempty : IsEmpty {w // cycleSet τ w = i} :=
        ⟨fun w => hi (w.2 ▸ cycleSet_mem_cycleSets τ w.1)⟩
      rw [Fintype.sum_unique]
      simp [hG, hi]
  rw [← hR, ← h]
  refine sum_congr rfl fun κ _ => ?_
  have hsub : ∀ i ∈ cycleSets τ, ∑ w : {w // cycleSet τ w = i}, (w.1 + κ w.1) = ∑ e ∈ i, (e + κ e) := by
    intro i hi
    exact (sum_subtype i (fun x => (hfib i hi x).symm) (fun e => e + κ e)).symm
  by_cases hall : ∀ D ∈ cycleSets τ, ∑ e ∈ D, (e + κ e) ≠ 0
  · rw [ite_eq_left hall]
    have : ∀ i, G i (fun w => κ w.1) = ∏ w : {w // cycleSet τ w = i}, (X (κ w.1) : CRing p) := by
      intro i
      simp only [hG]
      rw [ite_eq_left]
      intro hi
      rw [hsub i hi]
      exact hall i hi
    rw [Fintype.prod_congr _ _ this]
    exact Fintype.prod_fiberwise (cycleSet τ) (fun e => (X (κ e) : CRing p))
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨D, hD, h0⟩ := hall
    refine prod_eq_zero (mem_univ D) ?_
    simp only [hG]
    rw [ite_eq_right]
    intro h'
    exact h' hD (by rw [hsub D hD, h0])

/-! ## The coefficients of `h` and `Ψ` -/

variable (p) in
/-- `G(κ)`: the permutations of `𝔽_p` with three cycles `D`, all with `∑_{e ∈ D} (e + κ e) ≠ 0`. -/
noncomputable def threeCount (κ : ZMod p → ZMod p) : ℕ :=
  #{τ : Equiv.Perm (ZMod p) | numCycles τ = 3 ∧ ∀ D ∈ cycleSets τ, ∑ e ∈ D, (e + κ e) ≠ 0}

/-- `Ψ(c) = ∑_κ G(κ) ∏_e c_{κ e}`. -/
lemma PsiPoly_eq_sum (hp5 : 5 ≤ p) :
    PsiPoly p = ∑ κ : ZMod p → ZMod p, (threeCount p κ : CRing p) * ∏ e, (X (κ e) : CRing p) := by
  have hp := (Fact.out : p.Prime)
  have hb := sum_numCycles_three (β := ZMod p) (R := CRing p) (fS p)
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 6 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    have h2 : p ∣ 2 * 3 := h'
    rcases (Nat.Prime.dvd_mul hp).1 h2 with h2 | h2 <;> have := Nat.le_of_dvd (by norm_num) h2 <;> omega
  have hPsi : PsiPoly p = ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (ZMod p) => numCycles τ = 3),
      ∏ D ∈ cycleSets τ, fS p D := by
    rw [PsiPoly]
    have e1 : ∀ part : ZMod p → Fin 3, ∏ j : Fin 3, C (((#{x | part x = j} - 1)! : ℕ) : ZMod p) * fS p {x | part x = j} =
        ∏ j : Fin 3, (((#{x | part x = j} - 1)! : ℕ) : CRing p) * fS p {x | part x = j} := fun part => by
      simp only [map_natCast]
    simp only [e1]
    rw [← hb, ← mul_assoc, show (C (6 : ZMod p)⁻¹ : CRing p) * 6 = 1 by
      rw [show (6 : CRing p) = C 6 from (map_ofNat C 6).symm, ← map_mul, inv_mul_cancel₀ h6, map_one], one_mul]
  rw [hPsi]
  simp_rw [prod_fS_cycleSets]
  rw [sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, threeCount]


/-- The fibre counts of a colouring as an exponent vector. -/
noncomputable def fvec (κ : ZMod p → ZMod p) : ZMod p →₀ ℕ := ∑ e, Finsupp.single (κ e) 1

lemma fvec_apply (κ : ZMod p → ZMod p) (d : ZMod p) : fvec κ d = #{e | κ e = d} := by
  rw [fvec, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, sum_boole, Nat.cast_id]

lemma prod_X_eq_monomial (κ : ZMod p → ZMod p) : ∏ e, (X (κ e) : CRing p) = monomial (fvec κ) 1 := by
  rw [fvec, monomial_sum_one]
  rfl

lemma coeff_PsiPoly (hp5 : 5 ≤ p) (n : ZMod p →₀ ℕ) :
    (PsiPoly p).coeff n = ∑ κ : ZMod p → ZMod p, if fvec κ = n then (threeCount p κ : ZMod p) else 0 := by
  rw [PsiPoly_eq_sum hp5, coeff_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [prod_X_eq_monomial, ← map_natCast C, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp

lemma coeff_hForm (n : ZMod p →₀ ℕ) :
    (hForm p).coeff n = if ∑ d, n d = p then
      ((((srcA p).coeff (expK (circExp p (fun d => n d)))) / (p : ℤ) ^ 3 : ℤ) : ZMod p) else 0 := by
  rw [hForm, frobRoot, coeff_sum]
  simp only [coeff_C_mul, coeff_monomial]
  split_ifs with h
  · rw [sum_eq_single (fun d => n d)]
    · rw [ite_eq_left (by ext d; rfl), mul_one]
    · intro m _ hm
      rw [ite_eq_right (fun h' => hm (by rw [← h']; rfl)), mul_zero]
    · intro hn
      exact absurd ((mem_circExps_iff _).2 h) hn
  · refine sum_eq_zero fun m hm => ?_
    rw [ite_eq_right, mul_zero]
    intro h'
    apply h
    rw [← h']
    simpa using circExps_sum hm

lemma coeff_omegaPoly_pow (n : ZMod p →₀ ℕ) :
    (omegaPoly p ^ p).coeff n = ∑ d : ZMod p, if Finsupp.single d p = n then 1 else 0 := by
  rw [omegaPoly, sum_pow_char, coeff_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [X_pow_eq_monomial, coeff_monomial]

/-- `M! = ∏_{i,j} M_{ij}! = (∏_d m_d!)^p` for the circulant `M = M_m`. -/
lemma factM_circExp (m : ZMod p → ℕ) : factM (circExp p m) = (∏ d, (m d)!) ^ p := by
  have h : ∀ i : Fin p, ∏ j, (circExp p m i j)! = ∏ d, (m d)! := fun i =>
    Fintype.prod_equiv (finZ.trans (Equiv.subRight (finZ i))) _ _ (fun j => rfl)
  rw [factM, prod_congr rfl fun i _ => h i, prod_const, card_univ, Fintype.card_fin]


/-- **Non-pure coefficients of `h`**: for `m` with `∑ m = p` and all `m_d < p`,
`[K^{M_m}] A / p^3 ≡ 4 ∑_{κ with fibre counts m} G(κ) (mod p)`. -/
lemma coefA_nonpure (hp5 : 5 ≤ p) (m : ZMod p → ℕ) (hm : ∑ d, m d = p) (hlt : ∀ d, m d < p) :
    ((((srcA p).coeff (expK (circExp p m))) / (p : ℤ) ^ 3 : ℤ) : ZMod p) =
      4 * ∑ κ ∈ univ.filter (fun κ : ZMod p → ZMod p => ∀ d, #{e | κ e = d} = m d),
        (threeCount p κ : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hdvd, -, hcong⟩ := routings hp hp5 (circExp p m)
  obtain ⟨a', ha'⟩ := srcA_coeffDvd hp hp5 (expK (circExp p m))
  set b := aRout (circExp p m) 3 / factM (circExp p m) with hbdef
  have hp0 : ((p : ℤ) ^ 3) ≠ 0 := by positivity
  -- `a / p^3 ≡ 4 b (mod p)`
  have hab : ((((srcA p).coeff (expK (circExp p m))) / (p : ℤ) ^ 3 : ℤ) : ZMod p) = 4 * (b : ZMod p) := by
    rw [ha', Int.mul_ediv_cancel_left _ hp0]
    rw [ha', Int.modEq_iff_dvd] at hcong
    have h1 : (p : ℤ) ^ 3 * (p : ℤ) ∣ (p : ℤ) ^ 3 * (4 * b - a') := by
      rw [← pow_succ]; convert hcong using 1; ring
    have h2 := (mul_dvd_mul_iff_left hp0).1 h1
    have h3 : ((4 * b - a' : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h2
    push_cast at h3
    linear_combination -h3
  rw [hab]
  congr 1
  -- `b ≡ ∑ G(κ)`
  have hfb : (factM (circExp p m) : ℤ) * b = aRout (circExp p m) 3 := Int.mul_ediv_cancel' (hdvd 3)
  have hcast := congrArg (fun z : ℤ => (z : ZMod p)) hfb
  simp only [Int.cast_mul, Int.cast_natCast] at hcast
  rw [aRout_three_modEq, card_swaps_three hm (by omega), Nat.cast_sum] at hcast
  have hsum := sum_equiv_colouring (R := ZMod p) m (fun κ => (threeCount p κ : ZMod p))
  simp only [threeCount] at hsum
  rw [hsum, factM_circExp, Nat.cast_pow, ZMod.pow_card] at hcast
  have hne : ((∏ d, (m d)! : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_prod]
    refine prod_ne_zero_iff.2 fun d _ => ?_
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    exact Nat.not_le.2 (hlt d)
  exact mul_left_cancel₀ hne (hcast.trans (by simp only [threeCount]))


omit [Fact p.Prime] in
/-- The transition systems of `G_M` exist only for balanced `M`. -/
lemma transitionSystems_routingGraph_eq_empty (M : Fin p → Fin p → ℕ)
    (hb : ¬ ((∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p)) : (routingGraph M).transitionSystems = ∅ := by
  obtain ⟨h1, h2, h3, h4⟩ := deg_routing M
  rw [eq_empty_iff_forall_notMem]
  intro T hT
  apply hb
  have hdeg := card_head_eq_card_tail_of_mem (routingGraph M) hT
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have e1 := congrArg (Nat.cast : ℕ → ℚ) (hdeg (Sum.inl i))
    rw [h3, h1] at e1
    exact_mod_cast e1.symm
  · have e1 := congrArg (Nat.cast : ℕ → ℚ) (hdeg (Sum.inr j))
    rw [h4, h2] at e1
    exact_mod_cast e1

omit [Fact p.Prime] in
/-- `[K^M] A = 0` unless all row and column sums of `M` are `p`. -/
lemma srcA_coeff_eq_zero_of_not_balanced (M : Fin p → Fin p → ℕ)
    (hb : ¬ ((∀ i, ∑ j, M i j = p) ∧ ∀ j, ∑ i, M i j = p)) : (srcA p).coeff (expK M) = 0 := by
  have h := circuitPoly_routingGraph_eval M (2 * p)
  rw [Multidigraph.circuitPoly, transitionSystems_routingGraph_eq_empty M hb, sum_empty,
    Polynomial.eval_zero] at h
  have hf : (factM M : ℤ) ≠ 0 := by
    rw [factM]; push_cast
    exact prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => by positivity
  have h' : (-1 : ℤ) ^ (p ^ 2) * (factM M : ℤ) * (srcA p).coeff (expK M) = 0 := by
    rw [srcA]; linarith
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact absurd h0 (mul_ne_zero (pow_ne_zero _ (by norm_num)) hf)
  · exact h0

omit [Fact p.Prime] in
/-- `A(I) = [K^{pI}] A`. -/
lemma aeval_one_srcA :
    aeval (fun ij : Fin p × Fin p => if ij.1 = ij.2 then (1 : ℤ) else 0) (srcA p) =
      (srcA p).coeff (expK (fun i j => if i = j then p else 0)) := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [sum_eq_single (expK (fun i j => if i = j then p else 0))]
  · rw [prod_eq_one, mul_one]
    intro ij _
    by_cases h : ij.1 = ij.2
    · simp [h]
    · simp [h, expK]
  · intro n hn hne
    by_cases hoff : ∃ ij : Fin p × Fin p, ij.1 ≠ ij.2 ∧ n ij ≠ 0
    · obtain ⟨ij, hij, hn0⟩ := hoff
      rw [prod_eq_zero (mem_univ ij) (by simp [hij, zero_pow hn0]), mul_zero]
    · push Not at hoff
      have hnM : n = expK (fun i j => n (i, j)) := by ext ij; rfl
      rw [hnM, srcA_coeff_eq_zero_of_not_balanced, zero_mul]
      rintro ⟨hrow, -⟩
      apply hne
      rw [hnM]
      congr 1
      funext i j
      have hi := hrow i
      rw [sum_eq_single i (fun j _ hj => hoff (i, j) (Ne.symm hj))] at hi
      · by_cases h : i = j
        · subst h; simp [hi]
        · simp [h, hoff (i, j) h]
      · simp
  · intro h
    rw [notMem_support_iff.1 h, zero_mul]


/-- `G(const d) = G(const 0)`: translate the permutations by `d`. -/
lemma threeCount_const (d : ZMod p) : threeCount p (fun _ => d) = threeCount p (fun _ => 0) := by
  rw [threeCount, threeCount]
  refine card_bij (fun τ _ => (Equiv.addRight d).permCongr τ) ?_ (fun τ _ τ' _ h => ?_) ?_
  · intro τ hτ
    rw [mem_filter] at hτ ⊢
    refine ⟨mem_univ _, by rw [numCycles_permCongr]; exact hτ.2.1, ?_⟩
    rw [cycleSets_permCongr]
    intro D' hD'
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hD'
    rw [sum_map]
    simpa using hτ.2.2 D hD
  · exact (Equiv.permCongr (Equiv.addRight d)).injective h
  · intro τ' hτ'
    refine ⟨(Equiv.addRight d).symm.permCongr τ', ?_, by ext x; simp⟩
    rw [mem_filter] at hτ' ⊢
    refine ⟨mem_univ _, by rw [numCycles_permCongr]; exact hτ'.2.1, ?_⟩
    intro D hD
    have hD' : D.map (Equiv.addRight d).toEmbedding ∈ cycleSets τ' := by
      have : τ' = (Equiv.addRight d).permCongr ((Equiv.addRight d).symm.permCongr τ') := by ext x; simp
      rw [this, cycleSets_permCongr]
      exact mem_image_of_mem _ hD
    have := hτ'.2.2 _ hD'
    rw [sum_map] at this
    simpa using this

end AlonTarsiTwoP
