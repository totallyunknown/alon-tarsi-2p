/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.PureTraces
import AlonTarsiTwoP.ThreeCycleCount
import AlonTarsiTwoP.Inversion
import AlonTarsiTwoP.SingleTraceCount
import AlonTarsiOrders.BEST

/-!
# The recursion for the pure traces (Proposition 3.5)

`pure_recursion`: for every prime `p ≥ 5` and `m ≥ 0`, `R_m ≡ (-1)^m ((1 - m) d - m R_1) (mod p^3)` with
`R_m = Tr_E(N^m)` and `d = dim E`.

Work with `Γ_{p,m}`, `m = n + 1`, with vertex labels in `ZMod p` (`gZ`, `Jpm_eq_gZ`). The group `G = (ZMod p)^m` rotates
the blocks (`gmove`) and acts on the routings (`TS`) by conjugation.

* Stabilisers. A rotation commuting with a routing and trivial on two adjacent blocks is trivial
  (`eq_zero_of_commute`); hence stabilisers have at most `p^2` elements (`card_stabSet_le_sq`), and at most `p` if the
  routing has fewer than `p` cycles (`sameCycle_of_lt`, `card_stabSet_le`: every rotation maps each arc into its own
  cycle, and the rotation amounts along one cycle form a cyclic group). Orbit counting (`pow_dvd_card_filter`) gives
  `p^{m-2} ∣ a_{m,k}` and `p^{m-1} ∣ a_{m,k}` for `k < p` (`pow_dvd_coeff`, `pow_dvd_coeff_of_lt`), and
  `(p - 1) a_{m,3} ≡ ∑_{u ≠ 0} #Fix(u)_3 (mod p^m)` (`fix_count`).
* `a_{m,1}`: BEST theorem, matrix-tree theorem and the Weinstein-Aronszajn identity give `p^{mp-m-1} ∣ a_{m,1}`
  (`pow_dvd_coeff_one`); `J_{p,m}(-p) = 0` (`Jpm_eval_neg_p`). With Lemma 3.3 (`three_cycles`) and (3.1) this gives
  `R_m = p^2 r_m`, `r_m ≡ (-1)^m 4 α_m` with `a_{m,3} = p^{m-1} α_m` (`R_succ`).
* Fixed routings. For `u` with values `0, 1` (zeros not adjacent, `uz`), coordinates (position, class) turn the
  rotation into a shift (`coord`), and the fixed routings with three cycles are the skew products over the valid pairs
  `(π, d)` (`card_fix_eq`). Scaling the blocks by units (`smove`, `card_fix_smul`) reduces every `u` to this form. For
  `u` with zero coordinates `p^m` divides the count (`pow_dvd_card_valid`: the free displacements, `card_disp`, and a
  free action of the gauge group, `gauge`); two adjacent zeros admit no fixed routing.
* All coordinates nonzero. The block permutations are the gauge transforms of the canonical ones (`piC`, `gpi`,
  `card_BS_three`), so the count is `Ω` (`OmegaN`), and `6 Ω` is a sum over the size vectors of the convolution powers
  of the two-valued affine counts `N_k` (`six_OmegaN`, `Npow_formula`): `6 Ω = p^{m-1} X` with
  `X ≡ (-1)^{m-1} ∑_k w_k (2 m u_k - (v_k - u_k)) (mod p)` (`omega_mod`).
* Assembly: `6 α_m ≡ 2 m Y - B` with `Y = ∑ w_k u_k`, `B = ∑ w_k (v_k - u_k) ≡ -S` (`Bz_eq`); for `m = 1`, `Ω = F_3`
  (`omegaN_zero`, `six_F3`) and `R_1 ≡ -4 p^2 F_3` (`Rtr_one_modEq_F3`); `d ≡ p^2 W_p`, `W_p ≡ 2S/3`. The dependence on
  `m` is linear, which is the recursion.
-/

namespace AlonTarsiTwoP
namespace PureRec

open Finset AlonTarsiOrders
open scoped Nat
open Fin.NatCast

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

variable (p n) in
/-- The arcs `(i, x, y) : (i, x) → (i + 1, y)` of `Γ_{p,n+1}` with labels in `ZMod p`. -/
abbrev Arc := Fin (n + 1) × ZMod p × ZMod p

variable (p n) in
/-- `Γ_{p,n+1}` with vertex labels in `ZMod p`. -/
def gZ : Multidigraph (Fin (n + 1) × ZMod p) (Arc p n) where
  tail e := (e.1, e.2.1)
  head e := (e.1 + 1, e.2.2)

lemma Jpm_eq_gZ : Jpm p (n + 1) = (gZ p n).circuitPoly := by
  rw [Jpm]
  refine (Multidigraph.circuitPoly_congr (f := Prod.map id finZ)
    (Prod.map_injective.2 ⟨Function.injective_id, finZ.injective⟩)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr finZ finZ)) ?_ ?_).symm
  · intro e; rfl
  · intro e
    simp [gZ, gammaGraph]

/-- The block rotation by `g`: `(i, x, y) ↦ (i, x + g_i, y + g_{i+1})`. -/
def gmove (g : Fin (n + 1) → ZMod p) : Equiv.Perm (Arc p n) where
  toFun e := (e.1, e.2.1 + g e.1, e.2.2 + g (e.1 + 1))
  invFun e := (e.1, e.2.1 - g e.1, e.2.2 - g (e.1 + 1))
  left_inv e := by simp
  right_inv e := by simp

@[simp] lemma gmove_apply (g : Fin (n + 1) → ZMod p) (e : Arc p n) :
    gmove g e = (e.1, e.2.1 + g e.1, e.2.2 + g (e.1 + 1)) := rfl

lemma gmove_add (g h : Fin (n + 1) → ZMod p) : gmove (g + h) = gmove g * gmove h := by
  ext e <;> simp [add_assoc, add_comm (h _)]

lemma gmove_zero : gmove (0 : Fin (n + 1) → ZMod p) = 1 := by
  ext e <;> simp

lemma gmove_neg (g : Fin (n + 1) → ZMod p) : gmove (-g) = (gmove g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gmove_add, neg_add_cancel, gmove_zero]

lemma gmove_nsmul (g : Fin (n + 1) → ZMod p) (k : ℕ) : gmove (k • g) = gmove g ^ k := by
  induction k with
  | zero => simp [gmove_zero]
  | succ k ih => rw [succ_nsmul, gmove_add, ih, pow_succ]

lemma conj_mem_transitionSystems (g : Fin (n + 1) → ZMod p) {T : Equiv.Perm (Arc p n)}
    (hT : T ∈ (gZ p n).transitionSystems) : gmove g * T * (gmove g)⁻¹ ∈ (gZ p n).transitionSystems := by
  rw [Multidigraph.mem_transitionSystems] at hT ⊢
  intro e
  have := hT ((gmove g)⁻¹ e)
  simp only [gZ, Prod.mk.injEq] at this ⊢
  rw [← gmove_neg] at this ⊢
  simp only [Equiv.Perm.mul_apply, gmove_apply, Pi.neg_apply] at this ⊢
  refine ⟨this.1, ?_⟩
  rw [this.1, this.2]; ring

/-- **Claim A.** A rotation commuting with a routing and trivial on two adjacent blocks is trivial. -/
lemma eq_zero_of_commute {T : Equiv.Perm (Arc p n)} (hT : T ∈ (gZ p n).transitionSystems)
    {g : Fin (n + 1) → ZMod p} (hc : gmove g * T = T * gmove g) (i : Fin (n + 1)) (hi : g i = 0)
    (hi1 : g (i + 1) = 0) : g = 0 := by
  rw [Multidigraph.mem_transitionSystems] at hT
  have hblk : ∀ e, (T e).1 = e.1 + 1 := fun e => by
    have := hT e; simp only [gZ, Prod.mk.injEq] at this; exact this.1
  have hcomm : ∀ (k : ℕ) e, gmove g ((T ^ k) e) = (T ^ k) (gmove g e) := by
    intro k
    have : gmove g * T ^ k = T ^ k * gmove g := (Commute.pow_right hc k).eq
    intro e; exact congrArg (fun P : Equiv.Perm (Arc p n) => P e) this
  have hpow_blk : ∀ (k : ℕ) e, ((T ^ k) e).1 = e.1 + (k : Fin (n + 1)) := by
    intro k
    induction k with
    | zero => intro e; simp
    | succ k ih => intro e; rw [pow_succ', Equiv.Perm.mul_apply, hblk, ih, Nat.cast_succ, add_assoc]
  -- every arc of section `i` is fixed
  have hfix_i : ∀ e : Arc p n, e.1 = i → gmove g e = e := by
    rintro ⟨j, x, y⟩ rfl; simp [hi, hi1]
  -- every arc is `T^k` of an arc of section `i`
  have hall : ∀ e, gmove g e = e := by
    intro e
    obtain ⟨k, hk⟩ : ∃ k : ℕ, e.1 = i + (k : Fin (n + 1)) := ⟨(e.1 - i).val, by rw [Fin.cast_val_eq_self]; abel⟩
    set e0 := (T ^ k)⁻¹ e
    have he0 : (T ^ k) e0 = e := by simp [e0]
    have h0 : e0.1 = i := by
      have := hpow_blk k e0
      rw [he0, hk] at this
      exact (add_right_cancel this).symm
    rw [← he0, hcomm, hfix_i e0 h0]
  funext j
  have := hall (j, 0, 0)
  simp only [gmove_apply, Prod.mk.injEq, zero_add, true_and] at this
  exact this.1


/-- The rotations commuting with `T`. -/
def stabSet (T : Equiv.Perm (Arc p n)) : Finset (Fin (n + 1) → ZMod p) :=
  univ.filter fun g => gmove g * T = T * gmove g

lemma mem_stabSet {T : Equiv.Perm (Arc p n)} {g : Fin (n + 1) → ZMod p} :
    g ∈ stabSet T ↔ gmove g * T = T * gmove g := by simp [stabSet]

lemma stab_add {T : Equiv.Perm (Arc p n)} {g h : Fin (n + 1) → ZMod p} (hg : gmove g * T = T * gmove g)
    (hh : gmove h * T = T * gmove h) : gmove (g + h) * T = T * gmove (g + h) := by
  rw [gmove_add]; exact (Commute.mul_left hg hh).eq

lemma stab_neg {T : Equiv.Perm (Arc p n)} {g : Fin (n + 1) → ZMod p} (hg : gmove g * T = T * gmove g) :
    gmove (-g) * T = T * gmove (-g) := by
  rw [gmove_neg]; exact (Commute.inv_left hg).eq

lemma stab_smul {T : Equiv.Perm (Arc p n)} {g : Fin (n + 1) → ZMod p} (hc : gmove g * T = T * gmove g)
    (c : ZMod p) : gmove (c • g) * T = T * gmove (c • g) := by
  have : c • g = c.val • g := by rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [this, gmove_nsmul]
  exact (Commute.pow_left hc _).eq

lemma sameCycle_gmove {T : Equiv.Perm (Arc p n)} {g : Fin (n + 1) → ZMod p} (hc : gmove g * T = T * gmove g)
    {a b : Arc p n} (h : T.SameCycle a b) : T.SameCycle (gmove g a) (gmove g b) := by
  have := h.conj (g := gmove g)
  rwa [hc, mul_assoc, mul_inv_cancel, mul_one] at this

lemma gmove_pow_apply_comm {T : Equiv.Perm (Arc p n)} {g : Fin (n + 1) → ZMod p} (hc : gmove g * T = T * gmove g)
    (k : ℕ) (e : Arc p n) : gmove g ((T ^ k) e) = (T ^ k) (gmove g e) :=
  congrArg (fun P : Equiv.Perm (Arc p n) => P e) (Commute.pow_right hc k).eq

/-- **Claim B.** If a routing has fewer than `p` cycles, every rotation commuting with it maps every arc into its
own cycle. -/
lemma sameCycle_of_lt {T : Equiv.Perm (Arc p n)} (hT : numCycles T < p) {g : Fin (n + 1) → ZMod p}
    (hc : gmove g * T = T * gmove g) (e : Arc p n) : T.SameCycle e (gmove g e) := by
  -- closure under addition and multiples
  have hadd : ∀ x y, gmove x * T = T * gmove x → T.SameCycle e (gmove x e) → T.SameCycle e (gmove y e) →
      T.SameCycle e (gmove (x + y) e) := by
    intro x y hx h1 h2
    rw [gmove_add, Equiv.Perm.mul_apply]
    exact h1.trans (sameCycle_gmove hx h2)
  have hnat : ∀ x, gmove x * T = T * gmove x → T.SameCycle e (gmove x e) → ∀ j : ℕ,
      T.SameCycle e (gmove (j • x) e) := by
    intro x hx h1 j
    induction j with
    | zero => rw [zero_nsmul, gmove_zero]; exact Equiv.Perm.SameCycle.refl _ _
    | succ j ih => rw [succ_nsmul']; exact hadd x _ hx h1 ih
  have hunit : ∀ d : ZMod p, d ≠ 0 → T.SameCycle e (gmove (d • g) e) → T.SameCycle e (gmove g e) := by
    intro d hd h
    have := hnat _ (stab_smul hc d) h (d⁻¹).val
    rwa [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_smul, inv_mul_cancel₀ hd,
      one_smul] at this
  by_contra hne
  have hinj : Function.Injective fun c : ZMod p => cycleSet T (gmove (c • g) e) := by
    intro c c' h
    simp only at h
    by_contra hcc
    have h1 := cycleSet_eq_iff.1 h
    have h2 := sameCycle_gmove (stab_neg (stab_smul hc c')) h1
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← gmove_add, ← gmove_add, neg_add_cancel, gmove_zero,
      Equiv.Perm.one_apply, ← sub_eq_neg_add, ← sub_smul] at h2
    exact hne (hunit (c - c') (sub_ne_zero.2 hcc) h2.symm)
  have hle : Fintype.card (ZMod p) ≤ #(cycleSets T) := by
    rw [← card_univ]
    refine card_le_card_of_injOn _ (fun c _ => cycleSet_mem_cycleSets T _) (fun c _ c' _ h => hinj h)
  rw [ZMod.card, ← numCycles_eq_card_cycleSets] at hle
  omega

/-- The base arc `(0, 0, 0)`. -/
def e0 : Arc p n := (0, 0, 0)

lemma gmove_e0 (g : Fin (n + 1) → ZMod p) : gmove g e0 = e0 ↔ g 0 = 0 ∧ g 1 = 0 := by
  simp [e0, gmove_apply]

lemma eq_zero_of_fix_e0 {T : Equiv.Perm (Arc p n)} (hT : T ∈ (gZ p n).transitionSystems)
    {g : Fin (n + 1) → ZMod p} (hc : gmove g * T = T * gmove g) (h : gmove g e0 = e0) : g = 0 := by
  obtain ⟨h0, h1⟩ := (gmove_e0 g).1 h
  exact eq_zero_of_commute hT hc 0 h0 (by simpa using h1)

/-- Stabilisers have at most `p^2` elements. -/
lemma card_stabSet_le_sq {T : Equiv.Perm (Arc p n)} (hT : T ∈ (gZ p n).transitionSystems) :
    #(stabSet T) ≤ p ^ 2 := by
  have : #(stabSet T) ≤ Fintype.card (ZMod p × ZMod p) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun g => (g 0, g 1)) (fun _ _ => mem_univ _) ?_
    intro g hg h hh he
    simp only [coe_filter, stabSet, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hg hh he
    have hs := stab_add hg (stab_neg hh)
    have := eq_zero_of_commute hT hs 0 (by simp [he.1]) (by simp [he.2])
    exact sub_eq_zero.1 (by simpa [sub_eq_add_neg] using this)
  simpa [ZMod.card, sq] using this

/-- If a routing has fewer than `p` cycles, its stabiliser has at most `p` elements. -/
lemma card_stabSet_le {T : Equiv.Perm (Arc p n)} (hT : T ∈ (gZ p n).transitionSystems)
    (hlt : numCycles T < p) : #(stabSet T) ≤ p := by
  have hp := hp.out
  by_cases hall : ∀ g ∈ stabSet T, g = 0
  · calc #(stabSet T) ≤ 1 := card_le_one.2 fun a ha b hb => by rw [hall a ha, hall b hb]
      _ ≤ p := hp.one_lt.le
  push Not at hall
  obtain ⟨g, hg, hg0⟩ := hall
  rw [mem_stabSet] at hg
  suffices hsub : stabSet T ⊆ univ.image fun c : ZMod p => c • g by
    calc #(stabSet T) ≤ #(univ.image fun c : ZMod p => c • g) := card_le_card hsub
      _ ≤ #(univ : Finset (ZMod p)) := card_image_le
      _ = p := by rw [card_univ, ZMod.card]
  intro h hh
  rw [mem_stabSet] at hh
  rw [mem_image]
  obtain ⟨a, ha⟩ := (sameCycle_of_lt hlt hg e0).exists_nat_pow_eq
  obtain ⟨b, hb⟩ := (sameCycle_of_lt hlt hh e0).exists_nat_pow_eq
  have hmul : ∀ c : ℕ, gmove (c • g) e0 = (T ^ (c * a)) e0 := by
    intro c
    induction c with
    | zero => simp [gmove_zero]
    | succ c ih =>
      rw [succ_nsmul', gmove_add, Equiv.Perm.mul_apply, ih, gmove_pow_apply_comm hg, ← ha, ← Equiv.Perm.mul_apply,
        ← pow_add]
      congr 2; ring
  set N := Function.minimalPeriod T e0
  have hiter : ∀ k, (T ^ k) e0 = T^[k] e0 := fun k => by rw [Equiv.Perm.coe_pow]
  have hper : ∀ k, (T ^ k) e0 = e0 → N ∣ k := fun k hk =>
    Function.IsPeriodicPt.minimalPeriod_dvd (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hiter, hk])
  have hpz : ∀ x : Fin (n + 1) → ZMod p, p • x = 0 := fun x => by
    funext i; simp
  have hNpa : N ∣ p * a := hper _ (by rw [← hmul, hpz, gmove_zero]; rfl)
  have hNpb : N ∣ p * b := by
    have hmulb : ∀ c : ℕ, gmove (c • h) e0 = (T ^ (c * b)) e0 := by
      intro c
      induction c with
      | zero => simp [gmove_zero]
      | succ c ih =>
        rw [succ_nsmul', gmove_add, Equiv.Perm.mul_apply, ih, gmove_pow_apply_comm hh, ← hb, ← Equiv.Perm.mul_apply,
          ← pow_add]
        congr 2; ring
    exact hper _ (by rw [← hmulb, hpz, gmove_zero]; rfl)
  have hNa : ¬ N ∣ a := by
    intro hd
    apply hg0
    refine eq_zero_of_fix_e0 hT hg ?_
    rw [← ha, hiter]
    exact (Function.isPeriodicPt_minimalPeriod _ _).trans_dvd hd
  -- `p ∣ N`
  have hpN : p ∣ N := by
    by_contra hpN
    exact hNa ((Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)))
      hNpa))
  obtain ⟨N', hN'⟩ := hpN
  have hpos : 0 < p := hp.pos
  have ha' : N' ∣ a := by rw [hN'] at hNpa; exact Nat.dvd_of_mul_dvd_mul_left hpos hNpa
  have hb' : N' ∣ b := by rw [hN'] at hNpb; exact Nat.dvd_of_mul_dvd_mul_left hpos hNpb
  obtain ⟨a1, rfl⟩ := ha'
  obtain ⟨b1, rfl⟩ := hb'
  have ha1 : (a1 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨q, rfl⟩
    exact hNa ⟨q, by rw [hN']; ring⟩
  set c : ℕ := ((b1 : ZMod p) * (a1 : ZMod p)⁻¹).val
  have hc : (c : ZMod p) * a1 = b1 := by
    simp only [c, ZMod.natCast_zmod_val]; field_simp
  have hmod : c * (N' * a1) ≡ N' * b1 [MOD N] := by
    have h1 : c * a1 ≡ b1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact hc)
    have := Nat.ModEq.mul_left' N' h1
    rw [hN', mul_comm p N']
    calc c * (N' * a1) = N' * (c * a1) := by ring
      _ ≡ N' * b1 [MOD N' * p] := this
  have heq : gmove (c • g) e0 = gmove h e0 := by
    rw [hmul, ← hb, hiter, hiter, ← Function.iterate_mod_minimalPeriod_eq, hmod,
      Function.iterate_mod_minimalPeriod_eq]
  refine ⟨(c : ZMod p), mem_univ _, ?_⟩
  have hs := stab_add (stab_neg hh) (stab_smul hg (c : ZMod p))
  have hfix : gmove (-h + (c : ZMod p) • g) e0 = e0 := by
    rw [gmove_add, Equiv.Perm.mul_apply, Nat.cast_smul_eq_nsmul, heq, gmove_neg, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have := eq_zero_of_fix_e0 hT hs hfix
  rw [neg_add_eq_zero] at this
  exact this.symm

/-! ### Orbit counting -/

section OrbitCount

variable {G X : Type*} [AddCommGroup G] [Fintype G] [AddAction G X] [Fintype X]

omit [Fintype G] in
open Classical in
lemma card_fiber_orbit (ω : AddAction.orbitRel.Quotient G X) :
    #{x : X | (Quotient.mk'' x : AddAction.orbitRel.Quotient G X) = ω} = (AddAction.stabilizer G ω.out).index := by
  rw [AddAction.index_stabilizer, Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  rw [mem_filter, Set.mem_toFinset]
  simp only [mem_univ, true_and]
  constructor
  · intro hx
    have : (Quotient.mk'' x : AddAction.orbitRel.Quotient G X) = Quotient.mk'' ω.out := by rw [hx, Quotient.out_eq']
    exact Quotient.exact' this
  · intro hx
    have : (Quotient.mk'' x : AddAction.orbitRel.Quotient G X) = Quotient.mk'' ω.out :=
      Quotient.sound' (AddAction.orbitRel_apply.mpr hx)
    rw [this, Quotient.out_eq']

/-- If every point satisfying an invariant predicate has a stabiliser of order at most `q^j` in a group of order
`q^k`, then `q^(k-j)` divides the number of these points. -/
lemma pow_dvd_card_filter {q k j : ℕ} (hq : q.Prime) (hG : Fintype.card G = q ^ k) (P : X → Prop)
    [DecidablePred P] (hP : ∀ (g : G) x, P (g +ᵥ x) ↔ P x)
    (hst : ∀ x, P x → Nat.card (AddAction.stabilizer G x) ≤ q ^ j) : q ^ (k - j) ∣ #{x | P x} := by
  classical
  let Ω := AddAction.orbitRel.Quotient G X
  rw [card_eq_sum_card_fiberwise (f := fun x => (Quotient.mk'' x : Ω)) (t := univ) (fun _ _ => mem_univ _)]
  refine dvd_sum fun ω _ => ?_
  have hinv : ∀ x, (Quotient.mk'' x : Ω) = ω → (P x ↔ P ω.out) := by
    intro x hx
    have : (Quotient.mk'' x : Ω) = Quotient.mk'' ω.out := by rw [hx, Quotient.out_eq']
    obtain ⟨g, hg⟩ := Quotient.exact' this
    rw [← hg, hP]
  by_cases hω : P ω.out
  · have : (univ.filter fun x => P x).filter (fun x => (Quotient.mk'' x : Ω) = ω) =
        univ.filter fun x => (Quotient.mk'' x : Ω) = ω := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨(hinv x h).2 hω, h⟩⟩
    rw [this, card_fiber_orbit]
    set H := AddAction.stabilizer G ω.out
    have hmul : H.index * Nat.card H = q ^ k := by rw [H.index_mul_card, Nat.card_eq_fintype_card, hG]
    obtain ⟨e, he, hcard⟩ := (Nat.dvd_prime_pow hq).1 (Dvd.intro_left _ hmul)
    have hej : e ≤ j := by
      have := hst _ hω
      rw [hcard] at this
      exact (Nat.pow_le_pow_iff_right hq.one_lt).1 this
    have hidx : H.index = q ^ (k - e) := by
      rw [hcard] at hmul
      have : q ^ (k - e) * q ^ e = q ^ k := by rw [← pow_add, Nat.sub_add_cancel he]
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos e) (hmul.trans this.symm)
    rw [hidx]
    exact pow_dvd_pow q (by omega)
  · have : (univ.filter fun x => P x).filter (fun x => (Quotient.mk'' x : Ω) = ω) = ∅ := by
      ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hx h; exact hω ((hinv x h).1 hx)
    rw [this, card_empty]
    exact dvd_zero _

end OrbitCount

variable (p n) in
/-- The routings of `Γ_{p,n+1}`. -/
abbrev TS := {T : Equiv.Perm (Arc p n) // T ∈ (gZ p n).transitionSystems}

instance : AddAction (Fin (n + 1) → ZMod p) (TS p n) where
  vadd g T := ⟨gmove g * T.1 * (gmove g)⁻¹, conj_mem_transitionSystems g T.2⟩
  zero_vadd T := Subtype.ext (by show gmove 0 * T.1 * (gmove 0)⁻¹ = T.1; simp [gmove_zero])
  add_vadd g h T := Subtype.ext (by
    show gmove (g + h) * T.1 * (gmove (g + h))⁻¹ = gmove g * (gmove h * T.1 * (gmove h)⁻¹) * (gmove g)⁻¹
    simp only [gmove_add, mul_inv_rev]; group)

lemma vadd_val (g : Fin (n + 1) → ZMod p) (T : TS p n) : (g +ᵥ T).1 = gmove g * T.1 * (gmove g)⁻¹ := rfl

lemma numCycles_vadd (g : Fin (n + 1) → ZMod p) (T : TS p n) : numCycles (g +ᵥ T).1 = numCycles T.1 := by
  rw [vadd_val, numCycles_conj]

lemma mem_stabilizer_iff' {g : Fin (n + 1) → ZMod p} {T : TS p n} :
    g ∈ AddAction.stabilizer (Fin (n + 1) → ZMod p) T ↔ g ∈ stabSet T.1 := by
  rw [AddAction.mem_stabilizer_iff, mem_stabSet, Subtype.ext_iff, vadd_val, mul_inv_eq_iff_eq_mul]

lemma card_stabilizer (T : TS p n) : Nat.card (AddAction.stabilizer (Fin (n + 1) → ZMod p) T) = #(stabSet T.1) := by
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
  rw [show ((AddAction.stabilizer (Fin (n + 1) → ZMod p) T : Set (Fin (n + 1) → ZMod p))) = ↑(stabSet T.1) by
    ext g; simp only [SetLike.mem_coe, mem_stabilizer_iff'], Set.ncard_coe_finset]

lemma card_group : Fintype.card (Fin (n + 1) → ZMod p) = p ^ (n + 1) := by simp [ZMod.card]

/-- `a_{m,k} = #{routings with k cycles}`. -/
lemma coeff_Jpm (k : ℕ) : (Jpm p (n + 1)).coeff k = #{T : TS p n | numCycles T.1 = k} := by
  rw [Jpm_eq_gZ, Multidigraph.coeff_circuitPoly]
  norm_cast
  refine card_bij (fun T hT => ⟨T, (mem_filter.1 hT).1⟩) (fun T hT => by simpa using (mem_filter.1 hT).2)
    (fun _ _ _ _ h => by simpa using h) (fun T hT => ⟨T.1, by simpa [T.2] using hT, rfl⟩)

lemma pow_dvd_coeff (k : ℕ) : p ^ (n + 1 - 2) ∣ #{T : TS p n | numCycles T.1 = k} :=
  pow_dvd_card_filter hp.out card_group _ (fun g T => by rw [numCycles_vadd])
    (fun T _ => by rw [card_stabilizer]; exact card_stabSet_le_sq T.2)

lemma pow_dvd_coeff_of_lt {k : ℕ} (hk : k < p) : p ^ (n + 1 - 1) ∣ #{T : TS p n | numCycles T.1 = k} :=
  pow_dvd_card_filter hp.out card_group _ (fun g T => by rw [numCycles_vadd])
    (fun T hT => by rw [card_stabilizer, pow_one]; exact card_stabSet_le T.2 (by simpa using hT ▸ hk))

lemma gmove_comm (g h : Fin (n + 1) → ZMod p) : gmove g * gmove h = gmove h * gmove g := by
  rw [← gmove_add, ← gmove_add, add_comm]

lemma stabSet_vadd (g : Fin (n + 1) → ZMod p) (T : TS p n) : stabSet (g +ᵥ T).1 = stabSet T.1 := by
  ext h
  rw [mem_stabSet, mem_stabSet, vadd_val]
  constructor
  · intro H
    have := congrArg (fun P => (gmove g)⁻¹ * P * gmove g) H
    have e1 : (gmove g)⁻¹ * (gmove h * (gmove g * T.1 * (gmove g)⁻¹)) * gmove g = gmove h * T.1 := by
      rw [show gmove h * (gmove g * T.1 * (gmove g)⁻¹) = gmove g * (gmove h * T.1) * (gmove g)⁻¹ by
        rw [← mul_assoc, ← mul_assoc, gmove_comm h g]; group]
      group
    have e2 : (gmove g)⁻¹ * (gmove g * T.1 * (gmove g)⁻¹ * gmove h) * gmove g = T.1 * gmove h := by
      rw [show gmove g * T.1 * (gmove g)⁻¹ * gmove h = gmove g * (T.1 * gmove h) * (gmove g)⁻¹ by
        rw [mul_assoc (gmove g * T.1), ← gmove_neg, gmove_comm (-g) h, gmove_neg]; group]
      group
    rw [e1, e2] at this; exact this
  · intro H
    calc gmove h * (gmove g * T.1 * (gmove g)⁻¹) = gmove g * (gmove h * T.1) * (gmove g)⁻¹ := by
          rw [← mul_assoc, ← mul_assoc, gmove_comm h g]; group
      _ = gmove g * (T.1 * gmove h) * (gmove g)⁻¹ := by rw [H]
      _ = gmove g * T.1 * (gmove g)⁻¹ * gmove h := by
          rw [mul_assoc (gmove g * T.1), ← gmove_neg, gmove_comm (-g) h, gmove_neg]; group

lemma card_stabSet_dvd (T : TS p n) : #(stabSet T.1) ∣ p ^ (n + 1) := by
  rw [← card_stabilizer, ← card_group]
  have := (AddAction.stabilizer (Fin (n + 1) → ZMod p) T).card_addSubgroup_dvd_card
  rwa [Nat.card_eq_fintype_card (α := Fin (n + 1) → ZMod p)] at this

lemma card_stabSet_eq (T : TS p n) (hlt : numCycles T.1 < p) : #(stabSet T.1) = 1 ∨ #(stabSet T.1) = p := by
  obtain ⟨e, he, hcard⟩ := (Nat.dvd_prime_pow hp.out).1 (card_stabSet_dvd T)
  have hle := card_stabSet_le T.2 hlt
  rw [hcard] at hle ⊢
  rcases e with _ | _ | e
  · left; rfl
  · right; ring
  · exfalso
    have : p ^ 2 ≤ p ^ (e + 2) := Nat.pow_le_pow_right hp.out.pos (by omega)
    nlinarith [hp.out.two_le]

lemma zero_mem_stabSet (T : Equiv.Perm (Arc p n)) : 0 ∈ stabSet T := by
  rw [mem_stabSet, gmove_zero, one_mul, mul_one]

/-- `(p - 1) a_{m,3} ≡ ∑_{u ≠ 0} #Fix(u)_3 (mod p^m)`. -/
lemma fix_count (hp5 : 5 ≤ p) :
    ((p - 1 : ℕ) : ℤ) * #{T : TS p n | numCycles T.1 = 3} ≡
      ∑ u ∈ univ.filter (fun u : Fin (n + 1) → ZMod p => u ≠ 0),
        (#{T : TS p n | numCycles T.1 = 3 ∧ u ∈ stabSet T.1} : ℤ) [ZMOD (p : ℤ) ^ (n + 1)] := by
  have hsum : ∑ u ∈ univ.filter (fun u : Fin (n + 1) → ZMod p => u ≠ 0),
      (#{T : TS p n | numCycles T.1 = 3 ∧ u ∈ stabSet T.1} : ℤ) =
      ∑ T ∈ univ.filter (fun T : TS p n => numCycles T.1 = 3), ((#(stabSet T.1) : ℤ) - 1) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases h3 : numCycles T.1 = 3
    · simp only [h3, true_and, ite_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : (univ.filter fun u : Fin (n + 1) → ZMod p => u ≠ 0).filter (fun u => u ∈ stabSet T.1) =
          (stabSet T.1).erase 0 := by
        ext u; simp [and_comm]
      rw [this, card_erase_of_mem (zero_mem_stabSet _), Nat.cast_sub (card_pos.2 ⟨0, zero_mem_stabSet _⟩)]
      simp
    · simp [h3]
  have hsplit : ∑ T ∈ univ.filter (fun T : TS p n => numCycles T.1 = 3), ((#(stabSet T.1) : ℤ) - 1) =
      ((p - 1 : ℕ) : ℤ) * (#{T : TS p n | numCycles T.1 = 3} - #{T : TS p n | numCycles T.1 = 3 ∧ #(stabSet T.1) = 1}) := by
    have : ∀ T ∈ univ.filter (fun T : TS p n => numCycles T.1 = 3), ((#(stabSet T.1) : ℤ) - 1) =
        ((p - 1 : ℕ) : ℤ) * (1 - if #(stabSet T.1) = 1 then 1 else 0) := by
      intro T hT
      rcases card_stabSet_eq T (by rw [(mem_filter.1 hT).2]; omega) with h | h
      · simp [h]
      · have : p ≠ 1 := hp.out.one_lt.ne'
        simp [h, this, Nat.cast_sub hp.out.one_le]
    rw [sum_congr rfl this, ← mul_sum, sum_sub_distrib, sum_const, ← sum_filter, sum_const, filter_filter]
    simp
  have htriv : p ^ (n + 1 - 0) ∣ #{T : TS p n | numCycles T.1 = 3 ∧ #(stabSet T.1) = 1} :=
    pow_dvd_card_filter hp.out card_group _ (fun g T => by rw [numCycles_vadd, stabSet_vadd])
      (fun T hT => by rw [card_stabilizer, hT.2, pow_zero])
  rw [hsum, hsplit]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  have : ((p - 1 : ℕ) : ℤ) * #{T : TS p n | numCycles T.1 = 3} -
      ((p - 1 : ℕ) : ℤ) * (#{T : TS p n | numCycles T.1 = 3} - #{T : TS p n | numCycles T.1 = 3 ∧ #(stabSet T.1) = 1}) =
      ((p - 1 : ℕ) : ℤ) * #{T : TS p n | numCycles T.1 = 3 ∧ #(stabSet T.1) = 1} := by ring
  rw [this]
  exact Dvd.dvd.mul_left (by exact_mod_cast htriv) _

/-! ### Eulerian circuits -/

lemma outDeg_gZ (v : Fin (n + 1) × ZMod p) : (gZ p n).outDeg v = p := by
  rw [Multidigraph.outDeg]
  have : univ.filter (fun e : Arc p n => (gZ p n).tail e = v) = univ.image (fun y : ZMod p => (v.1, v.2, y)) := by
    ext e
    rw [mem_filter, mem_image]
    simp only [mem_univ, true_and]
    show (e.1, e.2.1) = v ↔ ∃ y, (v.1, v.2, y) = e
    constructor
    · rintro rfl; exact ⟨e.2.2, rfl⟩
    · rintro ⟨y, rfl⟩; rfl
  rw [this, card_image_of_injective _ (fun y y' h => by simpa using h), card_univ, ZMod.card]

lemma inDeg_gZ (v : Fin (n + 1) × ZMod p) : (gZ p n).inDeg v = p := by
  rw [Multidigraph.inDeg]
  have : univ.filter (fun e : Arc p n => (gZ p n).head e = v) =
      univ.image (fun x : ZMod p => (v.1 - 1, x, v.2)) := by
    ext e
    rw [mem_filter, mem_image]
    simp only [mem_univ, true_and]
    show (e.1 + 1, e.2.2) = v ↔ ∃ x, (v.1 - 1, x, v.2) = e
    constructor
    · rintro rfl; exact ⟨e.2.1, by simp⟩
    · rintro ⟨x, rfl⟩; simp
  rw [this, card_image_of_injective _ (fun y y' h => by simpa using h), card_univ, ZMod.card]

lemma card_outArc_head (v w : Fin (n + 1) × ZMod p) :
    #(univ.filter fun a : (gZ p n).OutArc v => (gZ p n).outHead v a = w) = if w.1 = v.1 + 1 then 1 else 0 := by
  rw [show (gZ p n).outHead v = fun a => (gZ p n).head a.1 from rfl, card_outArc_filter]
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨(v1, v2, w2), ?_⟩
    ext e
    rw [mem_filter, mem_singleton]
    simp only [mem_univ, true_and]
    show (e.1, e.2.1) = (v1, v2) ∧ (e.1 + 1, e.2.2) = (w1, w2) ↔ e = (v1, v2, w2)
    obtain ⟨i, x, y⟩ := e
    simp only [Prod.mk.injEq] at h ⊢
    constructor
    · rintro ⟨⟨rfl, rfl⟩, -, rfl⟩; simp
    · rintro ⟨rfl, rfl, rfl⟩; simp [h]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, x, y⟩ _ h'
    change (i, x) = (v1, v2) ∧ (i + 1, y) = (w1, w2) at h'
    simp only [Prod.mk.injEq] at h' h
    exact h (by rw [← h'.2.1, h'.1.1])

/-- For `m ≥ 2`, `p^{mp - m - 1}` divides `a_{m,1}` (BEST and matrix-tree theorems and the Weinstein-Aronszajn
identity). -/
lemma pow_dvd_coeff_one (hn : 1 ≤ n) : p ^ ((n + 1) * p - (n + 2)) ∣ #{T : TS p n | numCycles T.1 = 1} := by
  classical
  have hpp := hp.out
  have hE : (gZ p n).IsEulerian := fun v => by rw [inDeg_gZ, outDeg_gZ]
  have hpos : ∀ v, 1 ≤ (gZ p n).outDeg v := fun v => by rw [outDeg_gZ]; exact hpp.one_le
  have hcount : #{T : TS p n | numCycles T.1 = 1} = (gZ p n).numEulerianCircuits := by
    have := coeff_Jpm (p := p) (n := n) 1
    rw [Jpm_eq_gZ, ← Multidigraph.numEulerianCircuits_eq_coeff] at this
    exact_mod_cast this.symm
  rw [hcount, Multidigraph.numEulerianCircuits_eq hE hpos (0, 0)]
  refine Dvd.dvd.mul_right ?_ _
  have hloop : ∀ v (a : (gZ p n).OutArc v), (gZ p n).outHead v a ≠ v := by
    rintro v ⟨e, he⟩ h
    simp only [Multidigraph.outHead, gZ, Prod.ext_iff] at h he
    have : e.1 + 1 = e.1 := h.1.trans he.1.symm
    have h1 : (1 : Fin (n + 1)) = 0 := by simpa using this
    exact absurd h1 (by rw [Fin.ext_iff]; simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)])
  have hadj := adjugate_outLaplacian_apply_self (R := ℤ) (gZ p n).outHead (0, 0) hloop
  have hod : ∀ v, #(univ.filter fun e : Arc p n => (gZ p n).tail e = v) = p := outDeg_gZ
  have hoh : ∀ v w, #(univ.filter fun a : (gZ p n).OutArc v => (gZ p n).outHead v a = w) =
      if w.1 = v.1 + 1 then 1 else 0 := card_outArc_head
  let U : Matrix (Fin (n + 1) × ZMod p) (Fin (n + 1) ⊕ Unit) ℤ := Matrix.of fun v k =>
    Sum.elim (fun j => if v = (0, 0) then 0 else if j = v.1 + 1 then 1 else 0)
      (fun _ => if v = (0, 0) then (p : ℤ) - 1 else 0) k
  let W : Matrix (Fin (n + 1) ⊕ Unit) (Fin (n + 1) × ZMod p) ℤ := Matrix.of fun k w =>
    Sum.elim (fun j => if w.1 = j then 1 else 0) (fun _ => if w = (0, 0) then 1 else 0) k
  have hL : (outLaplacian ℤ (gZ p n).outHead).updateRow (0, 0) (Pi.single (0, 0) 1) =
      (p : ℤ) • (1 : Matrix _ _ ℤ) - U * W := by
    ext v w
    rw [Matrix.updateRow_apply]
    simp only [outLaplacian, adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_sum_type, U, W, Sum.elim_inl,
      Sum.elim_inr, Fintype.card_subtype, hoh, hod]
    by_cases hv : v = (0, 0)
    · simp only [hv, ite_true, zero_mul, sum_const_zero, zero_add, Pi.single_apply, Finset.univ_unique, sum_singleton]
      by_cases hw : w = (0, 0)
      · simp [hw]
      · simp [hw, Ne.symm hw]
    · simp only [hv, ite_false, mul_ite, mul_one, mul_zero]
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, eq_comm]
  -- Weinstein-Aronszajn over `ℚ`
  have hsyl : ∀ (A : Matrix (Fin (n + 1) × ZMod p) (Fin (n + 1) ⊕ Unit) ℚ)
      (B : Matrix (Fin (n + 1) ⊕ Unit) (Fin (n + 1) × ZMod p) ℚ),
      ((p : ℚ) • (1 : Matrix _ _ ℚ) - A * B).det * (p : ℚ) ^ (n + 2) =
        (p : ℚ) ^ ((n + 1) * p) * ((p : ℚ) • (1 : Matrix _ _ ℚ) - B * A).det := by
    intro A B
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    have h1 : (p : ℚ) • (1 : Matrix (Fin (n + 1) × ZMod p) (Fin (n + 1) × ZMod p) ℚ) - A * B =
        (p : ℚ) • (1 - ((p : ℚ)⁻¹ • A) * B) := by
      rw [smul_sub, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hp0, one_smul]
    have h2 : (p : ℚ) • (1 : Matrix (Fin (n + 1) ⊕ Unit) (Fin (n + 1) ⊕ Unit) ℚ) - B * A =
        (p : ℚ) • (1 - B * ((p : ℚ)⁻¹ • A)) := by
      rw [smul_sub, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hp0, one_smul]
    rw [h1, h2, Matrix.det_smul, Matrix.det_smul, Matrix.det_one_sub_mul_comm]
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_sum, Fintype.card_unit]
    ring
  have hcast := hsyl (U.map (Int.castRingHom ℚ)) (W.map (Int.castRingHom ℚ))
  rw [← Matrix.map_mul, ← Matrix.map_mul] at hcast
  have e1 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ),
      (p : ℚ) • (1 : Matrix ι ι ℚ) - M.map (Int.castRingHom ℚ) = ((p : ℤ) • (1 : Matrix ι ι ℤ) - M).map (Int.castRingHom ℚ) := by
    intro ι _ _ M
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [e1, e1, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det] at hcast
  have hint : ((p : ℤ) • (1 : Matrix _ _ ℤ) - U * W).det * (p : ℤ) ^ (n + 2) =
      (p : ℤ) ^ ((n + 1) * p) * ((p : ℤ) • (1 : Matrix _ _ ℤ) - W * U).det := by
    have := hcast
    simp only [eq_intCast] at this
    exact_mod_cast this
  have hD : (p : ℤ) ^ ((n + 1) * p - (n + 2)) ∣ ((p : ℤ) • (1 : Matrix _ _ ℤ) - U * W).det := by
    refine ⟨((p : ℤ) • (1 : Matrix _ _ ℤ) - W * U).det, ?_⟩
    have hle : n + 2 ≤ (n + 1) * p := by nlinarith [hpp.two_le]
    have hpow : (p : ℤ) ^ ((n + 1) * p) = (p : ℤ) ^ ((n + 1) * p - (n + 2)) * (p : ℤ) ^ (n + 2) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow] at hint
    have hpk : (p : ℤ) ^ (n + 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)
    apply mul_right_cancel₀ hpk
    rw [hint]; ring
  have hnum : ((gZ p n).numArborescences (0, 0) : ℤ) = ((p : ℤ) • (1 : Matrix _ _ ℤ) - U * W).det := by
    rw [← hL, ← Matrix.adjugate_apply, hadj]; rfl
  rw [← hnum] at hD
  exact_mod_cast hD

section JVanish

open MvPolynomial

lemma mapDomain_onesExp {σ : Type*} [Fintype σ] (e : σ ≃ σ) :
    Finsupp.mapDomain e (onesExp σ) = onesExp σ := by
  ext x
  have := Finsupp.mapDomain_apply_of_injective e.injective (onesExp σ) (e.symm x)
  simp

/-- `J_{p,m}(-p) = 0` for odd `p ≥ 3`: only the top-degree part `det(-Y)^p` of `det(I - Y)^p` reaches `X^J`, and
exchanging two rows of `X_0` negates it. -/
lemma Jpm_eval_neg_p (hp : p.Prime) (hp2 : p ≠ 2) : (Jpm p (n + 1)).eval (-(p : ℤ)) = 0 := by
  set Y := (List.ofFn (genMats p (n + 1))).prod with hY
  have hJ := J_eval_neg (p := p) (n + 1) (by omega) p
  rw [hJ]
  have hhom : ∀ i j, ((-Y) i j).IsHomogeneous (n + 1) := by
    have := isHomogeneous_list_prod (List.ofFn (genMats p (n + 1))) (fun M hM i j => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hM
      exact isHomogeneous_X _ _)
    intro i j
    have h := (this i j).neg
    rw [List.length_ofFn] at h
    rw [Matrix.neg_apply]
    exact h
  have hdeg : (onesExp (Fin (n + 1) × Fin p × Fin p)).degree = (n + 1) * (p * p) := by
    rw [degree_onesExp]; simp [Fintype.card_prod]
  have h1 := coeff_coeff_det_one_add_X_smul_of_deg (-Y) (by omega) hhom p (p * p) _ hdeg
  rw [← sub_eq_add_neg] at h1
  rw [← h1]
  have hform : (1 + (Polynomial.X : Polynomial (MvPolynomial (Fin (n + 1) × Fin p × Fin p) ℤ)) • (-Y).map Polynomial.C) =
      (Polynomial.X : Polynomial (MvPolynomial (Fin (n + 1) × Fin p × Fin p) ℤ)) • (-Y).map Polynomial.C + (1 : Matrix (Fin p) (Fin p) (MvPolynomial (Fin (n + 1) × Fin p × Fin p) ℤ)).map Polynomial.C := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact add_comm _ _
  rw [hform, show p * p = p * Fintype.card (Fin p) by simp,
    Polynomial.coeff_pow_of_natDegree_le (Polynomial.natDegree_det_X_add_C_le _ _),
    Polynomial.coeff_det_X_add_C_card]
  -- the swap of the rows `0, 1` of the first block
  have hp1 : 1 < p := hp.one_lt
  set τ : Equiv.Perm (Fin p) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  set σ : Fin (n + 1) × Fin p × Fin p ≃ Fin (n + 1) × Fin p × Fin p :=
    { toFun := fun v => if v.1 = 0 then (v.1, τ v.2.1, v.2.2) else v
      invFun := fun v => if v.1 = 0 then (v.1, τ v.2.1, v.2.2) else v
      left_inv := fun v => by by_cases h : v.1 = 0 <;> simp [h, τ, Prod.ext_iff]
      right_inv := fun v => by by_cases h : v.1 = 0 <;> simp [h, τ, Prod.ext_iff] }
  have hren : (rename σ).mapMatrix Y = Y.submatrix τ id := by
    rw [hY, List.ofFn_succ, List.prod_cons, map_mul, map_list_prod, List.map_ofFn]
    have h0 : (rename σ).mapMatrix (genMats p (n + 1) 0) = (genMats p (n + 1) 0).submatrix τ id := by
      ext x y; simp [genMats, σ]
    have hs : ((rename σ).mapMatrix ∘ fun i : Fin n => genMats p (n + 1) i.succ) = fun i => genMats p (n + 1) i.succ := by
      funext i; ext x y; simp [genMats, σ, Fin.succ_ne_zero]
    rw [h0, hs]
    ext x y
    simp [Matrix.mul_apply]
  have hdet : rename σ (-Y).det = -(-Y).det := by
    rw [AlgHom.map_det, map_neg, hren, Matrix.det_neg, Matrix.det_neg, Matrix.det_permute,
      Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    simp
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hF : rename σ ((-Y).det ^ p) = -((-Y).det ^ p) := by rw [map_pow, hdet, hodd.neg_pow]
  have hc := coeff_rename_mapDomain σ σ.injective ((-Y).det ^ p) (onesExp _)
  rw [mapDomain_onesExp, hF, coeff_neg] at hc
  linarith

end JVanish

/-! ### Skew coordinates for a rotation with values `0, 1` -/

variable (p n) in
/-- The arc classes `(block, label)`. -/
abbrev Q := Fin (n + 1) × ZMod p

/-- Coordinates `(position, class)` of the arcs for the rotation `uz z` (`z i` marks the zero coordinates):
`(i, x, y) ↦ (y, (i, x))` if `z i`, `(x, (i, y))` if `z (i+1)`, `(x, (i, y - x))` otherwise. -/
def coord (z : Fin (n + 1) → Bool) : Arc p n ≃ ZMod p × Q p n where
  toFun e := if z e.1 then (e.2.2, (e.1, e.2.1)) else (e.2.1, (e.1, if z (e.1 + 1) then e.2.2 else e.2.2 - e.2.1))
  invFun w := if z w.2.1 then (w.2.1, w.2.2, w.1) else (w.2.1, w.1, if z (w.2.1 + 1) then w.2.2 else w.2.2 + w.1)
  left_inv e := by
    obtain ⟨i, x, y⟩ := e
    by_cases h : z i <;> by_cases h1 : z (i + 1) <;> simp [h, h1]
  right_inv w := by
    obtain ⟨b, i, q⟩ := w
    by_cases h : z i <;> by_cases h1 : z (i + 1) <;> simp [h, h1]

/-- The rotation with `0` at the marked blocks and `1` elsewhere. -/
def uz (z : Fin (n + 1) → Bool) : Fin (n + 1) → ZMod p := fun i => if z i then 0 else 1

lemma coord_gmove {z : Fin (n + 1) → Bool} (hz : ∀ i, z i = true → z (i + 1) = false) (e : Arc p n) :
    coord z (gmove (uz z) e) = ((coord z e).1 + 1, (coord z e).2) := by
  obtain ⟨i, x, y⟩ := e
  by_cases h : z i
  · have h1 := hz i h
    simp [coord, uz, h, h1]
  · by_cases h1 : z (i + 1) <;> simp [coord, uz, h, h1]

/-- The conditions for a skew product to be a routing. -/
def Valid (z : Fin (n + 1) → Bool) (π : Equiv.Perm (Q p n)) (d : Q p n → ZMod p) : Prop :=
  ∀ q : Q p n, (π q).1 = q.1 + 1 ∧ (z (q.1 + 1) = true → (π q).2 = q.2) ∧
    (z (q.1 + 1) = false → d q = if z q.1 then 0 else q.2)

instance (z : Fin (n + 1) → Bool) (π : Equiv.Perm (Q p n)) (d : Q p n → ZMod p) : Decidable (Valid z π d) := by
  unfold Valid; infer_instance

lemma tail_coord_symm (z : Fin (n + 1) → Bool) (b : ZMod p) (q : Q p n) :
    (gZ p n).tail ((coord z).symm (b, q)) = (q.1, if z q.1 then q.2 else b) := by
  obtain ⟨i, c⟩ := q
  by_cases h : z i <;> simp [coord, gZ, h]

lemma head_coord_symm (z : Fin (n + 1) → Bool) (b : ZMod p) (q : Q p n) :
    (gZ p n).head ((coord z).symm (b, q)) =
      (q.1 + 1, if z q.1 then b else if z (q.1 + 1) then q.2 else q.2 + b) := by
  obtain ⟨i, c⟩ := q
  by_cases h : z i <;> by_cases h1 : z (i + 1) <;> simp [coord, gZ, h, h1]

lemma permCongr_skew_mem_iff {z : Fin (n + 1) → Bool} (hz : ∀ i, z i = true → z (i + 1) = false)
    (π : Equiv.Perm (Q p n)) (d : Q p n → ZMod p) :
    (coord z).symm.permCongr (skew π d) ∈ (gZ p n).transitionSystems ↔ Valid z π d := by
  rw [Multidigraph.mem_transitionSystems]
  have key : ∀ b q, (gZ p n).tail ((coord z).symm.permCongr (skew π d) ((coord z).symm (b, q))) =
      (gZ p n).head ((coord z).symm (b, q)) ↔
      (π q).1 = q.1 + 1 ∧ (if z (π q).1 then (π q).2 else b + d q) =
        (if z q.1 then b else if z (q.1 + 1) then q.2 else q.2 + b) := by
    intro b q
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, skew_apply, tail_coord_symm,
      head_coord_symm, Prod.mk.injEq]
  constructor
  · intro hT q
    obtain ⟨h1, h2⟩ := (key 0 q).1 (hT _)
    rw [h1] at h2
    refine ⟨h1, fun hzq => ?_, fun hzq => ?_⟩
    · have hzi : z q.1 = false := by
        by_contra hc; exact absurd (hz _ (by simpa using hc)) (by simp [hzq])
      simpa [hzq, hzi] using h2
    · by_cases hzi : z q.1 <;> simp_all
  · intro hv e
    obtain ⟨⟨b, q⟩, rfl⟩ := (coord z).symm.surjective e
    obtain ⟨h1, h2, h3⟩ := hv q
    refine (key b q).2 ⟨h1, ?_⟩
    rw [h1]
    by_cases hz1 : z (q.1 + 1)
    · have hzi : z q.1 = false := by
        by_contra hc; exact absurd (hz _ (by simpa using hc)) (by simp [hz1])
      simp [hz1, hzi, h2 hz1]
    · have := h3 (by simpa using hz1)
      by_cases hzi : z q.1 <;> simp_all [add_comm]

lemma gmove_eq_coord {z : Fin (n + 1) → Bool} (hz : ∀ i, z i = true → z (i + 1) = false) :
    gmove (uz z) = (coord z).symm.permCongr (Equiv.prodCongr (Equiv.addRight (1 : ZMod p)) (Equiv.refl (Q p n))) := by
  ext1 e
  rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.eq_symm_apply, coord_gmove hz]
  rfl

lemma skew_commute_shift (π : Equiv.Perm (Q p n)) (d : Q p n → ZMod p) :
    Equiv.prodCongr (Equiv.addRight (1 : ZMod p)) (Equiv.refl (Q p n)) * skew π d =
      skew π d * Equiv.prodCongr (Equiv.addRight (1 : ZMod p)) (Equiv.refl (Q p n)) := by
  ext ⟨b, i, c⟩ <;> simp [add_right_comm]

/-- The routings with three cycles fixed by `uz z` are the skew products over the valid pairs `(π, d)`. -/
lemma card_fix_eq {z : Fin (n + 1) → Bool} (hz : ∀ i, z i = true → z (i + 1) = false) (hp3 : 3 < p) :
    #{T : TS p n | numCycles T.1 = 3 ∧ uz z ∈ stabSet T.1} =
      #{πd : Equiv.Perm (Q p n) × (Q p n → ZMod p) | Valid z πd.1 πd.2 ∧ numCycles πd.1 = 3 ∧
        ∀ C ∈ cycleSets πd.1, ∑ q ∈ C, πd.2 q ≠ 0} := by
  set sh := Equiv.prodCongr (Equiv.addRight (1 : ZMod p)) (Equiv.refl (Q p n))
  have hconj : ∀ S : Equiv.Perm (ZMod p × Q p n), (uz z ∈ stabSet ((coord z).symm.permCongr S) ↔ sh * S = S * sh) := by
    intro S
    rw [mem_stabSet, gmove_eq_coord hz, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul]
    exact ⟨fun h => (coord z).symm.permCongr.injective h, fun h => by rw [h]⟩
  symm
  refine card_bij (fun πd h => ⟨(coord z).symm.permCongr (skew πd.1 πd.2),
    (permCongr_skew_mem_iff hz _ _).2 (mem_filter.1 h).2.1⟩) ?_ ?_ ?_
  · intro πd h
    obtain ⟨hv, h3, hs⟩ := (mem_filter.1 h).2
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, (hconj _).2 (skew_commute_shift _ _)⟩
    rw [numCycles_permCongr]
    exact (numCycles_skew_eq_three_iff hp3 _ _).2 ⟨h3, hs⟩
  · intro a _ b _ h
    have h1 := (coord z).symm.permCongr.injective (congrArg Subtype.val h)
    have h2 : ∀ q, (skew a.1 a.2 (0, q)) = skew b.1 b.2 (0, q) := fun q => by rw [h1]
    simp only [skew_apply, zero_add, Prod.mk.injEq] at h2
    exact Prod.ext (Equiv.ext fun q => (h2 q).2) (funext fun q => (h2 q).1)
  · intro T hT
    obtain ⟨h3, hu⟩ := (mem_filter.1 hT).2
    set Ψ := (coord z).permCongr T.1
    have hT' : T.1 = (coord z).symm.permCongr Ψ := by ext1 e; simp [Ψ]
    rw [hT', hconj] at hu
    obtain ⟨π, d, hΨ⟩ := exists_eq_skew Ψ (fun b q => by
      have := congrArg (fun P : Equiv.Perm (ZMod p × Q p n) => P (b, q)) hu
      simpa [sh, Prod.map] using this.symm)
    have hmem : (coord z).symm.permCongr (skew π d) ∈ (gZ p n).transitionSystems := by
      rw [← hΨ, ← hT']; exact T.2
    refine ⟨(π, d), ?_, Subtype.ext (by simp only; rw [hT', hΨ])⟩
    simp only [mem_filter, mem_univ, true_and]
    have h3' : numCycles (skew π d) = 3 := by rw [← hΨ, ← numCycles_permCongr (coord z).symm, ← hT', h3]
    obtain ⟨hπ3, hs⟩ := (numCycles_skew_eq_three_iff hp3 π d).1 h3'
    exact ⟨(permCongr_skew_mem_iff hz π d).1 hmem, hπ3, hs⟩

/-! ### Counting the free displacements -/

section DCount

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma card_le_of_meets [DecidableEq α] (π : Equiv.Perm α) (E : Finset α) (h : ∀ C ∈ cycleSets π, ∃ q ∈ C, q ∈ E) :
    #(cycleSets π) ≤ #E := by
  calc #(cycleSets π) ≤ #(E.image (cycleSet π)) := card_le_card fun C hC => by
        obtain ⟨q, hqC, hqE⟩ := h C hC
        exact mem_image.2 ⟨q, hqE, (eq_cycleSet_of_mem hC hqC).symm⟩
    _ ≤ #E := card_image_le

/-- With values prescribed outside `F` and every cycle meeting `F`, exactly `p^{|F| - c} (p-1)^c` displacements have
all cycle sums nonzero. -/
lemma card_disp (π : Equiv.Perm α) : ∀ (k : ℕ) (F : Finset α), #F = k → ∀ (d₀ : α → ZMod p),
    (∀ C ∈ cycleSets π, ∃ q ∈ C, q ∈ F) →
    #{d : α → ZMod p | (∀ q ∉ F, d q = d₀ q) ∧ ∀ C ∈ cycleSets π, ∑ q ∈ C, d q ≠ 0} =
      p ^ (#F - #(cycleSets π)) * (p - 1) ^ #(cycleSets π) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro F hF d₀ hmeet
  by_cases hex : ∃ q₁ ∈ F, ∀ C ∈ cycleSets π, ∃ q ∈ C, q ∈ F.erase q₁
  · obtain ⟨q₁, hq₁, hmeet'⟩ := hex
    have hle : #(cycleSets π) ≤ #(F.erase q₁) := card_le_of_meets π _ hmeet'
    rw [card_eq_sum_card_fiberwise (f := fun d => d q₁) (t := univ) (fun _ _ => mem_univ _)]
    have hfib : ∀ a : ZMod p, (univ.filter fun d : α → ZMod p =>
        (∀ q ∉ F, d q = d₀ q) ∧ ∀ C ∈ cycleSets π, ∑ q ∈ C, d q ≠ 0).filter (fun d => d q₁ = a) =
        univ.filter fun d : α → ZMod p => (∀ q ∉ F.erase q₁, d q = Function.update d₀ q₁ a q) ∧
          ∀ C ∈ cycleSets π, ∑ q ∈ C, d q ≠ 0 := by
      intro a
      ext d
      simp only [filter_filter, mem_filter, mem_univ, true_and, mem_erase, not_and_or, ne_eq, not_not]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun q hq => ?_, h2⟩
        rcases hq with rfl | hq
        · simp [h3]
        · have : q ≠ q₁ := fun h => hq (h ▸ hq₁)
          rw [Function.update_of_ne this]; exact h1 q hq
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun q hq => ?_, h2⟩, by simpa using h1 q₁ (Or.inl rfl)⟩
        have : q ≠ q₁ := fun h => hq (h ▸ hq₁)
        rw [h1 q (Or.inr hq), Function.update_of_ne this]
    simp_rw [hfib]
    have hk : #(F.erase q₁) < k := by rw [card_erase_of_mem hq₁, hF]; have := card_pos.2 ⟨q₁, hq₁⟩; omega
    rw [sum_congr rfl fun a _ => ih _ hk (F.erase q₁) rfl (Function.update d₀ q₁ a) hmeet', sum_const, card_univ,
      ZMod.card, smul_eq_mul, card_erase_of_mem hq₁, ← mul_assoc, ← pow_succ']
    congr 2
    rw [card_erase_of_mem hq₁] at hle
    omega
  · push Not at hex
    -- every cycle meets `F` in exactly one point
    have huniq : ∀ q ∈ F, ∀ q' ∈ F, π.SameCycle q q' → q = q' := by
      intro q hq q' hq' hs
      obtain ⟨C, hC, hCF⟩ := hex q hq
      obtain ⟨r, hrC, hrF⟩ := hmeet C hC
      by_contra hne
      have hrq : r = q := by
        by_contra h; exact hCF r hrC (mem_erase.2 ⟨h, hrF⟩)
      subst hrq
      have hq'C : q' ∈ C := by
        rw [eq_cycleSet_of_mem hC hrC, mem_cycleSet]; exact hs
      exact hCF q' hq'C (mem_erase.2 ⟨Ne.symm hne, hq'⟩)
    have hcard : #F = #(cycleSets π) := by
      refine card_bij (fun q _ => cycleSet π q) (fun q _ => cycleSet_mem_cycleSets π q) ?_ ?_
      · intro q hq q' hq' h
        exact huniq q hq q' hq' (cycleSet_eq_iff.1 h)
      · intro C hC
        obtain ⟨q, hqC, hqF⟩ := hmeet C hC
        exact ⟨q, hqF, (eq_cycleSet_of_mem hC hqC).symm⟩
    set b : α → ZMod p := fun q => -∑ x ∈ (cycleSet π q).erase q, d₀ x
    have hset : (univ.filter fun d : α → ZMod p => (∀ q ∉ F, d q = d₀ q) ∧ ∀ C ∈ cycleSets π, ∑ q ∈ C, d q ≠ 0) =
        Fintype.piFinset fun q => if q ∈ F then univ.erase (b q) else {d₀ q} := by
      ext d
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ q
        split_ifs with hq
        · rw [mem_erase]
          refine ⟨fun h => h2 _ (cycleSet_mem_cycleSets π q) ?_, mem_univ _⟩
          rw [← add_sum_erase _ _ (self_mem_cycleSet π q), h]
          rw [show ∑ x ∈ (cycleSet π q).erase q, d x = ∑ x ∈ (cycleSet π q).erase q, d₀ x from
            sum_congr rfl fun x hx => h1 x (fun hxF => (mem_erase.1 hx).1
              (huniq x hxF q hq (mem_cycleSet.1 (mem_erase.1 hx).2).symm))]
          simp [b]
        · rw [mem_singleton]; exact h1 q hq
      · intro h
        refine ⟨fun q hq => by simpa [hq] using h q, fun C hC hsum => ?_⟩
        obtain ⟨q, hqC, hqF⟩ := hmeet C hC
        have hdq := h q
        simp only [hqF, ite_true, mem_erase] at hdq
        apply hdq.1
        rw [eq_cycleSet_of_mem hC hqC, ← add_sum_erase _ _ (self_mem_cycleSet π q)] at hsum
        rw [show ∑ x ∈ (cycleSet π q).erase q, d x = ∑ x ∈ (cycleSet π q).erase q, d₀ x from
          sum_congr rfl fun x hx => by
            have hxF : x ∉ F := fun hxF => (mem_erase.1 hx).1
              (huniq x hxF q hqF (mem_cycleSet.1 (mem_erase.1 hx).2).symm)
            simpa [hxF] using h x] at hsum
        simp only [b]; linear_combination hsum
    rw [hset, Fintype.card_piFinset, ← hcard, Nat.sub_self, pow_zero, one_mul]
    have hc : ∀ i, #(if i ∈ F then univ.erase (b i) else {d₀ i}) = if i ∈ F then p - 1 else 1 := by
      intro i; split_ifs <;> simp [card_erase_of_mem, ZMod.card]
    rw [prod_congr rfl fun i _ => hc i, prod_ite_mem, univ_inter, prod_const]

end DCount

/-! ### Gauge transformations -/

/-- The relabelling `(i, c) ↦ (i, g_i c)` of the classes. -/
def gam (g : Fin (n + 1) → Equiv.Perm (ZMod p)) : Equiv.Perm (Q p n) := Equiv.prodShear (Equiv.refl _) g

@[simp] lemma gam_apply (g : Fin (n + 1) → Equiv.Perm (ZMod p)) (q : Q p n) : gam g q = (q.1, g q.1 q.2) := rfl

lemma gam_mul (g h : Fin (n + 1) → Equiv.Perm (ZMod p)) : gam (g * h) = gam g * gam h := by
  ext q <;> simp

lemma gam_one : gam (1 : Fin (n + 1) → Equiv.Perm (ZMod p)) = 1 := by
  ext q <;> simp

/-- The block conditions on the class permutation of a valid pair. -/
def Vpi (z : Fin (n + 1) → Bool) (π : Equiv.Perm (Q p n)) : Prop :=
  ∀ q : Q p n, (π q).1 = q.1 + 1 ∧ (z (q.1 + 1) = true → (π q).2 = q.2)

instance (z : Fin (n + 1) → Bool) (π : Equiv.Perm (Q p n)) : Decidable (Vpi z π) := by
  unfold Vpi; infer_instance

lemma valid_iff (z : Fin (n + 1) → Bool) (π : Equiv.Perm (Q p n)) (d : Q p n → ZMod p) :
    Valid z π d ↔ Vpi z π ∧ ∀ q : Q p n, z (q.1 + 1) = false → d q = if z q.1 then 0 else q.2 := by
  simp only [Valid, Vpi]
  exact ⟨fun h => ⟨fun q => ⟨(h q).1, (h q).2.1⟩, fun q => (h q).2.2⟩,
    fun h q => ⟨(h.1 q).1, (h.1 q).2, h.2 q⟩⟩

/-- A cycle of a permutation shifting the blocks meets every block. -/
lemma exists_mem_block {π : Equiv.Perm (Q p n)} (hπ : ∀ q, (π q).1 = q.1 + 1) {C : Finset (Q p n)}
    (hC : C ∈ cycleSets π) (j : Fin (n + 1)) : ∃ q ∈ C, q.1 = j := by
  obtain ⟨q₀, rfl⟩ := mem_cycleSets.1 hC
  have hpow : ∀ k : ℕ, ((π ^ k) q₀).1 = q₀.1 + (k : Fin (n + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hπ, ih, Nat.cast_succ, add_assoc]
  refine ⟨(π ^ (j - q₀.1).val) q₀, mem_cycleSet.2 ⟨(j - q₀.1).val, by simp⟩, ?_⟩
  rw [hpow, Fin.cast_val_eq_self]; abel

variable (z : Fin (n + 1) → Bool)

/-- The gauge group: relabellings trivial on the blocks next to a zero. -/
def gauge : Subgroup (Fin (n + 1) → Equiv.Perm (ZMod p)) where
  carrier := {g | ∀ i, (z i = true ∨ z (i + 1) = true) → g i = 1}
  mul_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  one_mem' i _ := rfl
  inv_mem' {a} ha i hi := by simp [ha i hi]

lemma vpi_conj {π : Equiv.Perm (Q p n)} (hπ : Vpi z π) (g : gauge z) : Vpi z (gam g.1 * π * (gam g.1)⁻¹) := by
  intro q
  have hinv : (gam g.1)⁻¹ q = (q.1, (g.1 q.1)⁻¹ q.2) := by
    rw [Equiv.Perm.inv_eq_iff_eq]; simp
  obtain ⟨h1, h2⟩ := hπ ((gam g.1)⁻¹ q)
  rw [hinv] at h1 h2
  simp only [Equiv.Perm.mul_apply, hinv, gam_apply]
  refine ⟨h1, fun hz1 => ?_⟩
  have hgi : g.1 q.1 = 1 := g.2 q.1 (Or.inr hz1)
  rw [h1] at *
  have hgi1 : g.1 (q.1 + 1) = 1 := g.2 (q.1 + 1) (Or.inl hz1)
  rw [hgi1, h2 hz1, hgi]; simp

lemma gauge_free {π : Equiv.Perm (Q p n)} (hπ : Vpi z π) {i₀ : Fin (n + 1)} (hi₀ : z i₀ = true) (g : gauge z)
    (h : gam g.1 * π * (gam g.1)⁻¹ = π) : g = 1 := by
  have hc : gam g.1 * π = π * gam g.1 := by
    calc gam g.1 * π = gam g.1 * π * (gam g.1)⁻¹ * gam g.1 := by group
      _ = π * gam g.1 := by rw [h]
  have hstep : ∀ i, g.1 i = 1 → g.1 (i + 1) = 1 := by
    intro i hi
    ext c
    obtain ⟨b, hb⟩ : ∃ b, (π (i, b)).2 = c := by
      have hsurj : Function.Surjective fun b : ZMod p => (π (i, b)).2 := by
        refine Finite.injective_iff_surjective.1 fun b b' hbb => ?_
        have : π (i, b) = π (i, b') := Prod.ext (by rw [(hπ _).1, (hπ _).1]) hbb
        simpa using π.injective this
      exact hsurj c
    have := congrArg (fun P : Equiv.Perm (Q p n) => (P (i, b)).2) hc
    simp only [Equiv.Perm.mul_apply, gam_apply, hi, Equiv.Perm.one_apply, (hπ _).1] at this
    rw [← hb, this]; rfl
  have hall : ∀ k : ℕ, g.1 (i₀ + (k : Fin (n + 1))) = 1 := by
    intro k
    induction k with
    | zero => simpa using g.2 i₀ (Or.inl hi₀)
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact hstep _ ih
  ext1
  funext i
  have := hall (i - i₀).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at this

/-- The valid class permutations with three cycles. -/
abbrev Xz := {π : Equiv.Perm (Q p n) // Vpi z π ∧ numCycles π = 3}

instance : MulAction (gauge (p := p) z) (Xz (p := p) z) where
  smul g π := ⟨gam g.1 * π.1 * (gam g.1)⁻¹, vpi_conj z π.2.1 g, by rw [numCycles_conj]; exact π.2.2⟩
  one_smul π := Subtype.ext (by show gam 1 * π.1 * (gam 1)⁻¹ = π.1; simp [gam_one])
  mul_smul g h π := Subtype.ext (by
    show gam (g.1 * h.1) * π.1 * (gam (g.1 * h.1))⁻¹ = gam g.1 * (gam h.1 * π.1 * (gam h.1)⁻¹) * (gam g.1)⁻¹
    rw [gam_mul]; group)

lemma card_gauge_dvd {i₀ : Fin (n + 1)} (hi₀ : z i₀ = true) :
    Nat.card (gauge (p := p) z) ∣ Nat.card (Xz (p := p) z) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    MulAction.card_eq_sum_card_group_div_card_stabilizer (gauge (p := p) z) (Xz (p := p) z)]
  refine dvd_sum fun ω _ => ?_
  have h1 : Fintype.card (MulAction.stabilizer (gauge (p := p) z) ω.out) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨1, fun ⟨g, hg⟩ => ?_⟩
    rw [MulAction.mem_stabilizer_iff] at hg
    have := gauge_free z ω.out.2.1 hi₀ g (congrArg Subtype.val hg)
    simp [this]
  rw [h1, Nat.div_one]

lemma card_gauge : Nat.card (gauge (p := p) z) =
    (p !) ^ #(univ.filter fun i : Fin (n + 1) => ¬ (z i = true ∨ z (i + 1) = true)) := by
  classical
  set S := univ.filter fun i : Fin (n + 1) => ¬ (z i = true ∨ z (i + 1) = true)
  have hS : ∀ i, i ∈ S ↔ ¬ (z i = true ∨ z (i + 1) = true) := fun i => by simp only [S, mem_filter, mem_univ, true_and]
  have e : (gauge (p := p) z) ≃ (S → Equiv.Perm (ZMod p)) :=
    { toFun := fun g i => g.1 i.1
      invFun := fun f => ⟨fun i => if h : i ∈ S then f ⟨i, h⟩ else 1, fun i hi => by
        have : i ∉ S := fun h => (hS i).1 h hi
        simp [this]⟩
      left_inv := fun g => by
        ext1; funext i
        by_cases h : i ∈ S
        · simp [h]
        · have : z i = true ∨ z (i + 1) = true := by_contra fun h' => h ((hS i).2 h')
          simp [h, g.2 i this]
      right_inv := fun f => by funext i; simp [i.2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm, ZMod.card, Fintype.card_coe]

/-- **Lines with zero coordinates.** If `z` marks a nonempty set of pairwise non-adjacent blocks, then `p^m` divides
the number of valid pairs with three cycles of nonzero sums. -/
lemma pow_dvd_card_valid {i₀ : Fin (n + 1)} (hi₀ : z i₀ = true)
    (hp5 : 5 ≤ p) :
    p ^ (n + 1) ∣ #{πd : Equiv.Perm (Q p n) × (Q p n → ZMod p) | Valid z πd.1 πd.2 ∧ numCycles πd.1 = 3 ∧
        ∀ C ∈ cycleSets πd.1, ∑ q ∈ C, πd.2 q ≠ 0} := by
  classical
  set F : Finset (Q p n) := univ.filter fun q => z (q.1 + 1) = true
  set d₀ : Q p n → ZMod p := fun q => if z q.1 then 0 else q.2
  set zc := #(univ.filter fun i : Fin (n + 1) => z i = true)
  have hfib : #{πd : Equiv.Perm (Q p n) × (Q p n → ZMod p) | Valid z πd.1 πd.2 ∧ numCycles πd.1 = 3 ∧
        ∀ C ∈ cycleSets πd.1, ∑ q ∈ C, πd.2 q ≠ 0} =
      Nat.card (Xz (p := p) z) * (p ^ (#F - 3) * (p - 1) ^ 3) := by
    rw [card_filter, Fintype.sum_prod_type]
    have hπ : ∀ π : Equiv.Perm (Q p n), (∑ d : Q p n → ZMod p,
        if Valid z π d ∧ numCycles π = 3 ∧ ∀ C ∈ cycleSets π, ∑ q ∈ C, d q ≠ 0 then 1 else 0) =
        if Vpi z π ∧ numCycles π = 3 then p ^ (#F - 3) * (p - 1) ^ 3 else 0 := by
      intro π
      rw [← card_filter]
      split_ifs with h
      · obtain ⟨hv, h3⟩ := h
        have hmeet : ∀ C ∈ cycleSets π, ∃ q ∈ C, q ∈ F := by
          intro C hC
          obtain ⟨q, hqC, hq⟩ := exists_mem_block (fun q => (hv q).1) hC (i₀ - 1)
          exact ⟨q, hqC, by simp [F, hq, hi₀]⟩
        have := card_disp π _ F rfl d₀ hmeet
        rw [← numCycles_eq_card_cycleSets, h3] at this
        rw [← this]
        congr 1
        ext d
        simp only [mem_filter, mem_univ, true_and, valid_iff, hv, h3]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun q hq => h1 q (by simpa [F] using hq), h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun q hq => h1 q (by simp [F, hq]), h2⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro d _ hd
        exact h ⟨((valid_iff z π d).1 hd.1).1, hd.2.1⟩
    rw [sum_congr rfl fun π _ => hπ π, ← sum_filter, sum_const, smul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hfib]
  -- the gauge group
  set k := #(univ.filter fun i : Fin (n + 1) => ¬ (z i = true ∨ z (i + 1) = true))
  have hk : p ^ k ∣ Nat.card (Xz (p := p) z) := by
    refine dvd_trans ?_ (card_gauge_dvd z hi₀)
    rw [card_gauge]
    exact pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.out.pos le_rfl) k
  -- the counts
  have hF : #F = p * zc := by
    have h1 : #F = p * #(univ.filter fun i : Fin (n + 1) => z (i + 1) = true) := by
      rw [card_filter, Fintype.sum_prod_type, card_filter, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [ZMod.card]
    have h2 : #(univ.filter fun i : Fin (n + 1) => z (i + 1) = true) = zc := by
      refine card_nbij (· + 1) (fun i hi => by simpa using hi) (fun i _ j _ h => add_right_cancel h) ?_
      intro j hj
      exact ⟨j - 1, by simpa using hj, by simp⟩
    rw [h1, h2]
  have hzc : 1 ≤ zc := card_pos.2 ⟨i₀, by simp [hi₀]⟩
  have hkz : n + 1 ≤ k + 2 * zc := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
      (fun i => ¬ (z i = true ∨ z (i + 1) = true))
    simp only [card_univ, Fintype.card_fin, not_not] at h1
    have h2 : #(univ.filter fun i : Fin (n + 1) => z i = true ∨ z (i + 1) = true) ≤ zc + zc := by
      calc _ ≤ #((univ.filter fun i : Fin (n + 1) => z i = true) ∪ univ.filter fun i => z (i + 1) = true) :=
            card_le_card (fun i hi => by simpa [mem_union] using hi)
        _ ≤ _ := card_union_le _ _
        _ = zc + zc := by
          congr 1
          refine card_nbij (· + 1) (fun i hi => by simpa using hi) (fun i _ j _ h => add_right_cancel h) ?_
          intro j hj
          exact ⟨j - 1, by simpa using hj, by simp⟩
    omega
  have hexp : n + 1 ≤ k + (#F - 3) := by
    rw [hF]
    have : 5 * zc ≤ p * zc := Nat.mul_le_mul_right _ hp5
    omega
  calc p ^ (n + 1) ∣ p ^ (k + (#F - 3)) := pow_dvd_pow p hexp
    _ = p ^ k * p ^ (#F - 3) := pow_add _ _ _
    _ ∣ Nat.card (Xz (p := p) z) * (p ^ (#F - 3) * (p - 1) ^ 3) := by
      rw [← mul_assoc]; exact Dvd.dvd.mul_right (mul_dvd_mul_right hk _) _

lemma perm_inv_apply_self {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-! ### The canonical block permutation -/

/-- The block permutation with identities between consecutive blocks and `σ` from the last block to block `0`. -/
def piC (σ : Equiv.Perm (ZMod p)) : Equiv.Perm (Q p n) where
  toFun q := (q.1 + 1, if q.1 + 1 = 0 then σ q.2 else q.2)
  invFun q := (q.1 - 1, if q.1 = 0 then σ⁻¹ q.2 else q.2)
  left_inv q := by
    obtain ⟨i, c⟩ := q
    by_cases h : i + 1 = 0
    · simp [h, (eq_neg_of_add_eq_zero_left h).symm]
    · simp [h]
  right_inv q := by
    obtain ⟨i, c⟩ := q
    by_cases h : i = 0 <;> simp [h]

@[simp] lemma piC_apply (σ : Equiv.Perm (ZMod p)) (q : Q p n) :
    piC σ q = (q.1 + 1, if q.1 + 1 = 0 then σ q.2 else q.2) := rfl

lemma sameCycle_piC_zero (σ : Equiv.Perm (ZMod p)) (i : Fin (n + 1)) (c : ZMod p) :
    (piC σ).SameCycle (0, c) (i, c) := by
  induction i using Fin.induction with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ j ih =>
    refine ih.trans ⟨1, ?_⟩
    simp [Fin.coeSucc_eq_succ, Fin.succ_ne_zero]

lemma sameCycle_piC_iff (σ : Equiv.Perm (ZMod p)) (x y : Q p n) :
    (piC σ).SameCycle x y ↔ σ.SameCycle x.2 y.2 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, piC_apply]
      split_ifs
      · exact ih.trans ⟨1, by simp⟩
      · exact ih
  · intro h
    have hstep : ∀ c, (piC σ).SameCycle ((0 : Fin (n + 1)), c) (0, σ c) := by
      intro c
      refine (sameCycle_piC_zero σ (Fin.last n) c).trans ⟨1, ?_⟩
      simp [Fin.last_add_one]
    have hpow : ∀ (k : ℕ) c, (piC σ).SameCycle ((0 : Fin (n + 1)), c) (0, (σ ^ k) c) := by
      intro k
      induction k with
      | zero => intro c; exact Equiv.Perm.SameCycle.refl _ _
      | succ k ih => intro c; rw [pow_succ', Equiv.Perm.mul_apply]; exact (ih c).trans (hstep _)
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have h1 := (sameCycle_piC_zero σ x.1 x.2).symm
    have h2 := hpow k x.2
    rw [hk] at h2
    exact h1.trans (h2.trans (sameCycle_piC_zero σ y.1 y.2))

lemma cycleSet_piC (σ : Equiv.Perm (ZMod p)) (q : Q p n) :
    cycleSet (piC σ) q = (univ : Finset (Fin (n + 1))) ×ˢ cycleSet σ q.2 := by
  ext x
  simp [mem_cycleSet, sameCycle_piC_iff]

lemma cycleSets_piC (σ : Equiv.Perm (ZMod p)) :
    cycleSets (piC σ : Equiv.Perm (Q p n)) = (cycleSets σ).image fun C => (univ : Finset (Fin (n + 1))) ×ˢ C := by
  ext D
  simp only [mem_cycleSets, mem_image]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨cycleSet σ q.2, ⟨q.2, rfl⟩, (cycleSet_piC σ q).symm⟩
  · rintro ⟨C, ⟨c, rfl⟩, rfl⟩; exact ⟨(0, c), cycleSet_piC σ _⟩

/-! ### Block permutations as gauge transforms of the canonical ones -/

/-- The block permutations: `π` maps block `i` to block `i + 1`. -/
abbrev BSset (p n : ℕ) [Fact p.Prime] := univ.filter fun π : Equiv.Perm (Q p n) => ∀ q, (π q).1 = q.1 + 1

lemma card_BSset : #(BSset p n) = (p !) ^ (n + 1) := by
  classical
  have e : {π : Equiv.Perm (Q p n) // ∀ q, (π q).1 = q.1 + 1} ≃ (Fin (n + 1) → Equiv.Perm (ZMod p)) :=
    { toFun := fun π i => Equiv.ofBijective (fun c => (π.1 (i, c)).2) (Finite.injective_iff_bijective.1
        fun c c' h => by
          have : π.1 (i, c) = π.1 (i, c') := Prod.ext (by rw [π.2, π.2]) h
          simpa using π.1.injective this)
      invFun := fun f => ⟨Equiv.prodShear (Equiv.addRight 1) f, fun q => rfl⟩
      left_inv := fun π => by
        ext1; ext1 q
        refine Prod.ext ?_ rfl
        simp [π.2 q]
      right_inv := fun f => by funext i; ext c; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_perm, ZMod.card,
    Fintype.card_fin]

/-- The gauge transform of the canonical block permutation, with `g_0 = 1`. -/
def gpi (x : Equiv.Perm (ZMod p) × (Fin n → Equiv.Perm (ZMod p))) : Equiv.Perm (Q p n) :=
  (gam (Fin.cons 1 x.2 : Fin (n + 1) → Equiv.Perm (ZMod p))).permCongr (piC x.1)

lemma gpi_apply (x : Equiv.Perm (ZMod p) × (Fin n → Equiv.Perm (ZMod p))) (q : Q p n) :
    gpi x q = (q.1 + 1, (Fin.cons 1 x.2 : Fin (n + 1) → Equiv.Perm (ZMod p)) (q.1 + 1)
      (if q.1 + 1 = 0 then x.1 (((Fin.cons 1 x.2 : Fin (n + 1) → Equiv.Perm (ZMod p)) q.1)⁻¹ q.2)
        else ((Fin.cons 1 x.2 : Fin (n + 1) → Equiv.Perm (ZMod p)) q.1)⁻¹ q.2)) := by
  have hinv : ∀ (g : Fin (n + 1) → Equiv.Perm (ZMod p)) (q : Q p n), (gam g).symm q = (q.1, (g q.1)⁻¹ q.2) := by
    intro g q; rw [Equiv.symm_apply_eq]; simp
  simp only [gpi, Equiv.permCongr_apply, hinv, piC_apply, gam_apply]

lemma gpi_mem (x : Equiv.Perm (ZMod p) × (Fin n → Equiv.Perm (ZMod p))) : gpi x ∈ BSset p n := by
  simp only [mem_filter, mem_univ, true_and]
  intro q; rw [gpi_apply]

lemma gpi_injective : Function.Injective (gpi (p := p) (n := n)) := by
  intro x y h
  have hev : ∀ q : Q p n, gpi x q = gpi y q := fun q => by rw [h]
  -- the gauges agree
  have hg : ∀ i : Fin (n + 1), (Fin.cons 1 x.2 : Fin (n + 1) → Equiv.Perm (ZMod p)) i =
      (Fin.cons 1 y.2 : Fin (n + 1) → Equiv.Perm (ZMod p)) i := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      ext c
      have := hev (j.castSucc, (Fin.cons 1 x.2 : Fin (n + 1) → Equiv.Perm (ZMod p)) j.castSucc c)
      rw [gpi_apply, gpi_apply] at this
      simp only [Fin.coeSucc_eq_succ, Fin.succ_ne_zero, ite_false, Prod.mk.injEq, true_and] at this
      rw [← ih, perm_inv_apply_self] at this
      exact this
  have hg' : x.2 = y.2 := by
    funext i
    simpa using hg i.succ
  have hσ : x.1 = y.1 := by
    ext c
    have := hev (Fin.last n, (Fin.cons 1 x.2 : Fin (n + 1) → Equiv.Perm (ZMod p)) (Fin.last n) c)
    rw [gpi_apply, gpi_apply] at this
    simp only [Fin.last_add_one, ite_true, Prod.mk.injEq, true_and] at this
    rw [← hg (Fin.last n), perm_inv_apply_self] at this
    simpa using this
  exact Prod.ext hσ hg'

lemma prod_univ_injective : Function.Injective fun C : Finset (ZMod p) => (univ : Finset (Fin (n + 1))) ×ˢ C := by
  intro C D h
  ext c
  have := congrArg (fun S => ((0 : Fin (n + 1)), c) ∈ S) h
  simpa using this

lemma numCycles_gpi (x : Equiv.Perm (ZMod p) × (Fin n → Equiv.Perm (ZMod p))) :
    numCycles (gpi x) = numCycles x.1 := by
  rw [gpi, numCycles_permCongr, numCycles_eq_card_cycleSets, numCycles_eq_card_cycleSets, cycleSets_piC,
    card_image_of_injective _ prod_univ_injective]

lemma sums_gpi (x : Equiv.Perm (ZMod p) × (Fin n → Equiv.Perm (ZMod p))) :
    (∀ D ∈ cycleSets (gpi x), ∑ q ∈ D, q.2 ≠ 0) ↔
      ∀ C ∈ cycleSets x.1, ∑ c ∈ C, c + ∑ i, ∑ c ∈ C, x.2 i c ≠ 0 := by
  have hsum : ∀ C : Finset (ZMod p), ∑ q ∈ ((univ : Finset (Fin (n + 1))) ×ˢ C).map
      (gam (Fin.cons 1 x.2 : Fin (n + 1) → Equiv.Perm (ZMod p))).toEmbedding, q.2 =
      ∑ c ∈ C, c + ∑ i, ∑ c ∈ C, x.2 i c := by
    intro C
    rw [sum_map, sum_product, Fin.sum_univ_succ]
    simp
  rw [gpi, cycleSets_permCongr, cycleSets_piC]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hsum]

variable (p n) in
/-- `Ω`: the pairs `(σ, g)` of a permutation with three cycles and a gauge with nonzero total sums. -/
noncomputable def OmegaN : ℕ := #{x : Equiv.Perm (ZMod p) × (Fin n → Equiv.Perm (ZMod p)) |
  numCycles x.1 = 3 ∧ ∀ C ∈ cycleSets x.1, ∑ c ∈ C, c + ∑ i, ∑ c ∈ C, x.2 i c ≠ 0}

lemma card_BS_three : #{π : Equiv.Perm (Q p n) | Vpi (fun _ => false) π ∧ numCycles π = 3 ∧
    ∀ C ∈ cycleSets π, ∑ q ∈ C, q.2 ≠ 0} = OmegaN p n := by
  classical
  have hsurj : ∀ π ∈ BSset p n, ∃ x, gpi x = π := by
    have := surj_on_of_inj_on_of_card_le (s := univ) (t := BSset p n)
      (fun x _ => gpi x) (fun x _ => gpi_mem x) (fun x _ y _ h => gpi_injective h)
      (by rw [card_BSset, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, ZMod.card,
        Fintype.card_fin, pow_succ'])
    intro π hπ
    obtain ⟨x, -, hx⟩ := this π hπ
    exact ⟨x, hx.symm⟩
  symm
  refine card_bij (fun x _ => gpi x) ?_ (fun x _ y _ h => gpi_injective h) ?_
  · intro x hx
    obtain ⟨h3, hs⟩ := (mem_filter.1 hx).2
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun q => ⟨(mem_filter.1 (gpi_mem x)).2 q, by simp⟩, by rw [numCycles_gpi, h3], (sums_gpi x).2 hs⟩
  · intro π hπ
    obtain ⟨hv, h3, hs⟩ := (mem_filter.1 hπ).2
    obtain ⟨x, rfl⟩ := hsurj π (by simp only [mem_filter, mem_univ, true_and]; exact fun q => (hv q).1)
    refine ⟨x, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by rw [← numCycles_gpi, h3], (sums_gpi x).1 hs⟩

section Conv

open InvAux

/-! ### Convolution of the affine counts -/

/-- The block sums `(s(S_0), s(S_1))` of an ordered partition. -/
def Svec (l : ZMod p → Fin 3) : ZMod p × ZMod p := (ss l 0, ss l 1)

/-- Three nonzero total sums. -/
def good (s : ZMod p × ZMod p) : Prop := s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ s.1 + s.2 ≠ 0

instance : DecidablePred (good (p := p)) := fun s => by unfold good; infer_instance

/-- The `m`-fold convolution of `N_k`. -/
noncomputable def Npow (k : ℕ × ℕ) : ℕ → ZMod p × ZMod p → ℤ
  | 0, σ => if σ = 0 then 1 else 0
  | m + 1, σ => ∑ s, (Ncount k s : ℤ) * Npow k m (σ - s)

lemma conv_step (k : ℕ × ℕ) (m : ℕ) (Φ : ZMod p × ZMod p → ℤ) :
    ∑ s, (Ncount k s : ℤ) * ∑ σ, Npow k m σ * Φ (s + σ) = ∑ τ, Npow k (m + 1) τ * Φ τ := by
  have h : ∑ τ, Npow k (m + 1) τ * Φ τ = ∑ s, ∑ τ, (Ncount k s : ℤ) * Npow k m (τ - s) * Φ τ := by
    simp only [Npow, sum_mul]; rw [sum_comm]
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun σ => by simp [mul_assoc])

/-- The permutations `x` with `l ∘ x = l'` are the bijections between the fibres. -/
lemma card_comp_eq (l l' : ZMod p → Fin 3) :
    #{x : Equiv.Perm (ZMod p) | ∀ a, l (x a) = l' a} =
      if ∀ j, kk l' j = kk l j then ∏ j, (kk l j)! else 0 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (equivOverEquiv l' l), Fintype.card_pi]
  have hk : ∀ (f : ZMod p → Fin 3) j, Fintype.card {a // f a = j} = kk f j := fun f j => by
    rw [Fintype.card_subtype]; rfl
  simp only [card_equiv_eq, hk]
  split_ifs with h
  · exact prod_congr rfl fun j _ => by simp [h j]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact prod_eq_zero (mem_univ j) (ite_eq_right_iff.2 fun h' => absurd h' hj)

lemma kk_two (l : ZMod p → Fin 3) : kk l 2 = p - kk l 0 - kk l 1 := by
  have := sum_kk l; rw [Fin.sum_univ_three] at this; omega

lemma sum_Ncount_mul (k : ℕ × ℕ) (Ψ : ZMod p × ZMod p → ℤ) :
    ∑ s, (Ncount k s : ℤ) * Ψ s = ∑ l ∈ univ.filter (fun l : ZMod p → Fin 3 => kk l 0 = k.1 ∧ kk l 1 = k.2),
      Ψ (Svec l) := by
  rw [← sum_fiberwise (s := univ.filter (fun l : ZMod p → Fin 3 => kk l 0 = k.1 ∧ kk l 1 = k.2))
    (g := Svec) (f := fun l => Ψ (Svec l))]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2], sum_const, nsmul_eq_mul, Ncount, filter_filter]
  congr 2
  congr 1
  ext l
  simp [phi, Svec, Prod.ext_iff, and_assoc]

/-- Summing over the relabellings of one layer. -/
lemma sum_perm_Svec (l : ZMod p → Fin 3) (Ψ : ZMod p × ZMod p → ℤ) :
    ∑ x : Equiv.Perm (ZMod p), Ψ (Svec (l ∘ ⇑x⁻¹)) =
      ((∏ j, (kk l j)! : ℕ) : ℤ) * ∑ s, (Ncount (kk l 0, kk l 1) s : ℤ) * Ψ s := by
  rw [show ∑ x : Equiv.Perm (ZMod p), Ψ (Svec (l ∘ ⇑x⁻¹)) = ∑ x : Equiv.Perm (ZMod p), Ψ (Svec (l ∘ ⇑x)) from
    Fintype.sum_equiv (Equiv.inv _) _ _ (fun x => rfl)]
  rw [← sum_fiberwise (s := univ) (g := fun x : Equiv.Perm (ZMod p) => l ∘ ⇑x) (f := fun x => Ψ (Svec (l ∘ ⇑x)))]
  rw [sum_Ncount_mul, mul_sum, ← sum_filter_add_sum_filter_not univ
    (fun l' : ZMod p → Fin 3 => kk l' 0 = kk l 0 ∧ kk l' 1 = kk l 1)]
  have hrest : ∑ l' ∈ univ.filter (fun l' : ZMod p → Fin 3 => ¬ (kk l' 0 = kk l 0 ∧ kk l' 1 = kk l 1)),
      ∑ x ∈ univ.filter (fun x : Equiv.Perm (ZMod p) => l ∘ ⇑x = l'), Ψ (Svec (l ∘ ⇑x)) = 0 := by
    refine sum_eq_zero fun l' hl' => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
    have hc : #(univ.filter fun x : Equiv.Perm (ZMod p) => l ∘ ⇑x = l') = 0 := by
      have := card_comp_eq l l'
      rw [ite_eq_right (fun h => (mem_filter.1 hl').2 ⟨h 0, h 1⟩)] at this
      rw [← this]; congr 1; ext x; simp [funext_iff]
    simp [hc]
  rw [hrest, add_zero]
  refine sum_congr rfl fun l' hl' => ?_
  obtain ⟨h0, h1⟩ := (mem_filter.1 hl').2
  have hall : ∀ j, kk l' j = kk l j := by
    intro j; fin_cases j
    · exact h0
    · exact h1
    · simp only [Fin.reduceFinMk]; rw [kk_two, kk_two, h0, h1]
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  congr 1
  have := card_comp_eq l l'
  rw [ite_eq_left hall] at this
  rw [← this]; congr 2; ext x; simp [funext_iff]

/-- Summing over the gauges of `n` layers gives the `n`-fold convolution. -/
lemma sum_gauge (l : ZMod p → Fin 3) : ∀ (m : ℕ) (Φ : ZMod p × ZMod p → ℤ),
    ∑ g : Fin m → Equiv.Perm (ZMod p), Φ (∑ i, Svec (l ∘ ⇑(g i)⁻¹)) =
      ((∏ j, (kk l j)! : ℕ) : ℤ) ^ m * ∑ σ, Npow (kk l 0, kk l 1) m σ * Φ σ := by
  intro m
  induction m with
  | zero =>
    intro Φ
    simp [Npow]
  | succ m ih =>
    intro Φ
    rw [← (Fin.consEquiv fun _ => Equiv.Perm (ZMod p)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h1 : ∀ x : Equiv.Perm (ZMod p), ∑ g' : Fin m → Equiv.Perm (ZMod p),
        Φ (Svec (l ∘ ⇑x⁻¹) + ∑ i, Svec (l ∘ ⇑(g' i)⁻¹)) =
        ((∏ j, (kk l j)! : ℕ) : ℤ) ^ m * ∑ σ, Npow (kk l 0, kk l 1) m σ * Φ (Svec (l ∘ ⇑x⁻¹) + σ) :=
      fun x => ih (fun σ => Φ (Svec (l ∘ ⇑x⁻¹) + σ))
    rw [sum_congr rfl fun x _ => h1 x, ← mul_sum,
      sum_perm_Svec l (fun s => ∑ σ, Npow (kk l 0, kk l 1) m σ * Φ (s + σ)), conv_step]
    ring

/-- The cycle weight `w_k = (k_1-1)! (k_2-1)! (k_3-1)!`. -/
def wk (p : ℕ) (k : ℕ × ℕ) : ℤ := ((k.1 - 1)! * (k.2 - 1)! * (p - k.1 - k.2 - 1)! : ℕ)

/-- `k! = k_1! k_2! k_3!`. -/
def kf (p : ℕ) (k : ℕ × ℕ) : ℤ := (k.1 ! * k.2 ! * (p - k.1 - k.2)! : ℕ)

lemma surj_iff_mem_Kset (l : ZMod p → Fin 3) :
    Function.Surjective l ↔ (kk l 0, kk l 1) ∈ Kset p := by
  have h3 := sum_kk l
  rw [Fin.sum_univ_three] at h3
  have hpos : ∀ j, (∃ x, l x = j) ↔ 1 ≤ kk l j := fun j => by
    rw [kk, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, filter_eq_empty_iff]
    constructor
    · rintro ⟨x, hx⟩ h; exact h (mem_univ x) hx
    · intro h; by_contra hne; push Not at hne; exact h (fun x _ => hne x)
  simp only [Kset, mem_filter, mem_product, mem_range]
  constructor
  · intro hs
    have := (hpos 0).1 (hs 0); have := (hpos 1).1 (hs 1); have := (hpos 2).1 (hs 2)
    omega
  · rintro ⟨-, h0, h1, h2⟩ j
    fin_cases j
    · exact (hpos 0).2 h0
    · exact (hpos 1).2 h1
    · exact (hpos 2).2 (by omega)

lemma ss_comp_inv (l : ZMod p → Fin 3) (g : Equiv.Perm (ZMod p)) (j : Fin 3) :
    ss (l ∘ ⇑g⁻¹) j = ∑ c ∈ univ.filter (fun c => l c = j), g c := by
  simp only [ss, Function.comp_apply, Equiv.Perm.inv_def]
  rw [filter_comp_symm, sum_map]
  rfl

/-- **The count of the fixed routings as a convolution.** -/
theorem six_OmegaN (hp2 : p ≠ 2) :
    6 * (OmegaN p n : ℤ) = ∑ k ∈ Kset p, wk p k * kf p k ^ n *
      ∑ σ : ZMod p × ZMod p, Npow k (n + 1) σ * (if good σ then 1 else 0) := by
  classical
  set hg : (Fin n → Equiv.Perm (ZMod p)) → Finset (ZMod p) → ℤ := fun g C =>
    if ∑ c ∈ C, c + ∑ i, ∑ c ∈ C, g i c ≠ 0 then 1 else 0
  -- (c1)
  have hc1 : (OmegaN p n : ℤ) = ∑ g : Fin n → Equiv.Perm (ZMod p),
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (ZMod p) => numCycles σ = 3), ∏ C ∈ cycleSets σ, hg g C := by
    rw [OmegaN, card_filter, Nat.cast_sum, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    simp only [hg, prod_boole]
    split_ifs <;> simp_all
  -- (c3)
  have hc3 : ∀ (g : Fin n → Equiv.Perm (ZMod p)) (l : ZMod p → Fin 3),
      ∏ j : Fin 3, (((#{x | l x = j} - 1)! : ℕ) : ℤ) * hg g {x | l x = j} =
        (((kk l 0 - 1)! * (kk l 1 - 1)! * (kk l 2 - 1)! : ℕ) : ℤ) *
          (if good (Svec l + ∑ i, Svec (l ∘ ⇑(g i)⁻¹)) then 1 else 0) := by
    intro g l
    have hA : ∀ j, ∑ c ∈ ({x | l x = j} : Finset (ZMod p)), c + ∑ i, ∑ c ∈ ({x | l x = j} : Finset (ZMod p)), g i c =
        ss l j + ∑ i, ss (l ∘ ⇑(g i)⁻¹) j := fun j => by simp only [ss_comp_inv]; rfl
    have h2 : ss l 2 + ∑ i, ss (l ∘ ⇑(g i)⁻¹) 2 = -((ss l 0 + ∑ i, ss (l ∘ ⇑(g i)⁻¹) 0) +
        (ss l 1 + ∑ i, ss (l ∘ ⇑(g i)⁻¹) 1)) := by
      have e1 := sum_ss hp2 l
      have e2 : ∀ i, ∑ j, ss (l ∘ ⇑(g i)⁻¹) j = 0 := fun i => sum_ss hp2 _
      rw [Fin.sum_univ_three] at e1
      have e3 : ∑ i, (ss (l ∘ ⇑(g i)⁻¹) 0 + ss (l ∘ ⇑(g i)⁻¹) 1 + ss (l ∘ ⇑(g i)⁻¹) 2) = 0 :=
        sum_eq_zero fun i _ => by rw [← Fin.sum_univ_three]; exact e2 i
      rw [sum_add_distrib, sum_add_distrib] at e3
      linear_combination e1 + e3
    rw [Fin.prod_univ_three]
    simp only [hg, hA, kk]
    rw [h2]
    simp only [good, Svec, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, ne_eq, neg_eq_zero]
    push_cast
    split_ifs <;> simp_all
  -- (c2) and the gauge sums
  have hsix : 6 * (OmegaN p n : ℤ) = ∑ l ∈ univ.filter (fun l : ZMod p → Fin 3 => Function.Surjective l),
      (((kk l 0 - 1)! * (kk l 1 - 1)! * (kk l 2 - 1)! : ℕ) : ℤ) *
        ((((∏ j, (kk l j)! : ℕ) : ℤ)) ^ n * ∑ σ : ZMod p × ZMod p, Npow (kk l 0, kk l 1) n σ *
          (if good (Svec l + σ) then 1 else 0)) := by
    rw [hc1, mul_sum]
    simp_rw [sum_numCycles_three (R := ℤ) (β := ZMod p), hc3]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_sum, sum_gauge l n (fun σ => if good (Svec l + σ) then 1 else 0)]
  rw [hsix, ← sum_fiberwise_of_maps_to (g := fun l : ZMod p → Fin 3 => (kk l 0, kk l 1)) (t := Kset p)
    (fun l hl => (surj_iff_mem_Kset l).1 (mem_filter.1 hl).2)]
  refine sum_congr rfl fun k hk => ?_
  have hfilt : (univ.filter (fun l : ZMod p → Fin 3 => Function.Surjective l)).filter
      (fun l => (kk l 0, kk l 1) = k) = univ.filter (fun l : ZMod p → Fin 3 => kk l 0 = k.1 ∧ kk l 1 = k.2) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨(surj_iff_mem_Kset l).2 ?_, h⟩
      have : ((kk l 0, kk l 1) : ℕ × ℕ) = k := Prod.ext h.1 h.2
      rw [this]; exact hk
  rw [hfilt]
  have hl : ∀ l ∈ univ.filter (fun l : ZMod p → Fin 3 => kk l 0 = k.1 ∧ kk l 1 = k.2),
      (((kk l 0 - 1)! * (kk l 1 - 1)! * (kk l 2 - 1)! : ℕ) : ℤ) *
        ((((∏ j, (kk l j)! : ℕ) : ℤ)) ^ n * ∑ σ : ZMod p × ZMod p, Npow (kk l 0, kk l 1) n σ *
          (if good (Svec l + σ) then 1 else 0)) =
      wk p k * kf p k ^ n * ∑ σ : ZMod p × ZMod p, Npow k n σ * (if good (Svec l + σ) then 1 else 0) := by
    intro l hl
    obtain ⟨h0, h1⟩ := (mem_filter.1 hl).2
    have h2 : kk l 2 = p - k.1 - k.2 := by rw [kk_two, h0, h1]
    rw [Fin.prod_univ_three, h0, h1, h2, wk, kf, Prod.mk.eta]
    push_cast; ring
  rw [sum_congr rfl hl, ← mul_sum, ← sum_Ncount_mul k (fun s => ∑ σ : ZMod p × ZMod p, Npow k n σ *
    (if good (s + σ) then 1 else 0))]
  congr 1
  exact conv_step k n (fun τ => if good τ then 1 else 0)

end Conv

section ConvPow

open InvAux

/-! ### The convolution powers of a two-valued count -/

/-- The line `𝔽_p k` of the block sums. -/
def onLine (k : ℕ × ℕ) (s : ZMod p × ZMod p) : Prop := ∃ t : ZMod p, s = (t * k.1, t * k.2)

instance (k : ℕ × ℕ) : DecidablePred (onLine (p := p) k) := fun s => by unfold onLine; infer_instance

lemma onLine_sub {k : ℕ × ℕ} {s σ : ZMod p × ZMod p} (h1 : onLine k s) (h2 : onLine k σ) : onLine k (σ - s) := by
  obtain ⟨t, rfl⟩ := h1; obtain ⟨t', rfl⟩ := h2
  exact ⟨t' - t, by ext <;> simp <;> ring⟩

lemma onLine_add {k : ℕ × ℕ} {s σ : ZMod p × ZMod p} (h1 : onLine k s) (h2 : onLine k (σ - s)) : onLine k σ := by
  obtain ⟨t, ht⟩ := h1; obtain ⟨t', ht'⟩ := h2
  refine ⟨t + t', ?_⟩
  have : σ = s + (σ - s) := by abel
  rw [this, ht', ht]; ext <;> simp <;> ring

lemma card_onLine {k : ℕ × ℕ} (hk : k ∈ Kset p) : #(univ.filter (onLine (p := p) k)) = p := by
  obtain ⟨-, hk2⟩ := kk_cast_ne_zero hk
  have : univ.filter (onLine (p := p) k) = univ.image (fun t : ZMod p => (t * k.1, t * k.2)) := by
    ext s; simp [onLine, eq_comm]
  rw [this, card_image_of_injective, card_univ, ZMod.card]
  intro t t' h
  simp only [Prod.mk.injEq] at h
  exact mul_right_cancel₀ hk2 h.2

/-- `Ee m = ∑_{j<m} c^j b^{m-1-j}`, by recursion. -/
def Ee {R : Type*} [CommRing R] (b c : R) : ℕ → R
  | 0 => 0
  | m + 1 => c * Ee b c m + b ^ m

lemma Ee_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b c : R) (m : ℕ) :
    f (Ee b c m) = Ee (f b) (f c) m := by
  induction m with
  | zero => simp [Ee]
  | succ m ih => simp [Ee, ih]

lemma Ee_self {R : Type*} [CommRing R] (b : R) (m : ℕ) : Ee b b (m + 1) = (m + 1) * b ^ m := by
  induction m with
  | zero => simp [Ee]
  | succ m ih => rw [Ee, ih]; push_cast; ring

lemma Npow_formula {k : ℕ × ℕ} (hk : k ∈ Kset p) (m : ℕ) (σ : ZMod p × ZMod p) :
    Npow k (m + 1) σ = (p : ℤ) ^ m * ((Ncount k ((1, 0) : ZMod p × ZMod p) : ℤ) *
      Ee ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) - Ncount k ((1, 0) : ZMod p × ZMod p))
        ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) - Ncount k ((1, 0) : ZMod p × ZMod p) +
          p * Ncount k ((1, 0) : ZMod p × ZMod p)) (m + 1) +
      ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) - Ncount k ((1, 0) : ZMod p × ZMod p)) ^ (m + 1) *
        if onLine k σ then 1 else 0) := by
  set a : ℤ := (Ncount k ((1, 0) : ZMod p × ZMod p) : ℤ)
  set b : ℤ := (Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) - Ncount k ((1, 0) : ZMod p × ZMod p)
  have hN : ∀ s : ZMod p × ZMod p, (Ncount k s : ℤ) = a + b * if onLine k s then 1 else 0 := by
    intro s
    rw [Ncount_eq hk s]
    by_cases h : onLine k s
    · have h' : ∃ t : ZMod p, s = (t * k.1, t * k.2) := h
      simp [h, h', b, a]
    · have h' : ¬ ∃ t : ZMod p, s = (t * k.1, t * k.2) := h
      simp [h, h', a]
  have hL1 : ∑ s : ZMod p × ZMod p, (if onLine k s then (1 : ℤ) else 0) = p := by
    rw [sum_boole, card_onLine hk]
  have hL2 : ∀ σ : ZMod p × ZMod p, ∑ s : ZMod p × ZMod p, (if onLine k (σ - s) then (1 : ℤ) else 0) = p := by
    intro σ
    rw [← hL1]
    exact Fintype.sum_equiv (Equiv.subLeft σ) _ _ (fun s => by simp)
  have hL3 : ∀ σ : ZMod p × ZMod p, ∑ s : ZMod p × ZMod p,
      (if onLine k s then (1 : ℤ) else 0) * (if onLine k (σ - s) then 1 else 0) =
        p * if onLine k σ then 1 else 0 := by
    intro σ
    by_cases hσ : onLine k σ
    · rw [ite_eq_left hσ, mul_one, ← hL1]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : onLine k s
      · rw [ite_eq_left hs, ite_eq_left (onLine_sub hs hσ)]; ring
      · rw [ite_eq_right hs]; ring
    · rw [ite_eq_right hσ, mul_zero]
      refine sum_eq_zero fun s _ => ?_
      by_cases hs : onLine k s
      · rw [ite_eq_left hs, ite_eq_right (fun h => hσ (onLine_add hs h))]; ring
      · rw [ite_eq_right hs]; ring
  have hcard : ∑ _s : ZMod p × ZMod p, (1 : ℤ) = (p : ℤ) ^ 2 := by
    simp [ZMod.card, sq]
  induction m generalizing σ with
  | zero =>
    show ∑ s, (Ncount k s : ℤ) * Npow k 0 (σ - s) = _
    rw [sum_eq_single σ (fun s _ hs => by simp [Npow, sub_eq_zero, Ne.symm hs]) (by simp)]
    simp [Npow, hN σ, Ee]
  | succ m ih =>
    rw [Npow, sum_congr rfl fun s _ => by rw [hN s, ih (σ - s)]]
    have : ∀ s : ZMod p × ZMod p, (a + b * if onLine k s then 1 else 0) * ((p : ℤ) ^ m *
        (a * Ee b (b + p * a) (m + 1) + b ^ (m + 1) * if onLine k (σ - s) then 1 else 0)) =
        (p : ℤ) ^ m * (a * a * Ee b (b + p * a) (m + 1) * 1 + a * b ^ (m + 1) * (if onLine k (σ - s) then 1 else 0)
          + b * a * Ee b (b + p * a) (m + 1) * (if onLine k s then 1 else 0) +
          b ^ (m + 2) * ((if onLine k s then 1 else 0) * (if onLine k (σ - s) then 1 else 0))) := by
      intro s; ring
    rw [sum_congr rfl fun s _ => this s, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hcard, hL2, hL1, hL3]
    simp only [Ee]
    ring

lemma card_good : #(univ.filter (good (p := p))) = (p - 1) * (p - 2) := by
  rw [card_filter, Fintype.sum_prod_type]
  have h : ∀ s1 : ZMod p, ∑ s2 : ZMod p, (if good (s1, s2) then 1 else 0) = if s1 = 0 then 0 else p - 2 := by
    intro s1
    rw [← card_filter]
    split_ifs with h1
    · rw [card_eq_zero, filter_eq_empty_iff]; intro s2 _ hg; exact hg.1 h1
    · have : univ.filter (fun s2 : ZMod p => good (s1, s2)) = (univ.erase 0).erase (-s1) := by
        ext s2
        rw [mem_filter, mem_erase, mem_erase]
        simp only [good, mem_univ, true_and, and_true, ne_eq]
        constructor
        · rintro ⟨-, h2, h3⟩; exact ⟨fun h => h3 (by rw [h]; ring), h2⟩
        · rintro ⟨h3, h2⟩; exact ⟨h1, h2, fun h => h3 (by linear_combination h)⟩
      rw [this, card_erase_of_mem (by simpa using h1), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
      omega
  rw [sum_congr rfl fun s1 _ => h s1, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul]
  congr 1
  rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

lemma card_good_onLine {k : ℕ × ℕ} (hk : k ∈ Kset p) :
    #(univ.filter fun σ : ZMod p × ZMod p => onLine k σ ∧ good σ) = p - 1 := by
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  have hk12 : ((k.1 + k.2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by omega) (by omega)
  push_cast at hk12
  have : univ.filter (fun σ : ZMod p × ZMod p => onLine k σ ∧ good σ) =
      (univ.erase 0).image (fun t : ZMod p => (t * k.1, t * k.2)) := by
    ext σ
    rw [mem_filter, mem_image]
    simp only [mem_univ, true_and, mem_erase, onLine, good, and_true]
    constructor
    · rintro ⟨⟨t, rfl⟩, h1, -, -⟩
      exact ⟨t, fun ht => h1 (by rw [ht, zero_mul]), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, rfl⟩, mul_ne_zero ht hk1, mul_ne_zero ht hk2, ?_⟩
      rw [← mul_add]; exact mul_ne_zero ht hk12
  rw [this, card_image_of_injective, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  intro t t' h
  simp only [Prod.mk.injEq] at h
  exact mul_right_cancel₀ hk2 h.2

/-- The total over three nonzero sums: `p^m ((p-1)(p-2) a E + (p-1) b^{m+1})`. -/
lemma sum_Npow_good {k : ℕ × ℕ} (hk : k ∈ Kset p) (m : ℕ) :
    ∑ σ : ZMod p × ZMod p, Npow k (m + 1) σ * (if good σ then 1 else 0) =
      (p : ℤ) ^ m * ((Ncount k ((1, 0) : ZMod p × ZMod p) : ℤ) *
        Ee ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) - Ncount k ((1, 0) : ZMod p × ZMod p))
          ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) - Ncount k ((1, 0) : ZMod p × ZMod p) +
            p * Ncount k ((1, 0) : ZMod p × ZMod p)) (m + 1) * (((p - 1) * (p - 2) : ℕ) : ℤ) +
        ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) - Ncount k ((1, 0) : ZMod p × ZMod p)) ^ (m + 1) *
          ((p - 1 : ℕ) : ℤ)) := by
  simp_rw [Npow_formula hk m]
  have e : ∀ σ : ZMod p × ZMod p, ∀ A B : ℤ, (p : ℤ) ^ m * (A + B * if onLine k σ then 1 else 0) *
      (if good σ then 1 else 0) =
      (p : ℤ) ^ m * (A * (if good σ then 1 else 0) + B * (if onLine k σ ∧ good σ then 1 else 0)) := by
    intro σ A B
    by_cases h1 : onLine k σ <;> by_cases h2 : good σ <;> simp [h1, h2]
  rw [sum_congr rfl fun σ _ => e σ _ _, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole,
    card_good, card_good_onLine hk]

/-- **The fixed count modulo `p^{n+1}`.** `6 Ω = p^n X` with
`X ≡ (-1)^n ∑_k w_k (2 (n+1) u_k - (v_k - u_k)) (mod p)`. -/
theorem omega_mod (hp5 : 5 ≤ p) : ∃ X : ℤ, 6 * (OmegaN p n : ℤ) = (p : ℤ) ^ n * X ∧
    (X : ZMod p) = (-1) ^ n * ∑ k ∈ Kset p, (wk p k : ZMod p) *
      (2 * (n + 1) * (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p) -
        ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p))) := by
  set a : ℕ × ℕ → ℤ := fun k => (Ncount k ((1, 0) : ZMod p × ZMod p) : ℤ)
  set b : ℕ × ℕ → ℤ := fun k => (Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) - Ncount k ((1, 0) : ZMod p × ZMod p)
  refine ⟨∑ k ∈ Kset p, wk p k * kf p k ^ n * (a k * Ee (b k) (b k + p * a k) (n + 1) *
    (((p - 1) * (p - 2) : ℕ) : ℤ) + b k ^ (n + 1) * ((p - 1 : ℕ) : ℤ)), ?_, ?_⟩
  · rw [six_OmegaN (by omega), mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_Npow_good hk n]
    ring
  · push_cast [Int.cast_sum, Int.cast_mul, Int.cast_pow]
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hE : ((Ee (b k) (b k + p * a k) (n + 1) : ℤ) : ZMod p) = (n + 1) * ((b k : ℤ) : ZMod p) ^ n := by
      rw [show ((Ee (b k) (b k + p * a k) (n + 1) : ℤ) : ZMod p) =
        (Int.castRingHom (ZMod p)) (Ee (b k) (b k + p * a k) (n + 1)) from rfl, Ee_map]
      simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, eq_intCast]
      rw [Ee_self]
    have hrel := count_rel hk
    have hkf : ((kf p k : ℤ) : ZMod p) * ((b k : ℤ) : ZMod p) = -1 := by
      simp only [kf, b, Int.cast_natCast, Int.cast_sub]
      rw [mul_comm]; exact_mod_cast hrel
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    have hp2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    rw [hE, hp1, hp2]
    have : ((kf p k : ℤ) : ZMod p) ^ n * ((b k : ℤ) : ZMod p) ^ n = (-1) ^ n := by rw [← mul_pow, hkf]
    simp only [a, b] at this ⊢
    push_cast at this ⊢
    linear_combination ((wk p k : ZMod p) * (2 * ((n : ZMod p) + 1) * (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p) -
      ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p)))) * this

end ConvPow

/-! ### Scaling the blocks -/

/-- The scaling `(i, x, y) ↦ (i, c_i x, c_{i+1} y)` of the arcs. -/
def smove (c : Fin (n + 1) → (ZMod p)ˣ) : Arc p n ≃ Arc p n where
  toFun e := (e.1, (c e.1 : ZMod p) * e.2.1, (c (e.1 + 1) : ZMod p) * e.2.2)
  invFun e := (e.1, ((c e.1)⁻¹ : (ZMod p)ˣ) * e.2.1, (((c (e.1 + 1))⁻¹ : (ZMod p)ˣ) : ZMod p) * e.2.2)
  left_inv _ := Prod.ext rfl (Prod.ext (Units.inv_mul_cancel_left _ _) (Units.inv_mul_cancel_left _ _))
  right_inv _ := Prod.ext rfl (Prod.ext (Units.mul_inv_cancel_left _ _) (Units.mul_inv_cancel_left _ _))

lemma smove_gmove (c : Fin (n + 1) → (ZMod p)ˣ) (u : Fin (n + 1) → ZMod p) :
    (smove c).permCongr (gmove u) = gmove (fun i => (c i : ZMod p) * u i) := by
  ext1 e
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show (c e.1 : ZMod p) * ((((c e.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * e.2.1 + u e.1) = e.2.1 + (c e.1 : ZMod p) * u e.1
    rw [mul_add, Units.mul_inv_cancel_left]
  · show (c (e.1 + 1) : ZMod p) * ((((c (e.1 + 1))⁻¹ : (ZMod p)ˣ) : ZMod p) * e.2.2 + u (e.1 + 1)) =
      e.2.2 + (c (e.1 + 1) : ZMod p) * u (e.1 + 1)
    rw [mul_add, Units.mul_inv_cancel_left]

/-- Scaling the rotation by units does not change the number of fixed routings with three cycles. -/
lemma card_fix_smul (c : Fin (n + 1) → (ZMod p)ˣ) (u : Fin (n + 1) → ZMod p) :
    #{T : TS p n | numCycles T.1 = 3 ∧ (fun i => (c i : ZMod p) * u i) ∈ stabSet T.1} =
      #{T : TS p n | numCycles T.1 = 3 ∧ u ∈ stabSet T.1} := by
  have hvert : Function.Injective fun v : Fin (n + 1) × ZMod p => (v.1, (c v.1 : ZMod p) * v.2) := by
    intro v w h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext h1 ?_
    rw [h1] at h2; exact (Units.mul_right_inj _).1 h2
  have hmem : ∀ T : Equiv.Perm (Arc p n),
      (smove c).permCongr T ∈ (gZ p n).transitionSystems ↔ T ∈ (gZ p n).transitionSystems :=
    Multidigraph.permCongr_mem_transitionSystems_iff hvert (smove c) (fun e => rfl) (fun e => rfl)
  have hcancel : ∀ T : Equiv.Perm (Arc p n), (smove c).permCongr ((smove c).symm.permCongr T) = T := fun T => by
    rw [← Equiv.permCongr_symm]; exact Equiv.apply_symm_apply _ T
  symm
  refine card_bij (fun T _ => ⟨(smove c).permCongr T.1, (hmem T.1).2 T.2⟩) ?_ ?_ ?_
  · intro T hT
    obtain ⟨h3, hu⟩ := (mem_filter.1 hT).2
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨by rw [numCycles_permCongr, h3], ?_⟩
    rw [mem_stabSet] at hu ⊢
    rw [← smove_gmove, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul, hu]
  · intro T _ T' _ h
    exact Subtype.ext ((smove c).permCongr.injective (congrArg Subtype.val h))
  · intro T hT
    obtain ⟨h3, hu⟩ := (mem_filter.1 hT).2
    refine ⟨⟨(smove c).symm.permCongr T.1, (hmem _).1 (by
      rw [hcancel]; exact T.2)⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have hT' : T.1 = (smove c).permCongr ((smove c).symm.permCongr T.1) := (hcancel T.1).symm
      refine ⟨by rw [← numCycles_permCongr (smove c), ← hT', h3], ?_⟩
      rw [mem_stabSet] at hu ⊢
      rw [hT', ← smove_gmove, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul] at hu
      exact (smove c).permCongr.injective hu
    · exact Subtype.ext (hcancel T.1)

lemma fix_all_nonzero (hp5 : 5 ≤ p) {u : Fin (n + 1) → ZMod p} (hu : ∀ i, u i ≠ 0) :
    #{T : TS p n | numCycles T.1 = 3 ∧ u ∈ stabSet T.1} = OmegaN p n := by
  set c : Fin (n + 1) → (ZMod p)ˣ := fun i => Units.mk0 (u i)⁻¹ (inv_ne_zero (hu i))
  have hcu : (fun i => (c i : ZMod p) * u i) = uz (fun _ => false) := by
    funext i; simp [c, uz, inv_mul_cancel₀ (hu i)]
  rw [← card_fix_smul c u, hcu, card_fix_eq (fun i h => by simp at h) (by omega), ← card_BS_three]
  symm
  refine card_bij (fun π _ => (π, fun q => q.2)) ?_ (fun π _ π' _ h => congrArg Prod.fst h) ?_
  · intro π hπ
    obtain ⟨hv, h3, hs⟩ := (mem_filter.1 hπ).2
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(valid_iff _ π _).2 ⟨hv, fun q _ => by simp⟩, h3, hs⟩
  · rintro ⟨π, d⟩ hπd
    obtain ⟨hv, h3, hs⟩ := (mem_filter.1 hπd).2
    obtain ⟨hv', hd⟩ := (valid_iff _ π d).1 hv
    have hd' : d = fun q => q.2 := funext fun q => by simpa using hd q rfl
    subst hd'
    exact ⟨π, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hv', h3, hs⟩, rfl⟩

lemma fix_some_zero (hp5 : 5 ≤ p) {u : Fin (n + 1) → ZMod p} (hu : u ≠ 0) (h0 : ∃ i, u i = 0) :
    p ^ (n + 1) ∣ #{T : TS p n | numCycles T.1 = 3 ∧ u ∈ stabSet T.1} := by
  by_cases hadj : ∃ i, u i = 0 ∧ u (i + 1) = 0
  · obtain ⟨i, hi, hi1⟩ := hadj
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun T _ hT =>
      hu (eq_zero_of_commute T.2 (mem_stabSet.1 hT.2) i hi hi1))]
    exact dvd_zero _
  push Not at hadj
  set z : Fin (n + 1) → Bool := fun i => decide (u i = 0)
  have hz : ∀ i, z i = true → z (i + 1) = false := by
    intro i h; simp only [z, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; exact hadj i h
  obtain ⟨i₀, hi₀⟩ := h0
  set c : Fin (n + 1) → (ZMod p)ˣ := fun i =>
    if h : u i = 0 then 1 else Units.mk0 (u i)⁻¹ (inv_ne_zero h)
  have hcu : (fun i => (c i : ZMod p) * u i) = uz z := by
    funext i
    by_cases h : u i = 0
    · simp [c, uz, z, h]
    · simp [c, uz, z, h]
  rw [← card_fix_smul c u, hcu, card_fix_eq hz (by omega)]
  exact pow_dvd_card_valid z (i₀ := i₀) (by simp [z, hi₀]) hp5

/-- `∑_{u ≠ 0} #Fix(u)_3 ≡ (p-1)^m Ω (mod p^m)`. -/
lemma sum_fix_modEq (hp5 : 5 ≤ p) :
    ∑ u ∈ univ.filter (fun u : Fin (n + 1) → ZMod p => u ≠ 0),
        (#{T : TS p n | numCycles T.1 = 3 ∧ u ∈ stabSet T.1} : ℤ) ≡
      ((p - 1 : ℕ) : ℤ) ^ (n + 1) * OmegaN p n [ZMOD (p : ℤ) ^ (n + 1)] := by
  rw [← sum_filter_add_sum_filter_not _ (fun u : Fin (n + 1) → ZMod p => ∀ i, u i ≠ 0)]
  have h1 : (univ.filter fun u : Fin (n + 1) → ZMod p => u ≠ 0).filter (fun u => ∀ i, u i ≠ 0) =
      Fintype.piFinset fun _ => univ.erase 0 := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_erase, and_true]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨fun h0 => h 0 (by rw [h0]; rfl), h⟩
  rw [h1, sum_congr rfl fun u hu => by rw [fix_all_nonzero hp5 (fun i => (mem_erase.1 (Fintype.mem_piFinset.1 hu i)).1)],
    sum_const, Fintype.card_piFinset, prod_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  have : ((p - 1 : ℕ) : ℤ) ^ (n + 1) * OmegaN p n + ∑ u ∈ (univ.filter fun u : Fin (n + 1) → ZMod p => u ≠ 0).filter
      (fun u => ¬ ∀ i, u i ≠ 0), (#{T : TS p n | numCycles T.1 = 3 ∧ u ∈ stabSet T.1} : ℤ) -
      ((p - 1 : ℕ) : ℤ) ^ (n + 1) * OmegaN p n = ∑ u ∈ (univ.filter fun u : Fin (n + 1) → ZMod p => u ≠ 0).filter
      (fun u => ¬ ∀ i, u i ≠ 0), (#{T : TS p n | numCycles T.1 = 3 ∧ u ∈ stabSet T.1} : ℤ) := by ring
  push_cast at this ⊢
  rw [this]
  refine dvd_sum fun u hu => ?_
  obtain ⟨hu0, hz⟩ := mem_filter.1 hu
  push Not at hz
  exact_mod_cast fix_some_zero hp5 (mem_filter.1 hu0).2 hz

section Assembly

open InvAux

/-! ### Assembly -/

variable (p) in
/-- `∑_k w_k u_k`. -/
noncomputable def Yz : ZMod p := ∑ k ∈ Kset p, (wk p k : ZMod p) * (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p)

variable (p) in
/-- `∑_k w_k (v_k - u_k)`. -/
noncomputable def Bz : ZMod p := ∑ k ∈ Kset p, (wk p k : ZMod p) *
  ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p))

lemma Bz_eq : Bz p = -Ssum p := by
  rw [Bz, ← sum_Kset_inv, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  have hk3 : ((p - k.1 - k.2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by omega) (by omega)
  have hrel := count_rel hk
  have hw : (wk p k : ZMod p) * ((k.1 : ZMod p) * k.2 * ((p - k.1 - k.2 : ℕ) : ZMod p)) =
      ((k.1 ! * k.2 ! * (p - k.1 - k.2)! : ℕ) : ZMod p) := by
    rw [wk, ← Nat.mul_factorial_pred (show k.1 ≠ 0 by omega), ← Nat.mul_factorial_pred (show k.2 ≠ 0 by omega),
      ← Nat.mul_factorial_pred (show p - k.1 - k.2 ≠ 0 by omega)]
    push_cast; ring
  have hprod : (k.1 : ZMod p) * k.2 * ((p - k.1 - k.2 : ℕ) : ZMod p) ≠ 0 := mul_ne_zero (mul_ne_zero hk1 hk2) hk3
  field_simp
  linear_combination (((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p))) * hw +
    hrel

lemma omegaN_zero : OmegaN p 0 = F3 p := by
  rw [OmegaN, F3]
  refine card_bij (fun x _ => x.1) ?_ (fun x _ y _ h => Prod.ext h (Subsingleton.elim _ _)) ?_
  · intro x hx
    simpa using hx
  · intro σ hσ
    exact ⟨(σ, finZeroElim), by simpa using hσ, rfl⟩

lemma six_F3 (hp5 : 5 ≤ p) : 6 * (F3 p : ZMod p) = 2 * Yz p - Bz p := by
  obtain ⟨X, hX, hXmod⟩ := omega_mod (p := p) (n := 0) hp5
  rw [pow_zero, one_mul, omegaN_zero] at hX
  have := congrArg (Int.cast : ℤ → ZMod p) hX
  push_cast at this
  rw [this, hXmod, Yz, Bz, mul_sum, mul_sum, ← sum_sub_distrib]
  simp only [pow_zero, one_mul, zero_add, Nat.cast_zero]
  refine sum_congr rfl fun k _ => ?_
  ring

lemma coeff_Jpm_zero : (Jpm p (n + 1)).coeff 0 = 0 := by
  rw [coeff_Jpm]
  norm_cast
  rw [card_eq_zero, filter_eq_empty_iff]
  intro T _ h0
  rw [numCycles_eq_card_cycleSets, card_eq_zero] at h0
  have := cycleSet_mem_cycleSets T.1 ((0 : Fin (n + 1)), (0 : ZMod p), (0 : ZMod p))
  rw [h0] at this
  simp at this

/-- `R_m = p^2 r` with `6 r ≡ (-1)^m 4 (2m Y - B) (mod p)`, for `m = n + 1 ≥ 2`. -/
lemma R_succ (hn : 1 ≤ n) (hp5 : 5 ≤ p) : ∃ r : ℤ, Rtr p (n + 1) = (p : ℤ) ^ 2 * r ∧
    6 * (r : ZMod p) = (-1) ^ (n + 1) * 4 * (2 * (n + 1) * Yz p - Bz p) := by
  have hpp := hp.out
  have hp2 : p ≠ 2 := by omega
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  set a : ℕ → ℤ := fun k => (Jpm p (n + 1)).coeff k with ha
  have hak : ∀ k, a k = #{T : TS p n | numCycles T.1 = k} := fun k => coeff_Jpm k
  -- the three-cycle lemma
  have hmem := three_cycles (Jpm p (n + 1)) (p : ℤ) (n + 4) coeff_Jpm_zero (Jpm_eval_neg_p hpp hp2)
    (by
      rw [Ideal.mem_span_singleton]
      have h := pow_dvd_coeff_one (p := p) hn
      have hle : n + 3 ≤ (n + 1) * p - (n + 2) := by
        have : 5 * (n + 1) ≤ (n + 1) * p := by nlinarith
        omega
      rw [coeff_Jpm, pow_succ']
      exact mul_dvd_mul_left _ (dvd_trans (pow_dvd_pow _ hle) (by exact_mod_cast h)))
    (by
      intro k hk
      rw [Ideal.mem_span_singleton, coeff_Jpm]
      by_cases hkp : k < p
      · have h := pow_dvd_coeff_of_lt (n := n) hkp
        calc (p : ℤ) ^ (n + 4) ∣ (p : ℤ) ^ k * (p : ℤ) ^ (n + 1 - 1) := by
              rw [← pow_add]; exact pow_dvd_pow _ (by omega)
          _ ∣ _ := mul_dvd_mul_left _ (by exact_mod_cast h)
      · have h := pow_dvd_coeff (p := p) (n := n) k
        calc (p : ℤ) ^ (n + 4) ∣ (p : ℤ) ^ k * (p : ℤ) ^ (n + 1 - 2) := by
              rw [← pow_add]; exact pow_dvd_pow _ (by omega)
          _ ∣ _ := mul_dvd_mul_left _ (by exact_mod_cast h))
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hR := R_eq_neg_J hpp hp2 (n + 1) (by omega)
  obtain ⟨α, hα⟩ := pow_dvd_coeff_of_lt (p := p) (n := n) (k := 3) (by omega)
  have ha3 : a 3 = (p : ℤ) ^ n * α := by rw [hak]; exact_mod_cast hα
  -- `((p-1)!)^m R_m = 4 p^2 α - p^3 t`
  have hfac : ((p ! : ℕ) : ℤ) = p * ((p - 1)! : ℕ) := by
    rw [← Nat.mul_factorial_pred hpp.ne_zero]; push_cast; ring
  set F : ℤ := (((p - 1)! : ℕ) : ℤ) ^ (n + 1) with hF
  have hmain : F * Rtr p (n + 1) = (p : ℤ) ^ 2 * (4 * α - p * t) := by
    have e : (p : ℤ) ^ (n + 1) * (F * Rtr p (n + 1)) = (p : ℤ) ^ (n + 1) * ((p : ℤ) ^ 2 * (4 * α - p * t)) := by
      have h1 : (p : ℤ) ^ (n + 1) * (F * Rtr p (n + 1)) = ((p ! : ℕ) : ℤ) ^ (n + 1) * Rtr p (n + 1) := by
        rw [hF, hfac]; ring
      rw [h1, hR]
      have h2 : (Jpm p (n + 1)).eval (-(2 * p : ℤ)) = (p : ℤ) ^ (n + 4) * t - 4 * (p : ℤ) ^ 3 * a 3 := by
        rw [show -(2 * (p : ℤ)) = -2 * (p : ℤ) by ring]; linear_combination ht
      rw [h2, ha3]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ hp0) e
  -- `p^2 ∣ R_m`
  have hFz : ((F : ℤ) : ZMod p) = (-1) ^ (n + 1) := by
    rw [hF]; push_cast; rw [ZMod.wilsons_lemma]
  have hcop : IsCoprime ((p : ℤ) ^ 2) F := by
    refine IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).2 fun hd => ?_)
    have : ((F : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
    rw [hFz] at this
    exact (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) this
  obtain ⟨r, hr⟩ := hcop.dvd_of_dvd_mul_left ⟨_, hmain⟩
  refine ⟨r, hr, ?_⟩
  have hr' : F * r = 4 * α - p * t := by
    rw [hr] at hmain
    exact mul_left_cancel₀ (pow_ne_zero 2 hp0) (by linear_combination hmain)
  have hrz : (-1 : ZMod p) ^ (n + 1) * (r : ZMod p) = 4 * (α : ZMod p) := by
    have := congrArg (Int.cast : ℤ → ZMod p) hr'
    push_cast at this
    rw [← hFz, this]; simp
  -- `6 α ≡ 2 m Y - B`
  obtain ⟨X, hX, hXmod⟩ := omega_mod (p := p) (n := n) hp5
  have hfix := (fix_count (p := p) (n := n) hp5).trans (sum_fix_modEq (p := p) (n := n) hp5)
  rw [← hak, ha3] at hfix
  have h6 : (6 : ZMod p) * ((p - 1 : ℕ) : ZMod p) * α = ((p - 1 : ℕ) : ZMod p) ^ (n + 1) * X := by
    have e := (Int.ModEq.mul_left 6 hfix)
    rw [Int.modEq_iff_dvd] at e
    have e2 : 6 * (((p - 1 : ℕ) : ℤ) ^ (n + 1) * OmegaN p n) - 6 * (((p - 1 : ℕ) : ℤ) * ((p : ℤ) ^ n * α)) =
        (p : ℤ) ^ n * (((p - 1 : ℕ) : ℤ) ^ (n + 1) * X - 6 * ((p - 1 : ℕ) : ℤ) * α) := by
      rw [show 6 * (((p - 1 : ℕ) : ℤ) ^ (n + 1) * OmegaN p n) = ((p - 1 : ℕ) : ℤ) ^ (n + 1) * (6 * OmegaN p n) by ring,
        hX]; ring
    rw [e2] at e
    have e3 : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) ^ (n + 1) * X - 6 * ((p - 1 : ℕ) : ℤ) * α := by
      have e4 : (p : ℤ) ^ n * p ∣ (p : ℤ) ^ n * (((p - 1 : ℕ) : ℤ) ^ (n + 1) * X - 6 * ((p - 1 : ℕ) : ℤ) * α) := by
        rw [← pow_succ]; exact e
      exact (mul_dvd_mul_iff_left (pow_ne_zero n hp0)).1 e4
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 e3
    push_cast at this
    linear_combination -this
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub hpp.one_le, ZMod.natCast_self]; ring
  rw [hp1, hXmod] at h6
  have h6' : 6 * (α : ZMod p) = 2 * (n + 1) * Yz p - Bz p := by
    have e : (-1 : ZMod p) ^ (n + 1) * (-1) ^ n = -1 := by
      rw [← pow_add, show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [Yz, Bz, mul_sum, ← sum_sub_distrib]
    have hsum : ∑ k ∈ Kset p, (wk p k : ZMod p) * (2 * (n + 1) * (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p) -
        ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p))) =
        ∑ k ∈ Kset p, (2 * (n + 1) * ((wk p k : ZMod p) * (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p)) -
          (wk p k : ZMod p) * ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p))) :=
      sum_congr rfl fun k _ => by ring
    rw [← hsum]
    linear_combination (-1 : ZMod p) * h6 - (∑ k ∈ Kset p, (wk p k : ZMod p) * (2 * (n + 1) *
      (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p) - ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) -
        Ncount k ((1, 0) : ZMod p × ZMod p)))) * e
  have e1 : (-1 : ZMod p) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc 6 * (r : ZMod p) = (-1) ^ (n + 1) * ((-1) ^ (n + 1) * (r : ZMod p)) * 6 := by
        rw [← mul_assoc, e1]; ring
    _ = (-1) ^ (n + 1) * 4 * (6 * (α : ZMod p)) := by rw [hrz]; ring
    _ = _ := by rw [h6']

/-- The recursion for the pure traces, with the prime as an instance (see `pure_recursion`). -/
theorem pure_recursion' (hp5 : 5 ≤ p) (m : ℕ) :
    Rtr p m ≡ (-1) ^ m * ((1 - m) * (dimE p : ℤ) - m * Rtr p 1) [ZMOD (p : ℤ) ^ 3] := by
  have hpp := hp.out
  rcases m with _ | _ | n
  · simp [Rtr, Matrix.trace_one, dimE]
  · simp
  obtain ⟨r, hr, hr6⟩ := R_succ (p := p) (n := n + 1) (by omega) hp5
  obtain ⟨t1, ht1⟩ := (Rtr_one_modEq_F3 (p := p) hp5).symm.dvd
  obtain ⟨t2, ht2⟩ := (dimE_modEq hpp hp5).symm.dvd
  have hF := six_F3 (p := p) hp5
  have hW := W_modEq_S (p := p) hp5
  have hB := Bz_eq (p := p)
  have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
  push_cast at h3 h2
  have h6 : (6 : ZMod p) ≠ 0 := by rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h6W : 6 * ((W p : ℤ) : ZMod p) = 4 * Ssum p := by rw [hW]; field_simp; ring
  set m : ℕ := n + 1 + 1 with hm
  set Z : ℤ := (-1) ^ m * ((1 - m) * W p + 4 * m * F3 p) - r
  have hZ : (p : ℤ) ∣ Z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : 6 * ((Z : ℤ) : ZMod p) = 0 := by
      simp only [Z]
      push_cast
      have e1 : 6 * ((-1 : ZMod p) ^ m * ((1 - (m : ZMod p)) * ((W p : ℤ) : ZMod p) + 4 * m * (F3 p : ZMod p)) -
          (r : ZMod p)) = (-1) ^ m * ((1 - (m : ZMod p)) * (6 * ((W p : ℤ) : ZMod p)) + 4 * m * (6 * (F3 p : ZMod p))) -
          6 * (r : ZMod p) := by ring
      rw [e1, h6W, hF, hr6, hB]
      simp only [m]; push_cast; ring
    exact (mul_eq_zero.1 this).resolve_left h6
  obtain ⟨z, hz⟩ := hZ
  rw [Int.modEq_iff_dvd]
  refine ⟨z + (-1) ^ m * ((1 - m) * t2 - m * t1), ?_⟩
  have hd : (dimE p : ℤ) = p ^ 2 * W p + p ^ 3 * t2 := by linear_combination ht2
  have hR1 : Rtr p 1 = -4 * p ^ 2 * F3 p + p ^ 3 * t1 := by linear_combination ht1
  rw [hd, hR1, hr]
  have : (-1 : ℤ) ^ m * ((1 - m) * W p + 4 * m * F3 p) - r = p * z := hz
  linear_combination (p : ℤ) ^ 2 * this

end Assembly

end PureRec

/-- **Proposition 3.5** (recursion for the pure traces). For every prime `p ≥ 5` and `m ≥ 0`,
`R_m ≡ (-1)^m ((1 - m) d - m R_1) (mod p^3)`, where `R_m = Tr_E(N^m)` and `d = dim E`. -/
theorem pure_recursion {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    Rtr p m ≡ (-1) ^ m * ((1 - m) * (dimE p : ℤ) - m * Rtr p 1) [ZMOD (p : ℤ) ^ 3] := by
  have := Fact.mk hp
  exact PureRec.pure_recursion' hp5 m

end AlonTarsiTwoP
