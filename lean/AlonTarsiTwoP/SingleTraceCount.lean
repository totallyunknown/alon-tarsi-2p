/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.SingleTraceReduction
import AlonTarsiTwoP.Inversion
import AlonTarsiTwoP.CycleCount

/-!
# Permutations with three cycles and zero sums (Proposition 3.8, counting step)

`F_3` counts the permutations of `𝔽_p` with three cycles none of which has sum zero (`F3`), `Z_3` those with three
cycles all of sum zero (`Z3`).

* `six_count_eq`: `6 #{τ : 3 cycles, P(sum of every cycle)} = ∑_{part} ∏_j (|S_j| - 1)! [P(s_j)]` over the ordered
  partitions (from `sum_numCycles_three`).
* `F3_modEq`: `F_3 ≡ 2 Z_3 + S/2 (mod p)` for `p ≥ 5`, with `S = ∑_{k+l+h=p} 1/(klh)` (`Ssum`).

The proof uses the two-valued count of ordered partitions with given sizes and block sums (`Ncount`, `u` off the line
`𝔽_p k`, `v` on it, `B_k (v - u) ≡ -1`, from `AlonTarsiTwoP.Inversion`): the plane and line sums of the indicators
of nonzero block sums are `2` and `-1` modulo `p`, those of zero block sums `1` and `1`. This replaces the paper's
decomposition `F_3 = [p,3] - β_p + 2 Z_3` (Stirling numbers, marked zero-sum cycles), with the same result
`F_3 ≡ 2 Z_3 - B_{p-3}`.
-/

namespace AlonTarsiTwoP

open Finset AlonTarsiOrders InvAux
open scoped Nat

variable {p : ℕ}

/-- `Z_3`: the permutations of `𝔽_p` with three cycles, all of sum zero. -/
noncomputable def Z3 (p : ℕ) [Fact p.Prime] : ℕ :=
  #{τ : Equiv.Perm (ZMod p) | numCycles τ = 3 ∧ ∀ C ∈ cycleSets τ, ∑ x ∈ C, x = 0}

/-- Counting permutations with three cycles by ordered partitions: for `P : ZMod p → Prop`,
`6 #{τ : 3 cycles, every cycle sum satisfies P} = ∑_{part} ∏_j (|S_j| - 1)! [P(s_j)]`. -/
lemma six_count_eq [Fact p.Prime] (P : ZMod p → Prop) [DecidablePred P] :
    (6 : ZMod p) * (#{τ : Equiv.Perm (ZMod p) | numCycles τ = 3 ∧ ∀ C ∈ cycleSets τ, P (∑ x ∈ C, x)} : ℕ) =
      ∑ part ∈ univ.filter (fun part : ZMod p → Fin 3 => Function.Surjective part),
        ∏ j : Fin 3, ((kk part j - 1)! : ZMod p) * (if P (ss part j) then 1 else 0) := by
  have h := sum_numCycles_three (R := ZMod p) (β := ZMod p) (fun D => if P (∑ x ∈ D, x) then 1 else 0)
  refine Eq.trans ?_ (h.trans rfl)
  congr 1
  rw [card_filter, Nat.cast_sum, Finset.sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  by_cases h3 : numCycles τ = 3
  · simp only [h3, true_and, ite_true]
    by_cases hall : ∀ C ∈ cycleSets τ, P (∑ x ∈ C, x)
    · rw [ite_eq_left hall, prod_eq_one fun C hC => ite_eq_left (hall C hC)]; simp
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨C, hC, hC'⟩ := hall
      rw [prod_eq_zero hC (ite_eq_right hC')]; simp
  · simp [h3]
lemma sum_Kset_inv [Fact p.Prime] :
    ∑ k ∈ Kset p, ((k.1 : ZMod p) * k.2 * ((p - k.1 - k.2 : ℕ) : ZMod p))⁻¹ = Ssum p := by
  have hIco : Ico 1 p = (range p).filter (fun k => 1 ≤ k) := by ext k; simp; omega
  rw [Ssum, Kset, sum_filter, sum_product, hIco, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_filter]
  split_ifs with hk
  · refine sum_congr rfl fun l _ => ?_
    by_cases hl : 1 ≤ l
    · by_cases hkl : k + l < p
      · simp only [hk, hl, hkl, and_self, ite_true]
      · simp only [hk, hl, hkl, and_false, ite_false]; simp
    · simp only [hl, false_and, and_false, ite_false]
  · exact sum_eq_zero fun l _ => ite_eq_right (fun h => hk h.1)

/-- **Proposition 3.8, counting step.** `F_3 ≡ 2 Z_3 + S/2 (mod p)` for primes `p ≥ 5`: the permutations with three
cycles none of which has sum zero, against those with three zero-sum cycles (two-valued `N_k` and
`B_k (v_k - u_k) ≡ -1`). -/
theorem F3_modEq [Fact p.Prime] (hp5 : 5 ≤ p) : (F3 p : ZMod p) = 2 * (Z3 p : ZMod p) + Ssum p / 2 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
  have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
  push_cast at h2 h3
  have h6 : (6 : ZMod p) ≠ 0 := by rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have hF := six_count_eq (p := p) (fun s => s ≠ 0)
  have hZ := six_count_eq (p := p) (fun s => s = 0)
  have hF' := hF.trans (decomp hp2 (fun k s => ((k - 1)! : ZMod p) * (if s ≠ 0 then 1 else 0)))
  have hZ' := hZ.trans (decomp hp2 (fun k s => ((k - 1)! : ZMod p) * (if s = 0 then 1 else 0)))
  -- per size vector
  have key : ∀ k ∈ Kset p,
      (∑ s : ZMod p × ZMod p, (Ncount k s : ZMod p) *
        ((((k.1 - 1)! : ZMod p) * (if s.1 ≠ 0 then 1 else 0)) * (((k.2 - 1)! : ZMod p) * (if s.2 ≠ 0 then 1 else 0)) *
          (((p - k.1 - k.2 - 1)! : ZMod p) * (if -(s.1 + s.2) ≠ 0 then 1 else 0)))) -
      2 * (∑ s : ZMod p × ZMod p, (Ncount k s : ZMod p) *
        ((((k.1 - 1)! : ZMod p) * (if s.1 = 0 then 1 else 0)) * (((k.2 - 1)! : ZMod p) * (if s.2 = 0 then 1 else 0)) *
          (((p - k.1 - k.2 - 1)! : ZMod p) * (if -(s.1 + s.2) = 0 then 1 else 0)))) =
      3 * ((k.1 : ZMod p) * k.2 * ((p - k.1 - k.2 : ℕ) : ZMod p))⁻¹ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
    have hk' := hk
    simp only [Kset, mem_filter, mem_product, mem_range] at hk'
    set k3 := p - k.1 - k.2 with hk3def
    have hk3c : (k3 : ZMod p) = -((k.1 : ZMod p) + k.2) := by
      have := congrArg (Nat.cast : ℕ → ZMod p) (show k3 + (k.1 + k.2) = p by omega)
      push_cast at this; rw [ZMod.natCast_self] at this; linear_combination this
    have hk3 : (k3 : ZMod p) ≠ 0 := natCast_ne_zero (by omega) (by omega)
    set A := ((k.1 - 1)! : ZMod p) * ((k.2 - 1)! : ZMod p) * ((k3 - 1)! : ZMod p) with hA
    have hW : ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p)) * A *
        ((k.1 : ZMod p) * k.2 * k3) = -1 := by
      have h := count_rel hk
      rw [← hk3def] at h
      rw [← Nat.mul_factorial_pred (show k.1 ≠ 0 by omega), ← Nat.mul_factorial_pred (show k.2 ≠ 0 by omega),
        ← Nat.mul_factorial_pred (show k3 ≠ 0 by omega)] at h
      push_cast at h
      rw [hA]; linear_combination h
    rw [line_plane_split hk, line_plane_split hk]
    have pF : ∑ s : ZMod p × ZMod p, ((((k.1 - 1)! : ZMod p) * (if s.1 ≠ 0 then 1 else 0)) *
        (((k.2 - 1)! : ZMod p) * (if s.2 ≠ 0 then 1 else 0)) *
        (((k3 - 1)! : ZMod p) * (if -(s.1 + s.2) ≠ 0 then 1 else 0))) = A * 2 := by
      have hpt : ∀ s : ZMod p × ZMod p, ((((k.1 - 1)! : ZMod p) * (if s.1 ≠ 0 then 1 else 0)) *
          (((k.2 - 1)! : ZMod p) * (if s.2 ≠ 0 then 1 else 0)) *
          (((k3 - 1)! : ZMod p) * (if -(s.1 + s.2) ≠ 0 then 1 else 0))) =
          A * (if s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ s.1 + s.2 ≠ 0 then s.1 ^ 0 * s.2 ^ 0 * (-(s.1 + s.2)) ^ 0 else 0) := by
        intro s
        simp only [ne_eq, neg_eq_zero]
        by_cases a : s.1 = 0 <;> by_cases b : s.2 = 0 <;> by_cases c : s.1 + s.2 = 0 <;> simp [a, b, c, hA]
      rw [sum_congr rfl fun s _ => hpt s, ← mul_sum, Fintype.sum_prod_type, ← Tsum, Tsum_zero]
    have lF : ∑ t : ZMod p, ((((k.1 - 1)! : ZMod p) * (if t * k.1 ≠ 0 then 1 else 0)) *
        (((k.2 - 1)! : ZMod p) * (if t * k.2 ≠ 0 then 1 else 0)) *
        (((k3 - 1)! : ZMod p) * (if -(t * k.1 + t * k.2) ≠ 0 then 1 else 0))) = A * (-1) := by
      have : ∀ t : ZMod p, ((((k.1 - 1)! : ZMod p) * (if t * k.1 ≠ 0 then 1 else 0)) *
          (((k.2 - 1)! : ZMod p) * (if t * k.2 ≠ 0 then 1 else 0)) *
          (((k3 - 1)! : ZMod p) * (if -(t * k.1 + t * k.2) ≠ 0 then 1 else 0))) = A * (if t = 0 then 0 else 1) := by
        intro t
        have e3 : -(t * k.1 + t * k.2) = t * k3 := by rw [hk3c]; ring
        rw [e3]
        by_cases ht : t = 0
        · simp [ht]
        · simp [ht, hk1, hk2, hk3, hA]
      have hc : ∀ t : ZMod p, (if t = 0 then (0 : ZMod p) else 1) = 1 - (if t = 0 then 1 else 0) := by
        intro t; split_ifs <;> simp
      rw [sum_congr rfl fun t _ => this t, ← mul_sum, sum_congr rfl fun t _ => hc t, sum_sub_distrib,
        sum_ite_eq', sum_const, card_univ, ZMod.card, nsmul_eq_mul, ZMod.natCast_self]
      simp
    have pZ : ∑ s : ZMod p × ZMod p, ((((k.1 - 1)! : ZMod p) * (if s.1 = 0 then 1 else 0)) *
        (((k.2 - 1)! : ZMod p) * (if s.2 = 0 then 1 else 0)) *
        (((k3 - 1)! : ZMod p) * (if -(s.1 + s.2) = 0 then 1 else 0))) = A := by
      rw [Fintype.sum_prod_type, sum_eq_single (0 : ZMod p), sum_eq_single (0 : ZMod p)]
      · simp [hA]
      · intro b _ hb; simp [hb]
      · simp
      · intro a _ ha; refine sum_eq_zero fun b _ => ?_; simp [ha]
      · simp
    have lZ : ∑ t : ZMod p, ((((k.1 - 1)! : ZMod p) * (if t * k.1 = 0 then 1 else 0)) *
        (((k.2 - 1)! : ZMod p) * (if t * k.2 = 0 then 1 else 0)) *
        (((k3 - 1)! : ZMod p) * (if -(t * k.1 + t * k.2) = 0 then 1 else 0))) = A := by
      rw [sum_eq_single (0 : ZMod p)]
      · simp [hA]
      · intro t _ ht; simp [ht, hk1]
      · simp
    rw [pF, lF, pZ, lZ]
    have hprod : (k.1 : ZMod p) * k.2 * k3 ≠ 0 := mul_ne_zero (mul_ne_zero hk1 hk2) hk3
    field_simp
    linear_combination (-3) * hW
  have hsum : (6 : ZMod p) * (F3 p : ZMod p) - 2 * (6 * (Z3 p : ZMod p)) = 3 * Ssum p := by
    rw [F3, Z3, hF', hZ', mul_sum, ← sum_sub_distrib, ← sum_Kset_inv, mul_sum]
    exact sum_congr rfl fun k hk => key k hk
  have h62 : (6 : ZMod p) * (Ssum p / 2) = 3 * Ssum p := by field_simp; ring
  have e : (6 : ZMod p) * ((F3 p : ZMod p) - 2 * (Z3 p : ZMod p) - Ssum p / 2) = 0 := by
    linear_combination hsum - h62
  linear_combination (mul_eq_zero.1 e).resolve_left h6

end AlonTarsiTwoP
