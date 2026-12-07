/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.TableMoments

/-!
# The table sum (Lemma 3.9)

For a `2 × 2` table `A` of nonnegative integers with entry sum `s < p`, positive row sums `l, m` and column sums
`r, t`, and determinant `Δ`, let `W(A) = (l-1)! (m-1)! (r-1)! (t-1)!/(s! a! b! c! d!)` (`tabW`, written in the
coordinates `A = (a, l - a; c, m - c)`). The paper's `V_p - U_p ≡ -∑_{s<p} Φ_{p-1}(s)` is, by Fermat, the sum
`-∑_A W(A) [Δ(A) ≢ 0]` (`tableNZ`).

* `tableNZ_eq` (**Lemma 3.9**, modulo `p`): `∑_A W(A) [Δ(A) ≢ 0] ≡ -3 B_{p-3} (mod p)` for `p ≥ 5`.
* `Vsum_sub_Usum`: `V_p - U_p = -∑_A W(A) [Δ(A) ≢ 0]` for the sums `U_p`, `V_p` of Proposition 3.8 (`Usum`, `Vsum`;
  Vandermonde, and the entry with `Δ ≡ 0` is the residue of `lr/s`).
* `table_sum_mod` (**Lemma 3.9**, consequence): `V_p - U_p ≡ 3 B_{p-3} (mod p)`.

The formalisation follows the paper's proof of Lemma 3.9, with the indicator of `Δ ≢ 0` in place of `Δ^{p-1}` (equal
modulo `p` by Fermat). Everything is computed in `𝔽_p` (module `TableMoments`): for fixed rows `l, m` the table sum is
`(slm)^{-1} ∫ D_{l,m}` with the Beta functional `∫ v^n = 1/(n+1)` (`row_sum`), the divided moment `D_{l,m}` has the
depth expansion `D/(p-1)! = ∑_{j ≥ 1} (slm)^j/j! [z^{p-1}] Ĝ G^{j-1}` from the cumulant series
`log(1 - v + v e^z) = ∑ κ_n z^n/n!` (`Dpoly_eq`), depth one vanishes, depth two is
`(2/(p-1)!) B_{p-3} (s^{p-2} - l^{p-2} - m^{p-2})` (`∫ κ_a κ_b dv/(v(1-v)) = (-1)^a B_{a+b-2}`), and the deeper
terms vanish in the sum over the triangle `l, m ≥ 1`, `l + m < p`: `∑ (slm)^q F(l, m) ≡ 0` for `F` homogeneous of
degree `p - 3 - 2q` and `q ≥ 2` (`tri_hom`), in place of the summation formula used in the paper.
-/

namespace AlonTarsiTwoP

open Finset
open scoped Nat

variable (p : ℕ) [Fact p.Prime]

/-- `h(s, l, r) = binom(l, a) binom(m, r-a) / binom(s, r)` for the least nonnegative residue `a` of `lr/s` modulo
`p` if `0 ≤ a ≤ l` and `0 ≤ r - a ≤ m = s - l`, and `0` otherwise. -/
def hTable (s l r : ℕ) : ZMod p :=
  let a := ((l * r : ZMod p) / s).val
  if a ≤ l ∧ a ≤ r ∧ r - a ≤ s - l then
    ((l.choose a * (s - l).choose (r - a) : ℕ) : ZMod p) / (s.choose r : ZMod p)
  else 0

/-- `U_p = ∑_{s=2}^{p-1} ∑_{l,r=1}^{s-1} 1/(l(s-l) r(s-r))` in `ZMod p`. -/
def Usum : ZMod p :=
  ∑ s ∈ Icc 2 (p - 1), ∑ l ∈ Icc 1 (s - 1), ∑ r ∈ Icc 1 (s - 1),
    ((l : ZMod p) * (s - l : ℕ) * r * (s - r : ℕ))⁻¹

/-- `V_p = ∑_{s=2}^{p-1} ∑_{l,r=1}^{s-1} h(s, l, r)/(l(s-l) r(s-r))` in `ZMod p`. -/
def Vsum : ZMod p :=
  ∑ s ∈ Icc 2 (p - 1), ∑ l ∈ Icc 1 (s - 1), ∑ r ∈ Icc 1 (s - 1),
    hTable p s l r * ((l : ZMod p) * (s - l : ℕ) * r * (s - r : ℕ))⁻¹


/-! ### The table sum modulo `p` in row-sum coordinates -/

/-- The weight `W(A) = (k_1-1)! (k_2-1)! (ρ-1)! (τ-1)! / (s! l! (k_1-l)! r! (k_2-r)!)` modulo `p` of the table
`A = (l, k_1 - l; r, k_2 - r)` with row sums `k_1`, `k_2`, column sums `ρ = l + r`, `τ = s - ρ`, `s = k_1 + k_2`. -/
noncomputable def tabW (k1 k2 l r : ℕ) : ZMod p :=
  (((k1 - 1)! * (k2 - 1)! * (l + r - 1)! * (k1 + k2 - l - r - 1)! : ℕ) : ZMod p) *
    (((k1 + k2)! * l ! * (k1 - l)! * r ! * (k2 - r)! : ℕ) : ZMod p)⁻¹

/-- `∑_A W(A) [Δ(A) ≢ 0 (mod p)]` over the `2 × 2` tables `A = (l, k_1 - l; r, k_2 - r)` with positive row sums
`k_1 + k_2 < p`; here `Δ(A) = l k_2 - r k_1`. -/
noncomputable def tableNZ : ZMod p :=
  ∑ k ∈ InvAux.Kset p, ∑ l ∈ range (k.1 + 1), ∑ r ∈ range (k.2 + 1),
    if ((l * k.2 : ℕ) : ZMod p) = ((r * k.1 : ℕ) : ZMod p) then 0 else tabW p k.1 k.2 l r

section TableNZ

open TabAux Polynomial

variable {p}

/-- One row pair of the table sum: `∑_{a, c} W(A) [Δ ≢ 0] = (s l m)^{-1} ∫ D_{l,m}` (Beta integrals and Fermat). -/
lemma row_sum {k : ℕ × ℕ} (hk : k ∈ InvAux.Kset p) :
    ∑ a ∈ range (k.1 + 1), ∑ c ∈ range (k.2 + 1),
      (if ((a * k.2 : ℕ) : ZMod p) = ((c * k.1 : ℕ) : ZMod p) then 0 else tabW p k.1 k.2 a c) =
      (((k.1 : ZMod p) + k.2) * k.1 * k.2)⁻¹ * betaI (Dpoly p k.1 k.2) := by
  have hk' := hk
  simp only [InvAux.Kset, mem_filter, mem_product, mem_range] at hk'
  obtain ⟨hk1, hk2⟩ := InvAux.kk_cast_ne_zero hk
  set l := k.1 with hl
  set m := k.2 with hm
  have hs : ((l : ZMod p) + m) ≠ 0 := by
    have := InvAux.natCast_ne_zero (p := p) (n := l + m) (by omega) (by omega); push_cast at this; exact this
  rw [Dpoly, map_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hc
  have hΔ : (((a * m : ℕ) : ZMod p) = ((c * l : ℕ) : ZMod p)) ↔ (a : ZMod p) * m - c * l = 0 := by
    push_cast; exact sub_eq_zero.symm
  by_cases h0 : ((a * m : ℕ) : ZMod p) = ((c * l : ℕ) : ZMod p)
  · rw [ite_eq_left h0, hΔ.1 h0]
    split_ifs
    · rw [zero_pow (by have := (Fact.out : p.Prime).two_le; omega), mul_zero, C_0, zero_mul, zero_mul, map_zero,
        mul_zero]
    · rw [map_zero, mul_zero]
  · rw [ite_eq_right h0]
    have hne : (a : ZMod p) * m - c * l ≠ 0 := fun h => h0 (hΔ.2 h)
    have hrange : 1 ≤ a + c ∧ a + c < l + m := by
      constructor
      · by_contra h
        have e1 : a = 0 := by omega
        have e2 : c = 0 := by omega
        apply hne; rw [e1, e2]; simp
      · by_contra h
        have e1 : a = l := by omega
        have e2 : c = m := by omega
        apply hne; rw [e1, e2]; ring
    rw [ite_eq_left hrange, mul_assoc (C _) _ _, betaI_C_mul, betaI_beta _ _ (by omega),
      ZMod.pow_card_sub_one_eq_one hne, mul_one]
    rw [show a + c - 1 + (l + m - a - c - 1) + 1 = l + m - 1 by omega]
    -- factorial bookkeeping
    have fa := InvAux.factorial_ne_zero (p := p) (n := a) (by omega)
    have fla := InvAux.factorial_ne_zero (p := p) (n := l - a) (by omega)
    have fc := InvAux.factorial_ne_zero (p := p) (n := c) (by omega)
    have fmc := InvAux.factorial_ne_zero (p := p) (n := m - c) (by omega)
    have fs := InvAux.factorial_ne_zero (p := p) (n := l + m - 1) (by omega)
    have bl := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial (show a ≤ l by omega))
    have bm := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial (show c ≤ m by omega))
    have el : l ! = l * (l - 1)! := (Nat.mul_factorial_pred (by omega)).symm
    have em : m ! = m * (m - 1)! := (Nat.mul_factorial_pred (by omega)).symm
    have es : (l + m)! = (l + m) * (l + m - 1)! := (Nat.mul_factorial_pred (by omega)).symm
    rw [el] at bl
    rw [em] at bm
    rw [tabW, es, show l + m - a - c - 1 = l + m - a - c - 1 from rfl]
    push_cast at bl bm fa fla fc fmc fs ⊢
    field_simp
    linear_combination (-(((a + c - 1)! : ZMod p) * ((l + m - a - c - 1)! : ZMod p)) *
      ((l.choose a : ZMod p) * (a ! : ZMod p) * ((l - a)! : ZMod p))) * bm +
      (-(((a + c - 1)! : ZMod p) * ((l + m - a - c - 1)! : ZMod p)) * ((m : ZMod p) * ((m - 1)! : ZMod p))) * bl

/-- The table sum through the depth expansion: for `(l, m)` in the triangle,
`∑_{a,c} W(A) [Δ ≢ 0] = (p-1)! ∑_{j ≥ 1} (slm)^{j-1}/j! ∫ [z^{p-1}] Ĝ G^{j-1}`. -/
lemma row_sum_depth {k : ℕ × ℕ} (hk : k ∈ InvAux.Kset p) :
    ∑ a ∈ range (k.1 + 1), ∑ c ∈ range (k.2 + 1),
      (if ((a * k.2 : ℕ) : ZMod p) = ((c * k.1 : ℕ) : ZMod p) then 0 else tabW p k.1 k.2 a c) =
      (((p - 1)! : ℕ) : ZMod p) * ∑ j ∈ Ico 1 p, ((j ! : ℕ) : ZMod p)⁻¹ *
        (((k.1 : ZMod p) + k.2) * k.1 * k.2) ^ (j - 1) *
          betaI ((Ghat (k.1 : ZMod p) (k.2 : ZMod p) * Gser (k.1 : ZMod p) (k.2 : ZMod p) ^ (j - 1)).coeff (p - 1)) := by
  have hp2 : p ≠ 2 := by
    intro h; subst h; simp only [InvAux.Kset, mem_filter, mem_product, mem_range] at hk; omega
  have hk' := hk
  simp only [InvAux.Kset, mem_filter, mem_product, mem_range] at hk'
  obtain ⟨hk1, hk2⟩ := InvAux.kk_cast_ne_zero hk
  have hs : ((k.1 : ZMod p) + k.2) ≠ 0 := by
    have := InvAux.natCast_ne_zero (p := p) (n := k.1 + k.2) (by omega) (by omega); push_cast at this; exact this
  have hslm : ((k.1 : ZMod p) + k.2) * k.1 * k.2 ≠ 0 := mul_ne_zero (mul_ne_zero hs hk1) hk2
  have hf := InvAux.factorial_ne_zero (p := p) (n := p - 1) (by have := (Fact.out : p.Prime).pos; omega)
  rw [row_sum hk]
  have hD := congrArg betaI (Dpoly_eq hp2 k.1 k.2)
  rw [betaI_C_mul, map_sum] at hD
  simp only [betaI_C_mul] at hD
  have hD' : betaI (Dpoly p k.1 k.2) = (((p - 1)! : ℕ) : ZMod p) * ∑ j ∈ Ico 1 p, ((j ! : ℕ) : ZMod p)⁻¹ *
      (((k.1 : ZMod p) + k.2) * k.1 * k.2) ^ j *
        betaI ((Ghat (k.1 : ZMod p) (k.2 : ZMod p) * Gser (k.1 : ZMod p) (k.2 : ZMod p) ^ (j - 1)).coeff (p - 1)) := by
    rw [← hD]
    field_simp
  rw [hD', mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- **Lemma 3.9**, the table sum modulo `p` (Fermat form of `V_p - U_p ≡ -∑_s Φ_{p-1}(s)`):
`∑_A W(A) [Δ(A) ≢ 0] ≡ -3 B_{p-3} (mod p)`. Depth one vanishes, depth two gives `-3 B_{p-3}`, the deeper
terms vanish in the triangle sum. -/
theorem tableNZ_eq (hp5 : 5 ≤ p) : tableNZ p = -3 * ratMod p (bernoulli (p - 3)) := by
  set T : ℕ → ZMod p → ZMod p → ZMod p :=
    fun j x y => betaI ((Ghat x y * Gser x y ^ (j - 1)).coeff (p - 1)) with hT
  rw [tableNZ, sum_congr rfl fun k hk => row_sum_depth hk, ← mul_sum, sum_comm]
  have hf := InvAux.factorial_ne_zero (p := p) (n := p - 1) (by omega)
  rw [sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
  -- depth one
  have h1 : ∑ k ∈ InvAux.Kset p, ((1 ! : ℕ) : ZMod p)⁻¹ * (((k.1 : ZMod p) + k.2) * k.1 * k.2) ^ (1 - 1) *
      betaI ((Ghat (k.1 : ZMod p) (k.2 : ZMod p) * Gser (k.1 : ZMod p) (k.2 : ZMod p) ^ (1 - 1)).coeff (p - 1)) = 0 :=
    sum_eq_zero fun k _ => by rw [depth_one hp5, mul_zero]
  -- depth two
  have h2 : ∑ k ∈ InvAux.Kset p, ((2 ! : ℕ) : ZMod p)⁻¹ * (((k.1 : ZMod p) + k.2) * k.1 * k.2) ^ (2 - 1) *
      betaI ((Ghat (k.1 : ZMod p) (k.2 : ZMod p) * Gser (k.1 : ZMod p) (k.2 : ZMod p) ^ (2 - 1)).coeff (p - 1)) =
      ((((p - 1)! : ℕ) : ZMod p))⁻¹ * ratMod p (bernoulli (p - 3)) * (-3) := by
    have h2ne : ((2 ! : ℕ) : ZMod p) ≠ 0 := InvAux.factorial_ne_zero (by omega)
    rw [← tri_pair hp5, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := InvAux.kk_cast_ne_zero hk
    have hk' := hk
    simp only [InvAux.Kset, mem_filter, mem_product, mem_range] at hk'
    have hs : ((k.1 : ZMod p) + k.2) ≠ 0 := by
      have := InvAux.natCast_ne_zero (p := p) (n := k.1 + k.2) (by omega) (by omega); push_cast at this; exact this
    have hslm : ((k.1 : ZMod p) + k.2) * k.1 * k.2 ≠ 0 := mul_ne_zero (mul_ne_zero hs hk1) hk2
    rw [pow_one, mul_assoc, depth_two hp5 _ _ hslm, Nat.factorial_two]
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by simpa using h2ne
    push_cast at h2' ⊢
    field_simp
  -- deep terms
  have h3 : ∑ j ∈ Ico (1 + 1 + 1) p, ∑ k ∈ InvAux.Kset p, ((j ! : ℕ) : ZMod p)⁻¹ *
      (((k.1 : ZMod p) + k.2) * k.1 * k.2) ^ (j - 1) *
        betaI ((Ghat (k.1 : ZMod p) (k.2 : ZMod p) * Gser (k.1 : ZMod p) (k.2 : ZMod p) ^ (j - 1)).coeff (p - 1)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_Ico] at hj
    by_cases hjp : 2 * j ≤ p - 1
    · have hhom := deep_hom (p := p) (j := j) (by omega) hjp
      have htri := tri_hom (p := p) (q := j - 1) (e := p - 1 - 2 * j) (by omega) (by omega) hhom
      rw [← mul_zero ((j ! : ℕ) : ZMod p)⁻¹, ← htri, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [mul_pow]
      ring
    · refine sum_eq_zero fun k _ => ?_
      rw [deep_zero (by omega), map_zero, mul_zero]
  rw [h1, h2, h3]
  field_simp
  ring

/-! ### The bridge to `U_p` and `V_p` -/

/-- Vandermonde over the admissible entries: `∑_a binom(l, a) binom(m, r - a) = binom(l + m, r)`. -/
lemma vandermonde_filter (l m r : ℕ) :
    ∑ a ∈ (range (l + 1)).filter (fun a => a ≤ r ∧ r - a ≤ m), l.choose a * m.choose (r - a) = (l + m).choose r := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_subset (fun a ha => by simp only [mem_filter, mem_range] at ha ⊢; omega) fun a ha hn => ?_
  simp only [mem_filter, mem_range, not_and, not_le] at ha hn
  rcases Nat.lt_or_ge l a with h | h
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (hn (by omega) (by omega)), mul_zero]

/-- One column sum: `∑_a W(A) [Δ ≢ 0] = (1 - h(s, l, r))/(l (s-l) r (s-r))` (Vandermonde; the entry with
`Δ ≡ 0` is the residue of `lr/s`). -/
lemma column_sum {s l r : ℕ} (hs : s < p) (hl : 1 ≤ l) (hls : l < s) (hr : 1 ≤ r) (hrs : r < s) :
    ∑ a ∈ (range (l + 1)).filter (fun a => a ≤ r ∧ r - a ≤ s - l),
      (if ((a * (s - l) : ℕ) : ZMod p) = (((r - a) * l : ℕ) : ZMod p) then 0 else tabW p l (s - l) a (r - a)) =
      (1 - hTable p s l r) * ((l : ZMod p) * (s - l : ℕ) * r * (s - r : ℕ))⁻¹ := by
  set F := (range (l + 1)).filter (fun a => a ≤ r ∧ r - a ≤ s - l) with hF
  set K := ((l : ZMod p) * (s - l : ℕ) * r * (s - r : ℕ))⁻¹ with hK
  have hsne : (s : ZMod p) ≠ 0 := InvAux.natCast_ne_zero (by omega) hs
  have hbin : ((s.choose r : ℕ) : ZMod p) ≠ 0 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial (show r ≤ s by omega))
    intro h0; rw [Nat.cast_mul, Nat.cast_mul, h0, zero_mul, zero_mul] at hc
    exact InvAux.factorial_ne_zero (p := p) hs hc.symm
  -- the weight is hypergeometric
  have hw : ∀ a ∈ F, tabW p l (s - l) a (r - a) =
      K * (((l.choose a * (s - l).choose (r - a) : ℕ) : ZMod p) / (s.choose r : ZMod p)) := by
    intro a ha
    simp only [hF, mem_filter, mem_range] at ha
    rw [tabW, hK, show a + (r - a) - 1 = r - 1 by omega, show l + (s - l) - a - (r - a) - 1 = s - r - 1 by omega,
      show l + (s - l) = s by omega]
    have b1 := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial (show a ≤ l by omega))
    have b2 := congrArg (Nat.cast : ℕ → ZMod p)
      (Nat.choose_mul_factorial_mul_factorial (show r - a ≤ s - l by omega))
    have b3 := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial (show r ≤ s by omega))
    have e1 : l ! = l * (l - 1)! := (Nat.mul_factorial_pred (by omega)).symm
    have e2 : (s - l)! = (s - l) * (s - l - 1)! := (Nat.mul_factorial_pred (by omega)).symm
    have e3 : r ! = r * (r - 1)! := (Nat.mul_factorial_pred (by omega)).symm
    have e4 : (s - r)! = (s - r) * (s - r - 1)! := (Nat.mul_factorial_pred (by omega)).symm
    rw [e1] at b1; rw [e2] at b2; rw [e3, e4] at b3
    have f1 := InvAux.factorial_ne_zero (p := p) (n := a) (by omega)
    have f2 := InvAux.factorial_ne_zero (p := p) (n := l - a) (by omega)
    have f3 := InvAux.factorial_ne_zero (p := p) (n := r - a) (by omega)
    have f4 := InvAux.factorial_ne_zero (p := p) (n := s - l - (r - a)) (by omega)
    have f5 := InvAux.factorial_ne_zero (p := p) (n := s) hs
    have n1 := InvAux.natCast_ne_zero (p := p) (n := l) (by omega) (by omega)
    have n2 := InvAux.natCast_ne_zero (p := p) (n := s - l) (by omega) (by omega)
    have n3 := InvAux.natCast_ne_zero (p := p) (n := r) (by omega) (by omega)
    have n4 := InvAux.natCast_ne_zero (p := p) (n := s - r) (by omega) (by omega)
    rw [show l - a = l - a from rfl, show s - l - (r - a) = s - l - (r - a) from rfl] at *
    push_cast at b1 b2 b3 f1 f2 f3 f4 f5 n1 n2 n3 n4 hbin ⊢
    field_simp
    linear_combination ((l : ZMod p) * ((l - 1)! : ZMod p) * ((s - l : ℕ) : ZMod p) * ((s - l - 1)! : ZMod p)) * b3 -
      ((s ! : ZMod p) * ((((s - l).choose (r - a) : ℕ) : ZMod p) * ((r - a)! : ZMod p) *
        ((s - l - (r - a))! : ZMod p))) * b1 -
      ((s ! : ZMod p) * (l : ZMod p) * ((l - 1)! : ZMod p)) * b2
  -- split off the entry with `Δ ≡ 0`
  have hsum1 : ∑ a ∈ F, tabW p l (s - l) a (r - a) = K := by
    rw [sum_congr rfl hw, ← mul_sum, ← sum_div]
    have hv := congrArg (Nat.cast : ℕ → ZMod p) (vandermonde_filter l (s - l) r)
    push_cast at hv ⊢
    rw [show l + (s - l) = s by omega] at hv
    rw [hv, div_self hbin, mul_one]
  have hzero : ∀ a ∈ F, (((a * (s - l) : ℕ) : ZMod p) = (((r - a) * l : ℕ) : ZMod p)) ↔
      a = ((l * r : ZMod p) / s).val := by
    intro a ha
    simp only [hF, mem_filter, mem_range] at ha
    constructor
    · intro h
      have h' : (a : ZMod p) * s = l * r := by
        push_cast [Nat.cast_sub (show a ≤ r by omega), Nat.cast_sub (show l ≤ s by omega)] at h
        linear_combination h
      have : (a : ZMod p) = (l * r : ZMod p) / s := by rw [← h']; field_simp
      rw [← this, ZMod.val_cast_of_lt (by omega)]
    · intro h
      have : (a : ZMod p) = (l * r : ZMod p) / s := by rw [h, ZMod.natCast_zmod_val]
      push_cast [Nat.cast_sub (show a ≤ r by omega), Nat.cast_sub (show l ≤ s by omega)]
      rw [this]; field_simp
  have hsplit : ∀ a ∈ F, (if ((a * (s - l) : ℕ) : ZMod p) = (((r - a) * l : ℕ) : ZMod p) then 0
      else tabW p l (s - l) a (r - a)) = tabW p l (s - l) a (r - a) -
        if a = ((l * r : ZMod p) / s).val then tabW p l (s - l) a (r - a) else 0 := by
    intro a ha
    by_cases h : a = ((l * r : ZMod p) / s).val
    · rw [ite_eq_left ((hzero a ha).2 h), ite_eq_left h, sub_self]
    · rw [ite_eq_right (fun h' => h ((hzero a ha).1 h')), ite_eq_right h, sub_zero]
  rw [sum_congr rfl hsplit, sum_sub_distrib, hsum1, sum_ite_eq']
  rw [hTable]
  by_cases hmem : ((l * r : ZMod p) / s).val ∈ F
  · rw [ite_eq_left hmem, hw _ hmem]
    simp only [hF, mem_filter, mem_range] at hmem
    rw [ite_eq_left ⟨by omega, hmem.2.1, hmem.2.2⟩]
    ring
  · rw [ite_eq_right hmem]
    simp only [hF, mem_filter, mem_range, not_and] at hmem
    rw [ite_eq_right (fun h => hmem (by omega) h.2.1 h.2.2)]
    ring

/-- Grouping the tables with row sums `l, m` by their first column sum `r`. -/
lemma inner_reindex {l m : ℕ} (G : ℕ → ℕ → ZMod p) (h0 : G 0 0 = 0) (hlm : G l m = 0) :
    ∑ a ∈ range (l + 1), ∑ c ∈ range (m + 1), G a c =
      ∑ r ∈ Icc 1 (l + m - 1), ∑ a ∈ (range (l + 1)).filter (fun a => a ≤ r ∧ r - a ≤ m), G a (r - a) := by
  rw [← sum_product', ← sum_fiberwise_of_maps_to (s := range (l + 1) ×ˢ range (m + 1)) (t := range (l + m + 1))
    (g := fun x => x.1 + x.2) (fun x hx => by simp only [mem_product, mem_range] at hx ⊢; omega)]
  have hfib : ∀ r ∈ range (l + m + 1), ∑ x ∈ (range (l + 1) ×ˢ range (m + 1)).filter (fun x => x.1 + x.2 = r),
      G x.1 x.2 = ∑ a ∈ (range (l + 1)).filter (fun a => a ≤ r ∧ r - a ≤ m), G a (r - a) := by
    intro r _
    symm
    refine sum_nbij' (fun a => (a, r - a)) (fun x => x.1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_range, mem_product] at ha ⊢
      omega
    · intro x hx
      simp only [mem_filter, mem_range, mem_product] at hx ⊢
      omega
    · intro a _; rfl
    · intro x hx
      simp only [mem_filter, mem_range, mem_product] at hx
      ext <;> simp; omega
    · intro a _; rfl
  rw [sum_congr rfl hfib]
  symm
  refine sum_subset (fun r hr => by simp only [mem_Icc, mem_range] at hr ⊢; omega) fun r hr hr' => ?_
  simp only [mem_Icc, mem_range, not_and, not_le] at hr hr'
  refine sum_eq_zero fun a ha => ?_
  simp only [mem_filter, mem_range] at ha
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; rw [show a = 0 by omega]; exact h0
  · have hr2 : r = l + m := by
      by_contra hne; exact absurd (hr' h) (by omega)
    rw [show a = l by omega, show r - l = m by omega]; exact hlm

/-- The triangle `k_1, k_2 ≥ 1`, `k_1 + k_2 < p` in coordinates `s = k_1 + k_2`, `l = k_1`. -/
lemma sum_Kset_sl (f : ℕ → ℕ → ZMod p) :
    ∑ k ∈ InvAux.Kset p, f k.1 k.2 = ∑ s ∈ Icc 2 (p - 1), ∑ l ∈ Icc 1 (s - 1), f l (s - l) := by
  rw [sum_sigma']
  refine sum_nbij' (fun k => ⟨k.1 + k.2, k.1⟩) (fun x => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [InvAux.Kset, mem_filter, mem_product, mem_range] at hk
    simp only [mem_sigma, mem_Icc]
    omega
  · intro x hx
    simp only [mem_sigma, mem_Icc] at hx
    simp only [InvAux.Kset, mem_filter, mem_product, mem_range]
    omega
  · intro k hk
    simp only [InvAux.Kset, mem_filter, mem_product, mem_range] at hk
    ext <;> simp
  · intro x hx
    simp only [mem_sigma, mem_Icc] at hx
    ext <;> simp; omega
  · intro k hk
    simp only [InvAux.Kset, mem_filter, mem_product, mem_range] at hk
    simp

/-- `V_p - U_p = -∑_A W(A) [Δ(A) ≢ 0]`: the table sum in the form of Proposition 3.8. -/
theorem Vsum_sub_Usum : Vsum p - Usum p = -tableNZ p := by
  have key : tableNZ p = Usum p - Vsum p := by
    rw [tableNZ, sum_Kset_sl (fun l m => ∑ a ∈ range (l + 1), ∑ c ∈ range (m + 1),
      if ((a * m : ℕ) : ZMod p) = ((c * l : ℕ) : ZMod p) then 0 else tabW p l m a c), Usum, Vsum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    simp only [mem_Icc] at hs hl
    rw [inner_reindex (fun a c => if ((a * (s - l) : ℕ) : ZMod p) = ((c * l : ℕ) : ZMod p) then 0
      else tabW p l (s - l) a c) (by simp) (by simp [mul_comm]), show l + (s - l) - 1 = s - 1 by omega,
      ← sum_sub_distrib]
    refine sum_congr rfl fun r hr => ?_
    simp only [mem_Icc] at hr
    rw [column_sum (by omega) hl.1 (by omega) hr.1 (by omega)]
    ring
  rw [key]; ring

end TableNZ

variable {p}

/-- **Lemma 3.9**, consequence: `V_p - U_p ≡ 3 B_{p-3} (mod p)` for primes `p ≥ 5`. -/
theorem table_sum_mod (hp5 : 5 ≤ p) : Vsum p - Usum p = 3 * ratMod p (bernoulli (p - 3)) := by
  rw [Vsum_sub_Usum, tableNZ_eq hp5]; ring

end AlonTarsiTwoP
