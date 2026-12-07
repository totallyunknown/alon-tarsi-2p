/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Compression
import AlonTarsiTwoP.Wolstenholme

/-!
# The dimension of `E` (Section 2.3)

* `choose_eq_W`: by Wolstenholme's theorem (`AlonTarsiTwoP.wolstenholme`), `binom(2p, p) = 2 + p^3 W_p` for primes
  `p ≥ 5`.
* `dimE_eq`: `dim E = binom(binom(2p, p), p)`.
* `dimE_modEq` (**Lemma 2.3**): `dim E ≡ p^2 W_p (mod p^3)` for `p ≥ 5`.
-/

namespace AlonTarsiTwoP

open Finset
open scoped Nat

variable {p : ℕ}

/-- `binom(2p, p) = 2 + p^3 W_p` for primes `p ≥ 5`. -/
theorem choose_eq_W (hp : p.Prime) (hp5 : 5 ≤ p) : (Nat.choose (2 * p) p : ℤ) = 2 + (p : ℤ) ^ 3 * W p := by
  have h := wolstenholme hp hp5
  rw [W, Int.mul_ediv_cancel' h]; ring

/-- `dim E = binom(binom(2r, r), r)`. -/
theorem dimE_eq (r : ℕ) : dimE r = Nat.choose (Nat.choose (2 * r) r) r := by
  rw [dimE, Fintype.card_finset_len, Fintype.card_finset_len, Fintype.card_fin]

/-- `p^3 ∣ binom(m, k)` for `0 < k < p` if `p^3 ∣ m`. -/
lemma pow_three_dvd_choose (hp : p.Prime) {m k : ℕ} (hm : p ^ 3 ∣ m) (hk : 0 < k) (hkp : k < p) :
    p ^ 3 ∣ m.choose k := by
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · subst h0; rw [Nat.choose_eq_zero_of_lt hk]; exact dvd_zero _
  have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
  rw [Nat.sub_add_cancel hmpos, Nat.sub_add_cancel hk] at h
  have hcop : Nat.Coprime (p ^ 3) k := Nat.Coprime.pow_left 3 (Nat.coprime_of_lt_prime hk.ne' hkp hp)
  have : p ^ 3 ∣ m.choose k * k := h ▸ dvd_mul_of_dvd_left hm _
  exact hcop.dvd_of_dvd_mul_right this

/-- **Lemma 2.3.** For a prime `p ≥ 5`, `dim E = binom(binom(2p, p), p) ≡ p^2 W_p (mod p^3)`. -/
theorem dimE_modEq (hp : p.Prime) (hp5 : 5 ≤ p) : (dimE p : ℤ) ≡ (p : ℤ) ^ 2 * W p [ZMOD (p : ℤ) ^ 3] := by
  have := Fact.mk hp
  set c := (2 * p).choose p with hcdef
  have hc2 : 2 ≤ c := by
    have h1 : (2 * p).choose 1 ≤ (2 * p).choose p := by
      rw [show 2 * p = p + p by ring]
      exact Nat.choose_le_middle 1 (p + p) |>.trans (by rw [show (p + p) / 2 = p by omega])
    rw [Nat.choose_one_right] at h1
    omega
  obtain ⟨Wz, hWz⟩ := wolstenholme hp hp5
  have hWzW : W p = Wz := by
    rw [W, hWz]; exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  have hWnn : 0 ≤ Wz := by
    have h0 : (0 : ℤ) ≤ (c : ℤ) - 2 := by omega
    rw [hWz] at h0
    exact nonneg_of_mul_nonneg_right (by rwa [mul_comm] at h0) (by positivity)
  obtain ⟨Wn, rfl⟩ := Int.eq_ofNat_of_zero_le hWnn
  set m := c - 2 with hmdef
  have hm : m = p ^ 3 * Wn := by
    have : ((c - 2 : ℕ) : ℤ) = (p : ℤ) ^ 3 * Wn := by push_cast [Nat.cast_sub hc2]; exact hWz
    exact_mod_cast this
  rw [hWzW, dimE_eq, ← hcdef, show c = 2 + m by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum : ∑ k ∈ range (p.succ), (2 : ℕ).choose (k, p - k).1 * m.choose (k, p - k).2 =
      ∑ k ∈ range 3, (2 : ℕ).choose k * m.choose (p - k) := by
    symm
    refine sum_subset (by intro k hk; simp at hk ⊢; omega) fun k hk hk3 => ?_
    simp at hk hk3
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [hsum]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self, one_mul, Nat.sub_zero]
  have hd1 : p ^ 3 ∣ m.choose (p - 1) := pow_three_dvd_choose hp (hm ▸ dvd_mul_right _ _) (by omega) (by omega)
  have hd2 : p ^ 3 ∣ m.choose (p - 2) := pow_three_dvd_choose hp (hm ▸ dvd_mul_right _ _) (by omega) (by omega)
  -- the main term
  have hmain : (m.choose p : ℤ) ≡ (p : ℤ) ^ 2 * Wn [ZMOD (p : ℤ) ^ 3] := by
    rcases Nat.eq_zero_or_pos Wn with h0 | hWpos
    · subst h0; simp at hm; rw [hm, Nat.choose_eq_zero_of_lt hp.pos]; simp
    have hmpos : 0 < m := by rw [hm]; positivity
    have h := Nat.add_one_mul_choose_eq (m - 1) (p - 1)
    rw [Nat.sub_add_cancel hmpos, Nat.sub_add_cancel hp.one_lt.le] at h
    -- `C(m, p) = p^2 Wn C(m-1, p-1)`
    have hCm : m.choose p = p ^ 2 * Wn * (m - 1).choose (p - 1) := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      rw [← h, hm]; ring
    -- Lucas: `C(m-1, p-1) ≡ 1 (mod p)`
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m - 1) (k := p - 1)
    have hmod : (m - 1) % p = p - 1 := by
      have hpm : p ∣ m := hm ▸ (dvd_pow_self p (by norm_num)).mul_right _
      obtain ⟨q, hq⟩ := hpm
      have hq0 : 0 < q := by rw [hq] at hmpos; exact Nat.pos_of_mul_pos_left hmpos
      have e : p * q = p * (q - 1) + p := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega]
        ring
      have hp1 := hp.one_lt
      rw [hq, show p * q - 1 = (p - 1) + p * (q - 1) by omega]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.mod_eq_of_lt (by omega), Nat.choose_self, one_mul,
      Nat.div_eq_of_lt (show p - 1 < p by omega), Nat.choose_zero_right] at hluc
    have hluc' : ((m - 1).choose (p - 1) : ℤ) ≡ 1 [ZMOD p] := by exact_mod_cast (Int.natCast_modEq_iff.mpr hluc)
    obtain ⟨t, ht⟩ := (Int.ModEq.dvd hluc'.symm)
    rw [hCm]
    push_cast
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    exact ⟨Wn * t, by rw [show ((m - 1).choose (p - 1) : ℤ) = 1 + p * t by linear_combination ht]; ring⟩
  obtain ⟨a1, ha1⟩ := hd1
  obtain ⟨a2, ha2⟩ := hd2
  push_cast
  rw [ha1, ha2]
  push_cast
  have h0 : 2 * ((p : ℤ) ^ 3 * a1) + (p : ℤ) ^ 3 * a2 ≡ 0 [ZMOD (p : ℤ) ^ 3] := by
    rw [Int.modEq_zero_iff_dvd]
    exact ⟨2 * a1 + a2, by ring⟩
  calc ((m.choose p : ℕ) : ℤ) + 2 * ((p : ℤ) ^ 3 * a1) + (p : ℤ) ^ 3 * a2
      = (m.choose p : ℤ) + (2 * ((p : ℤ) ^ 3 * a1) + (p : ℤ) ^ 3 * a2) := by ring
    _ ≡ (m.choose p : ℤ) + 0 [ZMOD (p : ℤ) ^ 3] := Int.ModEq.add_left _ h0
    _ ≡ (p : ℤ) ^ 2 * Wn [ZMOD (p : ℤ) ^ 3] := by rw [add_zero]; exact hmain

end AlonTarsiTwoP
