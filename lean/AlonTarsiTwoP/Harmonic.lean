/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Dimension
import AlonTarsiTwoP.Wolstenholme

/-!
# Harmonic sums and Glaisher's congruence (Lemma 3.7 and equation (1.1))

Rational numbers whose denominator is prime to `p` (`PInt p`) are reduced modulo `p` by `ratMod p`, which agrees with
the cast `ℚ → ZMod p` (`ratMod_eq_cast`); on `p`-integral rationals this cast is additive and multiplicative. The Bernoulli numbers are
Mathlib's `bernoulli` (`z / (e^z - 1) = ∑ B_j z^j / j!`, the convention of the paper; only even indices occur).

* `pint_bernoulli`: `B_j` is `p`-integral for `j ≤ p - 2` (von Staudt-Clausen); `faulhaber_mod`: Faulhaber's formula
  modulo `p` for exponents `k ≤ p - 2`.
* `harmonic_sum` (**Lemma 3.7**, first part): `∑_{k=1}^{p-1} H_k / k^2 ≡ B_{p-3} (mod p)`, `H_k = ∑_{i ≤ k} 1/i`.
* `S_modEq` (**Lemma 3.7**, second part): `S = ∑_{k,l,h > 0, k+l+h = p} 1/(klh) ≡ -2 B_{p-3} (mod p)` (`Ssum`, defined
  in `AlonTarsiTwoP.Wolstenholme`).
* `glaisher` (**equation (1.1)**): `W_p ≡ -(4/3) B_{p-3} (mod p)`. The paper cites it (Glaisher's congruence
  `binom(2p-1, p-1) ≡ 1 - (2/3) p^3 B_{p-3} (mod p^4)`); here it is proved from `W_p ≡ (2/3) S (mod p)`
  (`W_modEq_S` in `AlonTarsiTwoP.Wolstenholme`), an elementary consequence of `binom(2p-1, p-1) = ∏_{k<p} (1 + p/k)`,
  and `S_modEq`.
-/

namespace AlonTarsiTwoP

open Finset
open scoped Nat

/-- The reduction modulo `p` of a rational number (meaningful when the denominator is prime to `p`). -/
def ratMod (p : ℕ) (q : ℚ) : ZMod p := (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ratMod p q` is the image of `q` under the cast `ℚ → ZMod p` of the field `ZMod p`. -/
lemma ratMod_eq_cast (q : ℚ) : ratMod p q = (q : ZMod p) := by
  rw [ratMod, Rat.cast_def, div_eq_mul_inv]

/-- The harmonic number `H_k = ∑_{i=1}^k 1/i` in `ZMod p`. -/
def harmonicMod (p : ℕ) (k : ℕ) : ZMod p := ∑ i ∈ Icc 1 k, ((i : ZMod p))⁻¹

/-! ## `p`-integral rationals and Faulhaber's formula modulo `p` -/

/-- `q` is `p`-integral: its denominator is not divisible by `p`. -/
def PInt (p : ℕ) (q : ℚ) : Prop := ((q.den : ℕ) : ZMod p) ≠ 0

omit hp in
/-- `p`-integrality via divisibility. -/
lemma pint_iff (q : ℚ) : PInt p q ↔ ¬ p ∣ q.den := by
  rw [PInt, Ne, ZMod.natCast_eq_zero_iff]

lemma PInt.add {q r : ℚ} (hq : PInt p q) (hr : PInt p r) : PInt p (q + r) := by
  rw [pint_iff] at *
  intro h
  rcases (Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.add_den_dvd q r)) with h' | h'
  · exact hq h'
  · exact hr h'

lemma PInt.mul {q r : ℚ} (hq : PInt p q) (hr : PInt p r) : PInt p (q * r) := by
  rw [pint_iff] at *
  intro h
  rcases (Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.mul_den_dvd q r)) with h' | h'
  · exact hq h'
  · exact hr h'

omit hp in
lemma PInt.neg {q : ℚ} (hq : PInt p q) : PInt p (-q) := by
  rw [PInt, Rat.den_neg_eq_den]; exact hq

lemma PInt.intCast (z : ℤ) : PInt p (z : ℚ) := by
  rw [PInt, Rat.den_intCast]; simp

lemma PInt.natCast (n : ℕ) : PInt p (n : ℚ) := by
  have := PInt.intCast (p := p) (n : ℤ); simpa using this

omit hp in
lemma PInt.inv_natCast {n : ℕ} (hn : 0 < n) (hnp : n < p) : PInt p ((n : ℚ)⁻¹) := by
  rw [pint_iff, Rat.inv_natCast_den]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  exact Nat.not_dvd_of_pos_of_lt hn hnp

lemma cast_add_pint {q r : ℚ} (hq : PInt p q) (hr : PInt p r) : ((q + r : ℚ) : ZMod p) = q + r :=
  Rat.cast_add_of_ne_zero hq hr

lemma cast_mul_pint {q r : ℚ} (hq : PInt p q) (hr : PInt p r) : ((q * r : ℚ) : ZMod p) = q * r :=
  Rat.cast_mul_of_ne_zero hq hr

lemma PInt.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, PInt p (f i)) : PInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PInt.natCast (p := p) 0
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma cast_sum_pint {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, PInt p (f i)) :
    ((∑ i ∈ s, f i : ℚ) : ZMod p) = ∑ i ∈ s, (f i : ZMod p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, cast_add_pint (h a (mem_insert_self a s))
      (PInt.sum s f fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

/-- The Bernoulli numbers `B_j`, `j ≤ p - 2`, are `p`-integral (von Staudt-Clausen). -/
lemma pint_bernoulli {j : ℕ} (hj : j + 2 ≤ p) : PInt p (bernoulli j) := by
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | hodd
  · rw [show j = 2 * k by omega] at hj ⊢
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    have hB : bernoulli (2 * k) = z - ∑ q ∈ range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q := by
      rw [hz]; ring
    rw [hB, sub_eq_add_neg]
    refine (PInt.intCast z).add (PInt.sum _ _ fun q hq => ?_).neg
    simp only [mem_filter, mem_range] at hq
    rw [one_div]
    exact PInt.inv_natCast hq.2.1.pos (by omega)
  · rcases Nat.lt_or_ge j 2 with h1 | h1
    · have : j = 1 := by obtain ⟨k, hk⟩ := hodd; omega
      subst this
      rw [bernoulli_one]
      have := (PInt.inv_natCast (p := p) (n := 2) (by norm_num) (by omega)).neg
      simpa [neg_div] using this
    · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simpa using PInt.natCast (p := p) 0


lemma cast_natCast_inv {n : ℕ} (hn : 0 < n) (hnp : n < p) : (((n : ℚ)⁻¹ : ℚ) : ZMod p) = (n : ZMod p)⁻¹ := by
  have h := cast_mul_pint (p := p) (PInt.inv_natCast hn hnp) (PInt.natCast n)
  rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne'), Rat.cast_one, Rat.cast_natCast] at h
  exact (eq_inv_of_mul_eq_one_left h.symm)

/-- Faulhaber's formula modulo `p` for exponents `k ≤ p - 2`. -/
lemma faulhaber_mod (n k : ℕ) (hk : k + 2 ≤ p) :
    ∑ i ∈ range n, ((i : ZMod p)) ^ k = ∑ j ∈ range (k + 1), ((bernoulli j : ℚ) : ZMod p) *
      ((k + 1).choose j : ZMod p) * (n : ZMod p) ^ (k + 1 - j) * ((k + 1 : ℕ) : ZMod p)⁻¹ := by
  have h := congrArg (fun q : ℚ => (q : ZMod p)) (sum_range_pow n k)
  have hterm : ∀ j ∈ range (k + 1), bernoulli j * ((k + 1).choose j) * (n : ℚ) ^ (k + 1 - j) / (k + 1) =
      bernoulli j * (((k + 1).choose j * n ^ (k + 1 - j) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)⁻¹ := by
    intro j _; push_cast; ring
  rw [sum_congr rfl hterm] at h
  have hP : ∀ j ∈ range (k + 1), PInt p (bernoulli j * (((k + 1).choose j * n ^ (k + 1 - j) : ℕ) : ℚ) *
      ((k + 1 : ℕ) : ℚ)⁻¹) := by
    intro j hj
    rw [mem_range] at hj
    exact ((pint_bernoulli (by omega)).mul (PInt.natCast _)).mul (PInt.inv_natCast (by omega) (by omega))
  rw [cast_sum_pint _ _ hP, cast_sum_pint _ _ (fun i _ => by
    have := PInt.natCast (p := p) (i ^ k); push_cast at this; exact this)] at h
  rw [← h.trans (sum_congr rfl fun j hj => ?_)]
  · refine sum_congr rfl fun i _ => by norm_cast
  · rw [mem_range] at hj
    rw [cast_mul_pint ((pint_bernoulli (by omega)).mul (PInt.natCast _)) (PInt.inv_natCast (by omega) (by omega)),
      cast_mul_pint (pint_bernoulli (by omega)) (PInt.natCast _), Rat.cast_natCast,
      cast_natCast_inv (by omega) (by omega)]
    push_cast; ring


lemma inv_eq_pow_sub_two {x : ZMod p} (hx : x ≠ 0) : x⁻¹ = x ^ (p - 2) := by
  have h := ZMod.pow_card_sub_one_eq_one hx
  have hp2 : p - 1 = (p - 2) + 1 := by have := hp.out.two_le; omega
  rw [hp2, pow_succ] at h
  exact (eq_inv_of_mul_eq_one_left h).symm

lemma natCast_ne_zero_of_lt {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hk hkp

/-- `∑_{0<k<p} k^e = 0` for `0 < e < p - 1` and `= -1` for `e = 0`. -/
lemma sum_Ico_pow (e : ℕ) (he : e < p - 1) :
    ∑ k ∈ Ico 1 p, (k : ZMod p) ^ e = if e = 0 then -1 else 0 := by
  have h1 : ∑ k ∈ Ico 1 p, (k : ZMod p) ^ e = ∑ k ∈ range p, (k : ZMod p) ^ e - (0 : ZMod p) ^ e := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.out.pos]; simp
  have h2 : ∑ k ∈ range p, (k : ZMod p) ^ e = ∑ x : ZMod p, x ^ e := by
    refine Finset.sum_nbij' (fun k => (k : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro k _; exact mem_univ _
    · intro x _; exact mem_range.2 (ZMod.val_lt x)
    · intro k hk; exact ZMod.val_cast_of_lt (mem_range.1 hk)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro k _; rfl
  rw [h1, h2, FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) e (by rw [ZMod.card]; exact he)]
  split_ifs with h
  · subst h; simp
  · simp [zero_pow h]

variable (p) in
/-- The Bernoulli number `B_j` modulo `p`. -/
noncomputable def bMod (j : ℕ) : ZMod p := ((bernoulli j : ℚ) : ZMod p)

/-- Lemma 3.7, first part, with `B_{p-3}` reduced by `Rat.cast`. -/
theorem harmonic_sum_cast (hp5 : 5 ≤ p) :
    ∑ k ∈ Icc 1 (p - 1), (∑ i ∈ Icc 1 k, ((i : ZMod p))⁻¹) / (k : ZMod p) ^ 2 = bMod p (p - 3) := by
  have hIcc : Icc 1 (p - 1) = Ico 1 p := by ext k; simp; omega
  rw [hIcc]
  -- `H_k = ∑_{i<k} i^{p-2} + k⁻¹`
  have hH : ∀ k ∈ Ico 1 p, ∑ i ∈ Icc 1 k, ((i : ZMod p))⁻¹ =
      ∑ i ∈ range k, (i : ZMod p) ^ (p - 2) + (k : ZMod p)⁻¹ := by
    intro k hk
    rw [mem_Ico] at hk
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega), range_eq_Ico,
      sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]
    simp only [Nat.cast_zero, zero_pow (by omega : p - 2 ≠ 0), zero_add]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    exact inv_eq_pow_sub_two (natCast_ne_zero_of_lt (by omega) (by omega))
  rw [sum_congr rfl fun k hk => by rw [hH k hk]]
  simp only [add_div, sum_add_distrib]
  -- the diagonal term vanishes
  have hdiag : ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ / (k : ZMod p) ^ 2 = 0 := by
    have := Wolstenholme.sum_inv_pow_eq_zero (p := p) 3 (by norm_num) (by omega)
    rw [← this]
    refine sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, ← inv_pow]; ring
  rw [hdiag, add_zero]
  -- Faulhaber
  have hF : ∀ k ∈ Ico 1 p, (∑ i ∈ range k, (i : ZMod p) ^ (p - 2)) / (k : ZMod p) ^ 2 =
      ∑ j ∈ range (p - 1), bMod p j * ((p - 1).choose j : ZMod p) * ((p - 1 : ℕ) : ZMod p)⁻¹ *
        (k : ZMod p) ^ (p - 3 + (p - 1 - j)) := by
    intro k hk
    rw [mem_Ico] at hk
    have hk0 := natCast_ne_zero_of_lt (p := p) (by omega) hk.2
    rw [faulhaber_mod k (p - 2) (by omega), show p - 2 + 1 = p - 1 by omega, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← inv_pow, inv_eq_pow_sub_two hk0, ← pow_mul, pow_add, bMod]
    have : (k : ZMod p) ^ ((p - 2) * 2) = (k : ZMod p) ^ (p - 3) := by
      have h1 := ZMod.pow_card_sub_one_eq_one hk0
      rw [show (p - 2) * 2 = (p - 3) + (p - 1) by omega, pow_add, h1, mul_one]
    rw [this]; ring
  rw [sum_congr rfl hF, sum_comm]
  simp only [← mul_sum]
  -- evaluate the power sums
  have hS : ∀ j ∈ range (p - 1), ∑ k ∈ Ico 1 p, (k : ZMod p) ^ (p - 3 + (p - 1 - j)) =
      if j = p - 3 then -1 else 0 := by
    intro j hj
    rw [mem_range] at hj
    have hred : ∀ k ∈ Ico 1 p, (k : ZMod p) ^ (p - 3 + (p - 1 - j)) =
        (k : ZMod p) ^ (if j ≤ p - 3 then p - 3 - j else p - 2) := by
      intro k hk
      rw [mem_Ico] at hk
      have h1 := ZMod.pow_card_sub_one_eq_one (natCast_ne_zero_of_lt (p := p) (by omega) hk.2)
      split_ifs with hj3
      · rw [show p - 3 + (p - 1 - j) = (p - 3 - j) + (p - 1) by omega, pow_add, h1, mul_one]
      · rw [show p - 3 + (p - 1 - j) = p - 2 by omega]
    rw [sum_congr rfl hred, sum_Ico_pow _ (by split_ifs <;> omega)]
    split_ifs <;> first | rfl | omega
  rw [sum_congr rfl fun j hj => by rw [hS j hj]]
  simp only [mul_ite, mul_neg, mul_one, mul_zero, sum_ite_eq', mem_range, show p - 3 < p - 1 by omega,
    ↓reduceIte]
  -- `binom(p-1, p-3) / (p - 1) ≡ -1`
  have hC : ((p - 1).choose (p - 3) : ZMod p) * ((p - 1 : ℕ) : ZMod p)⁻¹ = -1 := by
    have h1 := Nat.add_one_mul_choose_eq (p - 2) 1
    rw [show p - 2 + 1 = p - 1 by omega, Nat.choose_one_right] at h1
    rw [Nat.choose_symm_of_eq_add (show p - 1 = p - 3 + 2 by omega)]
    have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self]; ring
    have h2 : (((p - 1).choose 2 : ℕ) : ZMod p) * 2 = ((p - 1 : ℕ) : ZMod p) * ((p - 2 : ℕ) : ZMod p) := by
      have := congrArg (Nat.cast : ℕ → ZMod p) h1
      simp only [Nat.cast_mul, show (1 : ℕ) + 1 = 2 from rfl, Nat.cast_ofNat] at this
      exact this.symm
    have hcast2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    rw [hcast, hcast2] at h2
    have h20 : (2 : ZMod p) ≠ 0 := by
      have := natCast_ne_zero_of_lt (p := p) (k := 2) (by norm_num) (by omega); simpa using this
    have hc1 : (((p - 1).choose 2 : ℕ) : ZMod p) = 1 := by
      have : (((p - 1).choose 2 : ℕ) : ZMod p) * 2 = 1 * 2 := by rw [h2]; ring
      exact mul_right_cancel₀ h20 this
    rw [hc1, hcast]; norm_num
  rw [mul_assoc, show ∀ a b c : ZMod p, a * (b * c) = a * b * c from fun a b c => by ring] at *
  linear_combination (-(bMod p (p - 3))) * hC

/-- Lemma 3.7, second part, with `B_{p-3}` reduced by `Rat.cast`. -/
theorem S_modEq_cast (hp5 : 5 ≤ p) : Ssum p = -2 * bMod p (p - 3) := by
  rw [← harmonic_sum_cast hp5]
  have hIcc : Icc 1 (p - 1) = Ico 1 p := by ext k; simp; omega
  rw [hIcc]
  -- `S = -∑_{k+l<p} (k l (k+l))⁻¹`
  have h1 : Ssum p = ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p,
      (if k + l < p then -(((k : ZMod p) * (l : ZMod p) * ((k + l : ℕ) : ZMod p))⁻¹) else 0) := by
    rw [Ssum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
        show (0 : ZMod p) - k - l = -((k + l : ℕ) : ZMod p) by push_cast; ring, mul_neg, inv_neg]
    · rfl
  rw [h1, Wolstenholme.sum_pairs_lt p (fun k l => -(((k : ZMod p) * (l : ZMod p) * ((k + l : ℕ) : ZMod p))⁻¹))]
  -- the inner sums
  have h2 : ∀ s ∈ Ico 1 p, ∑ k ∈ Ico 1 s, -(((k : ZMod p) * ((s - k : ℕ) : ZMod p) * ((k + (s - k) : ℕ) : ZMod p))⁻¹) =
      -2 * ((∑ i ∈ Ico 1 s, ((i : ZMod p))⁻¹) / (s : ZMod p) ^ 2) := by
    intro s hs
    rw [mem_Ico] at hs
    have hs0 := natCast_ne_zero_of_lt (p := p) (by omega) hs.2
    have hterm : ∀ k ∈ Ico 1 s, -(((k : ZMod p) * ((s - k : ℕ) : ZMod p) * ((k + (s - k) : ℕ) : ZMod p))⁻¹) =
        -((s : ZMod p)⁻¹ ^ 2 * ((k : ZMod p)⁻¹ + ((s - k : ℕ) : ZMod p)⁻¹)) := by
      intro k hk
      rw [mem_Ico] at hk
      have hk0 := natCast_ne_zero_of_lt (p := p) (by omega) (by omega : k < p)
      have hsk0 := natCast_ne_zero_of_lt (p := p) (by omega : 0 < s - k) (by omega : s - k < p)
      rw [Nat.add_sub_cancel' hk.2.le]
      have hsum : (s : ZMod p) = (k : ZMod p) + ((s - k : ℕ) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' hk.2.le]
      field_simp
      rw [hsum]; ring
    rw [sum_congr rfl hterm, sum_neg_distrib, ← mul_sum, sum_add_distrib]
    have hrefl : ∑ k ∈ Ico 1 s, (((s - k : ℕ) : ZMod p))⁻¹ = ∑ k ∈ Ico 1 s, ((k : ZMod p))⁻¹ := by
      have := sum_Ico_reflect (fun k => ((k : ZMod p))⁻¹) 1 (show s ≤ s + 1 by omega)
      rw [show s + 1 - s = 1 by omega, show s + 1 - 1 = s by omega] at this
      exact this
    rw [hrefl, div_eq_mul_inv, inv_pow]; ring
  rw [sum_congr rfl h2, ← mul_sum]
  congr 1
  have hsplit : ∀ k ∈ Ico 1 p, (∑ i ∈ Icc 1 k, ((i : ZMod p))⁻¹) / (k : ZMod p) ^ 2 =
      (∑ i ∈ Ico 1 k, ((i : ZMod p))⁻¹) / (k : ZMod p) ^ 2 + ((k : ZMod p))⁻¹ / (k : ZMod p) ^ 2 := by
    intro k hk
    rw [mem_Ico] at hk
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega), add_div]
  have hdiag : ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ / (k : ZMod p) ^ 2 = 0 := by
    have := Wolstenholme.sum_inv_pow_eq_zero (p := p) 3 (by norm_num) (by omega)
    rw [← this]
    refine sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, ← inv_pow]; ring
  rw [sum_congr rfl hsplit, sum_add_distrib, hdiag, add_zero]


/-! ## Lemma 3.7 and equation (1.1) -/

/-- **Lemma 3.7**, first part: `∑_{k=1}^{p-1} H_k / k^2 ≡ B_{p-3} (mod p)` for `p ≥ 5`. -/
theorem harmonic_sum (hp5 : 5 ≤ p) :
    ∑ k ∈ Icc 1 (p - 1), harmonicMod p k / (k : ZMod p) ^ 2 = ratMod p (bernoulli (p - 3)) := by
  rw [ratMod_eq_cast]; exact harmonic_sum_cast hp5

/-- **Lemma 3.7**, second part: `S ≡ -2 B_{p-3} (mod p)` for `p ≥ 5`. -/
theorem S_modEq (hp5 : 5 ≤ p) : Ssum p = -2 * ratMod p (bernoulli (p - 3)) := by
  rw [ratMod_eq_cast]; exact S_modEq_cast hp5

/-- **Equation (1.1)** (Glaisher's congruence): `W_p ≡ -(4/3) B_{p-3} (mod p)` for `p ≥ 5`. -/
theorem glaisher (hp5 : 5 ≤ p) : (W p : ZMod p) = -(4 / 3) * ratMod p (bernoulli (p - 3)) := by
  rw [W_modEq_S hp5, S_modEq hp5]; ring

end AlonTarsiTwoP
