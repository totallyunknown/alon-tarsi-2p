/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Defs

/-!
# Wolstenholme's theorem and the Wolstenholme quotient modulo `p`

For a prime `p ≥ 5` let `S = ∑_{k,l,h > 0, k+l+h = p} 1/(klh)` (`Ssum p`, an element of `ZMod p`).

* `wolstenholme`: `p^3 ∣ binom(2p, p) - 2`.
* `W_modEq_S`: `W_p ≡ (2/3) S (mod p)`.

Both follow from one computation in `ZMod (p^4)`, where `P = p` satisfies `P^4 = 0` and `u_k = k⁻¹` exists for
`0 < k < p` (`choose_sub_one_eq_Stilde`):
`binom(2p-1, p-1) - 1 = P^3 S̃ / 3`, with `S̃ = ∑_{k+l+h=p} u_k u_l u_h` reducing to `S` modulo `p`.

1. `binom(2p-1, p-1) = ∏_{0<k<p} (1 + P u_k)` (`choose_eq_prod`); pairing `k` with `p - k`,
   `(1 + P u_k)(1 + P u_{p-k}) = 1 + 2 P^2 u_k u_{p-k}`, so the square is `1 + 2 P^2 V`,
   `V = ∑ u_k u_{p-k}` (`choose_sq_eq`), and since the binomial coefficient is `≡ 1 (mod P)`,
   `binom(2p-1, p-1) - 1 = P^2 V` (`choose_sub_one_eq`).
2. `P^2 u_k u_{p-k} = P^2 (-u_k^2 - P u_k^3)`, and `∑ u_k^3 ≡ 0 (mod P)`, so
   `binom(2p-1, p-1) - 1 = -P^2 ∑ u_k^2` (`choose_sub_one_eq'`).
3. `P u_k u_l u_h = u_l u_h + u_k u_h + u_k u_l` for `k + l + h = p`, so `P S̃ = 3 X` with
   `X = ∑_{k+l<p} u_k u_l = H^2 - ∑ u_k^2`, `H = ∑ u_k ≡ 0 (mod P)` (`P_mul_Stilde`, `sum_pairs_uInv`).

This replaces Glaisher's congruence, which the paper cites, in the form needed here; together with Lemma 3.7
(`S ≡ -2 B_{p-3}`) it gives `W_p ≡ -(4/3) B_{p-3} (mod p)` (`AlonTarsiTwoP.glaisher`).
-/

namespace AlonTarsiTwoP

open Finset
open scoped Nat

/-- The sum `S = ∑_{k,l,h > 0, k+l+h = p} 1/(klh)` in `ZMod p`. -/
def Ssum (p : ℕ) : ZMod p :=
  ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p, if k + l < p then ((k : ZMod p) * l * ((p - k - l : ℕ) : ZMod p))⁻¹ else 0

namespace Wolstenholme

variable {p : ℕ} [hp : Fact p.Prime]

/-- `u_k = k⁻¹` in `ZMod (p^4)`. -/
def uInv (p k : ℕ) : ZMod (p ^ 4) := ((k : ZMod (p ^ 4)))⁻¹

lemma natCast_mul_uInv {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod (p ^ 4)) * uInv p k = 1 :=
  ZMod.coe_mul_inv_eq_one k ((Nat.coprime_of_lt_prime hk.ne' hkp hp.out).symm.pow_right 4)

omit hp in
lemma P_pow_four : ((p : ZMod (p ^ 4))) ^ 4 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- Reduction `ZMod (p^4) → ZMod p`. -/
def red (p : ℕ) : ZMod (p ^ 4) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)

lemma red_natCast (k : ℕ) : red p (k : ZMod (p ^ 4)) = (k : ZMod p) := map_natCast _ k

lemma red_uInv {k : ℕ} (hk : 0 < k) (hkp : k < p) : red p (uInv p k) = (k : ZMod p)⁻¹ := by
  have h := congrArg (red p) (natCast_mul_uInv (p := p) hk hkp)
  rw [map_mul, map_one, red_natCast] at h
  exact (eq_inv_of_mul_eq_one_right h)

lemma red_P : red p (p : ZMod (p ^ 4)) = 0 := by rw [red_natCast, ZMod.natCast_self]

lemma exists_P_mul_of_red_eq_zero (a : ZMod (p ^ 4)) (h : red p a = 0) :
    ∃ b, a = (p : ZMod (p ^ 4)) * b := by
  have hne : NeZero (p ^ 4) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, red_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [← ZMod.natCast_zmod_val a, hm, Nat.cast_mul]

lemma red_eq_zero_of_P_cube_mul (x : ZMod (p ^ 4)) (h : (p : ZMod (p ^ 4)) ^ 3 * x = 0) : red p x = 0 := by
  have hne : NeZero (p ^ 4) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val x, red_natCast, ZMod.natCast_eq_zero_iff]
  have hp3 : 0 < p ^ 3 := pow_pos hp.out.pos 3
  have h' : p ^ 3 * p ∣ p ^ 3 * x.val := by rwa [← pow_succ]
  exact Nat.dvd_of_mul_dvd_mul_left hp3 h'

/-- Power sums of inverses: `∑_{0<k<p} (k⁻¹)^j = 0` in `ZMod p` for `0 < j < p - 1`. -/
lemma sum_inv_pow_eq_zero (j : ℕ) (hj : 0 < j) (hjp : j < p - 1) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ j = 0 := by
  have h1 : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ j = ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ j := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.out.pos]
    simp [zero_pow hj.ne']
  have h2 : ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ j = ∑ x : ZMod p, (x⁻¹) ^ j := by
    refine Finset.sum_nbij' (fun k => (k : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro k _; exact mem_univ _
    · intro x _; exact mem_range.2 (ZMod.val_lt x)
    · intro k hk; exact ZMod.val_cast_of_lt (mem_range.1 hk)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro k _; rfl
  have h3 : ∑ x : ZMod p, (x⁻¹) ^ j = ∑ x : ZMod p, x ^ j :=
    Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun x => rfl)
  rw [h1, h2, h3]
  exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) j (by rw [ZMod.card]; exact hjp)


local notation "P" => ((p : ℕ) : ZMod (p ^ 4))

omit hp in
/-- `∏ (1 + P^2 a_k) = 1 + P^2 ∑ a_k` since `P^4 = 0`. -/
lemma prod_one_add_P_sq {ι : Type*} (s : Finset ι) (a : ι → ZMod (p ^ 4)) :
    ∏ i ∈ s, (1 + P ^ 2 * a i) = 1 + P ^ 2 * ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, ih]
    have h4 : P ^ 4 = 0 := P_pow_four
    linear_combination (a j * ∑ i ∈ s, a i) * h4

/-- `(p - 1)! binom(2p-1, p-1) = ∏_{0<k<p} (p + k)`. -/
lemma factorial_mul_choose_eq : (p - 1)! * (2 * p - 1).choose (p - 1) = ∏ k ∈ Ico 1 p, (p + k) := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have h1 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ 2 * p - 1 by omega)
  rw [show 2 * p - 1 - (p - 1) = p by omega] at h1
  have h2 : (2 * p - 1)! = p ! * ∏ k ∈ Ico 1 p, (p + k) := by
    rw [← prod_Ico_id_eq_factorial, ← prod_Ico_id_eq_factorial, show 2 * p - 1 + 1 = 2 * p by omega,
      ← prod_Ico_consecutive _ (show 1 ≤ p + 1 by omega) (show p + 1 ≤ 2 * p by omega)]
    congr 1
    rw [show p + 1 = 1 + p by ring, show 2 * p = p + p by ring, ← prod_Ico_add' (fun x => x) 1 p p]
    exact prod_congr rfl fun k _ => by ring
  rw [h2] at h1
  have hpf : 0 < p ! := Nat.factorial_pos p
  have : (2 * p - 1).choose (p - 1) * (p - 1)! * p ! = (∏ k ∈ Ico 1 p, (p + k)) * p ! := by
    rw [h1]; ring
  have := Nat.eq_of_mul_eq_mul_right hpf this
  rw [← this]; ring

/-- `binom(2p-1, p-1) = ∏_{0<k<p} (1 + P u_k)` in `ZMod (p^4)`. -/
lemma choose_eq_prod : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 4)) = ∏ k ∈ Ico 1 p, (1 + P * uInv p k) := by
  have h := congrArg (fun n : ℕ => (n : ZMod (p ^ 4))) (factorial_mul_choose_eq (p := p))
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] at h
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hfact : (((p - 1)! : ℕ) : ZMod (p ^ 4)) = ∏ k ∈ Ico 1 p, (k : ZMod (p ^ 4)) := by
    rw [← prod_Ico_id_eq_factorial, show p - 1 + 1 = p by omega, Nat.cast_prod]
  rw [hfact] at h
  have hu : (∏ k ∈ Ico 1 p, (k : ZMod (p ^ 4))) * ∏ k ∈ Ico 1 p, uInv p k = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun k hk => ?_
    rw [mem_Ico] at hk
    exact natCast_mul_uInv (by omega) hk.2
  calc (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 4))
      = (∏ k ∈ Ico 1 p, (k : ZMod (p ^ 4))) * (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 4)) *
          ∏ k ∈ Ico 1 p, uInv p k := by
        rw [mul_comm (∏ k ∈ Ico 1 p, (k : ZMod (p ^ 4))), mul_assoc, hu, mul_one]
    _ = (∏ k ∈ Ico 1 p, (P + k)) * ∏ k ∈ Ico 1 p, uInv p k := by rw [h]
    _ = ∏ k ∈ Ico 1 p, (1 + P * uInv p k) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        have := natCast_mul_uInv (p := p) (by omega) hk.2
        linear_combination this


/-- `u_k + u_{p-k} = P u_k u_{p-k}`. -/
lemma uInv_add_uInv_sub {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    uInv p k + uInv p (p - k) = P * (uInv p k * uInv p (p - k)) := by
  have h1 := natCast_mul_uInv (p := p) hk hkp
  have h2 := natCast_mul_uInv (p := p) (k := p - k) (by omega) (by omega)
  rw [Nat.cast_sub hkp.le] at h2
  linear_combination (-(uInv p k)) * h2 - uInv p (p - k) * h1

/-- `binom(2p-1, p-1)^2 = 1 + 2 P^2 ∑_{0<k<p} u_k u_{p-k}`. -/
lemma choose_sq_eq : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 4)) ^ 2 =
    1 + P ^ 2 * ∑ k ∈ Ico 1 p, 2 * (uInv p k * uInv p (p - k)) := by
  rw [← prod_one_add_P_sq, sq, choose_eq_prod]
  have hrefl : ∏ k ∈ Ico 1 p, (1 + P * uInv p k) = ∏ k ∈ Ico 1 p, (1 + P * uInv p (p - k)) := by
    have := prod_Ico_reflect (fun k => 1 + P * uInv p k) 1 (show p ≤ p + 1 by omega)
    rw [show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega] at this
    exact this.symm
  conv_lhs => arg 2; rw [hrefl]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  rw [mem_Ico] at hk
  have := uInv_add_uInv_sub (p := p) (by omega) hk.2
  linear_combination P * this

/-- `binom(2p-1, p-1) - 1 = P^2 ∑_{0<k<p} u_k u_{p-k}` (for odd `p`). -/
lemma choose_sub_one_eq (hp2 : p ≠ 2) : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 4)) - 1 =
    P ^ 2 * ∑ k ∈ Ico 1 p, uInv p k * uInv p (p - k) := by
  have hprod := choose_eq_prod (p := p)
  have hsq := choose_sq_eq (p := p)
  rw [← mul_sum] at hsq
  set C := (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 4))
  set V := ∑ k ∈ Ico 1 p, uInv p k * uInv p (p - k)
  -- `C ≡ 1 (mod P)`
  have hred : red p (C - 1) = 0 := by
    rw [map_sub, map_one, hprod, map_prod]
    simp
  obtain ⟨c, hc⟩ := exists_P_mul_of_red_eq_zero _ hred
  have h4 : P ^ 4 = 0 := P_pow_four
  -- `2` is a unit
  have h2 : (2 : ZMod (p ^ 4)) * uInv p 2 = 1 := by
    have := natCast_mul_uInv (p := p) (k := 2) (by norm_num)
      (lt_of_le_of_ne hp.out.two_le (Ne.symm hp2))
    simpa using this
  -- `x = C - 1` satisfies `2x + x^2 = 2 P^2 V`
  have hx : 2 * (C - 1) + (C - 1) ^ 2 = 2 * P ^ 2 * V := by linear_combination hsq
  -- first `x ∈ P^2 R`
  set u2 := uInv p 2
  have hx2 : C - 1 = P ^ 2 * (u2 * (2 * V - c ^ 2)) := by
    linear_combination (-(C - 1)) * h2 + u2 * hx - u2 * (C - 1 + P * c) * hc
  set d := u2 * (2 * V - c ^ 2)
  linear_combination (-(C - 1)) * h2 + u2 * hx + P ^ 2 * V * h2 - u2 * d ^ 2 * h4 - u2 * (C - 1 + P ^ 2 * d) * hx2


/-- `P^2 u_k u_{p-k} = P^2 (-u_k^2 - P u_k^3)`. -/
lemma P_sq_mul_uInv_mul {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    P ^ 2 * (uInv p k * uInv p (p - k)) = P ^ 2 * (-(uInv p k) ^ 2 - P * uInv p k ^ 3) := by
  have h1 := natCast_mul_uInv (p := p) hk hkp
  have h2 := natCast_mul_uInv (p := p) (k := p - k) (by omega) (by omega)
  rw [Nat.cast_sub hkp.le] at h2
  have h4 : P ^ 4 = 0 := P_pow_four
  set A := uInv p k
  set B := uInv p (p - k)
  linear_combination (-P ^ 2 * A * B - P ^ 3 * A ^ 2 * B) * h1 + (-P ^ 2 * A ^ 2 - P ^ 3 * A ^ 3) * h2 +
    A ^ 3 * B * h4

/-- Reduction of power sums of the `u_k`. -/
lemma red_sum_uInv_pow (j : ℕ) : red p (∑ k ∈ Ico 1 p, uInv p k ^ j) = ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ j := by
  rw [map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Ico] at hk
  rw [map_pow, red_uInv (by omega) hk.2]

/-- `P^3 ∑ u_k^3 = 0` for `p ≥ 5`. -/
lemma P_cube_mul_sum_cube (hp5 : 5 ≤ p) : P ^ 3 * ∑ k ∈ Ico 1 p, uInv p k ^ 3 = 0 := by
  have hred : red p (∑ k ∈ Ico 1 p, uInv p k ^ 3) = 0 := by
    rw [red_sum_uInv_pow]; exact sum_inv_pow_eq_zero 3 (by norm_num) (by omega)
  obtain ⟨e, he⟩ := exists_P_mul_of_red_eq_zero _ hred
  rw [he, ← mul_assoc, ← pow_succ, P_pow_four, zero_mul]

/-- `binom(2p-1, p-1) - 1 = -P^2 ∑ u_k^2` for `p ≥ 5`. -/
lemma choose_sub_one_eq' (hp5 : 5 ≤ p) : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 4)) - 1 =
    -(P ^ 2 * ∑ k ∈ Ico 1 p, uInv p k ^ 2) := by
  rw [choose_sub_one_eq (by omega), mul_sum]
  have : ∀ k ∈ Ico 1 p, P ^ 2 * (uInv p k * uInv p (p - k)) =
      -(P ^ 2 * uInv p k ^ 2) - P ^ 3 * uInv p k ^ 3 := by
    intro k hk
    rw [mem_Ico] at hk
    rw [P_sq_mul_uInv_mul (by omega) hk.2]; ring
  rw [sum_congr rfl this, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, P_cube_mul_sum_cube hp5, sub_zero]


omit hp in
/-- Summing over pairs `k, l ≥ 1` with `k + l < n` by `s = k + l`. -/
lemma sum_pairs_lt {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Ico 1 n, ∑ l ∈ Ico 1 n, (if k + l < n then f k l else 0) =
      ∑ s ∈ Ico 1 n, ∑ k ∈ Ico 1 s, f k (s - k) := by
  rw [← sum_product', ← sum_filter, sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.1 + x.2, x.1⟩) (fun y => (y.2, y.1 - y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product, mem_Ico] at hx
    simp only [mem_sigma, mem_Ico]
    omega
  · intro y hy
    simp only [mem_sigma, mem_Ico] at hy
    simp only [mem_filter, mem_product, mem_Ico]
    omega
  · intro x hx
    simp only [mem_filter, mem_product, mem_Ico] at hx
    simp
  · intro y hy
    simp only [mem_sigma, mem_Ico] at hy
    ext
    · simp; omega
    · simp
  · intro x hx
    simp

omit hp in
/-- `2 ∑_{s<n} u_s H_s = H^2 - ∑ u^2` with `H_s = ∑_{0<j<s} u_j`. -/
lemma two_sum_mul_partial {R : Type*} [CommRing R] (u : ℕ → R) (n : ℕ) :
    ∑ s ∈ Ico 1 n, 2 * (u s * ∑ j ∈ Ico 1 s, u j) =
      (∑ j ∈ Ico 1 n, u j) ^ 2 - ∑ j ∈ Ico 1 n, u j ^ 2 := by
  rcases Nat.lt_or_ge n 1 with hn | hn
  · have : n = 0 := by omega
    subst this; simp
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn, sum_Ico_succ_top hn, ih]
    ring

/-- `∑_{0<k<s} u_k u_{s-k} = 2 u_s H_s` for `s < p`. -/
lemma sum_uInv_mul_sub {s : ℕ} (hsp : s < p) :
    ∑ k ∈ Ico 1 s, uInv p k * uInv p (s - k) = 2 * (uInv p s * ∑ j ∈ Ico 1 s, uInv p j) := by
  have hterm : ∀ k ∈ Ico 1 s, uInv p k * uInv p (s - k) = uInv p s * (uInv p k + uInv p (s - k)) := by
    intro k hk
    rw [mem_Ico] at hk
    have h1 := natCast_mul_uInv (p := p) (k := k) (by omega) (by omega)
    have h2 := natCast_mul_uInv (p := p) (k := s - k) (by omega) (by omega)
    have h3 := natCast_mul_uInv (p := p) (k := s) (by omega) hsp
    rw [show (s : ZMod (p ^ 4)) = (k : ZMod (p ^ 4)) + ((s - k : ℕ) : ZMod (p ^ 4)) by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hk.2.le]] at h3
    linear_combination uInv p s * uInv p (s - k) * h1 + uInv p s * uInv p k * h2 -
      uInv p k * uInv p (s - k) * h3
  rw [sum_congr rfl hterm, ← mul_sum, sum_add_distrib]
  have hrefl : ∑ k ∈ Ico 1 s, uInv p (s - k) = ∑ k ∈ Ico 1 s, uInv p k := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0; simp
    have := sum_Ico_reflect (fun k => uInv p k) 1 (show s ≤ s + 1 by omega)
    rw [show s + 1 - s = 1 by omega, show s + 1 - 1 = s by omega] at this
    exact this
  rw [hrefl]; ring

/-- `X = ∑_{k + l < p} u_k u_l = H^2 - ∑ u_k^2`. -/
lemma sum_pairs_uInv : ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p, (if k + l < p then uInv p k * uInv p l else 0) =
    (∑ j ∈ Ico 1 p, uInv p j) ^ 2 - ∑ j ∈ Ico 1 p, uInv p j ^ 2 := by
  rw [sum_pairs_lt p (fun k l => uInv p k * uInv p l), ← two_sum_mul_partial]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_Ico] at hs
  exact sum_uInv_mul_sub hs.2

/-- `S̃ = ∑_{k + l + h = p} u_k u_l u_h`. -/
def Stilde (p : ℕ) : ZMod (p ^ 4) :=
  ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p, if k + l < p then uInv p k * uInv p l * uInv p (p - k - l) else 0


/-- `P S̃ = 3 X`. -/
lemma P_mul_Stilde : P * Stilde p =
    3 * ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p, (if k + l < p then uInv p k * uInv p l else 0) := by
  set T := (Ico 1 p ×ˢ Ico 1 p).filter (fun x : ℕ × ℕ => x.1 + x.2 < p) with hT
  have hX : ∀ g : ℕ → ℕ → ZMod (p ^ 4),
      ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p, (if k + l < p then g k l else 0) = ∑ x ∈ T, g x.1 x.2 := by
    intro g; rw [← sum_product', ← sum_filter]
  rw [Stilde, mul_sum]
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [hX (fun k l => P * (uInv p k * uInv p l * uInv p (p - k - l))), hX]
  -- termwise identity
  have hterm : ∀ x ∈ T, P * (uInv p x.1 * uInv p x.2 * uInv p (p - x.1 - x.2)) =
      uInv p x.2 * uInv p (p - x.1 - x.2) + uInv p x.1 * uInv p (p - x.1 - x.2) + uInv p x.1 * uInv p x.2 := by
    intro x hx
    simp only [hT, mem_filter, mem_product, mem_Ico] at hx
    have h1 := natCast_mul_uInv (p := p) (k := x.1) (by omega) (by omega)
    have h2 := natCast_mul_uInv (p := p) (k := x.2) (by omega) (by omega)
    have h3 := natCast_mul_uInv (p := p) (k := p - x.1 - x.2) (by omega) (by omega)
    have hPsum : P = (x.1 : ZMod (p ^ 4)) + x.2 + ((p - x.1 - x.2 : ℕ) : ZMod (p ^ 4)) := by
      rw [← Nat.cast_add, ← Nat.cast_add]; congr 1; omega
    rw [hPsum]
    linear_combination uInv p x.2 * uInv p (p - x.1 - x.2) * h1 + uInv p x.1 * uInv p (p - x.1 - x.2) * h2 +
      uInv p x.1 * uInv p x.2 * h3
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib]
  -- the two relabellings
  have hA : ∑ x ∈ T, uInv p x.2 * uInv p (p - x.1 - x.2) = ∑ x ∈ T, uInv p x.1 * uInv p x.2 := by
    refine Finset.sum_nbij' (fun x => (x.2, p - x.1 - x.2)) (fun y => (p - y.1 - y.2, y.1)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hT, mem_filter, mem_product, mem_Ico] at hx ⊢
      omega
    · intro y hy
      simp only [hT, mem_filter, mem_product, mem_Ico] at hy ⊢
      omega
    · intro x hx
      simp only [hT, mem_filter, mem_product, mem_Ico] at hx
      (ext <;> simp); omega
    · intro y hy
      simp only [hT, mem_filter, mem_product, mem_Ico] at hy
      (ext <;> simp); omega
    · intro x hx; rfl
  have hB : ∑ x ∈ T, uInv p x.1 * uInv p (p - x.1 - x.2) = ∑ x ∈ T, uInv p x.1 * uInv p x.2 := by
    refine Finset.sum_nbij' (fun x => (x.1, p - x.1 - x.2)) (fun y => (y.1, p - y.1 - y.2)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hT, mem_filter, mem_product, mem_Ico] at hx ⊢
      omega
    · intro y hy
      simp only [hT, mem_filter, mem_product, mem_Ico] at hy ⊢
      omega
    · intro x hx
      simp only [hT, mem_filter, mem_product, mem_Ico] at hx
      (ext <;> simp); omega
    · intro y hy
      simp only [hT, mem_filter, mem_product, mem_Ico] at hy
      (ext <;> simp); omega
    · intro x hx; rfl
  rw [hA, hB, ← mul_sum]; ring

/-- **Main computation.** `binom(2p-1, p-1) - 1 = P^3 S̃ / 3` in `ZMod (p^4)` for `p ≥ 5`. -/
lemma choose_sub_one_eq_Stilde (hp5 : 5 ≤ p) :
    (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 4)) - 1 = P ^ 3 * (Stilde p * uInv p 3) := by
  rw [choose_sub_one_eq' hp5]
  have hX := sum_pairs_uInv (p := p)
  have hS := P_mul_Stilde (p := p)
  rw [hX] at hS
  have hredH : red p (∑ j ∈ Ico 1 p, uInv p j) = 0 := by
    have := red_sum_uInv_pow (p := p) 1
    simp only [pow_one] at this
    rw [this]
    have h0 := sum_inv_pow_eq_zero (p := p) 1 (by norm_num) (by omega)
    simpa using h0
  obtain ⟨h, hh⟩ := exists_P_mul_of_red_eq_zero _ hredH
  have h4 : P ^ 4 = 0 := P_pow_four
  have h3 : (3 : ZMod (p ^ 4)) * uInv p 3 = 1 := by
    have := natCast_mul_uInv (p := p) (k := 3) (by norm_num) (by omega)
    simpa using this
  rw [hh] at hS
  linear_combination (-(P ^ 2) * uInv p 3) * hS + (-h ^ 2) * h4 -
    (P ^ 2 * ((P * h) ^ 2 - ∑ j ∈ Ico 1 p, uInv p j ^ 2)) * h3


/-- `S̃` reduces to `S` modulo `p`. -/
lemma red_Stilde : red p (Stilde p) = Ssum p := by
  rw [Stilde, Ssum, map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [map_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_Ico] at hk hl
  split_ifs with h
  · rw [map_mul, map_mul, red_uInv (by omega) (by omega), red_uInv (by omega) (by omega),
      red_uInv (by omega) (by omega), mul_inv, mul_inv]
  · exact map_zero _

/-- `binom(2p-1, p-1) = 1 + p^3 w` with `w ≡ S/3 (mod p)`. -/
lemma choose_pred_eq (hp5 : 5 ≤ p) : ∃ w : ℤ, (((2 * p - 1).choose (p - 1) : ℕ) : ℤ) = 1 + (p : ℤ) ^ 3 * w ∧
    (w : ZMod p) = Ssum p * (3 : ZMod p)⁻¹ := by
  have hne : NeZero (p ^ 4) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hc := choose_sub_one_eq_Stilde (p := p) hp5
  set z := Stilde p * uInv p 3
  have hcast : (((((2 * p - 1).choose (p - 1) : ℕ) : ℤ) - 1 - (p : ℤ) ^ 3 * (z.val : ℤ) : ℤ) : ZMod (p ^ 4)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, hc]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
  obtain ⟨t, ht⟩ := hcast
  refine ⟨z.val + p * t, by push_cast at ht ⊢; linear_combination ht, ?_⟩
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero]
  have : ((z.val : ℕ) : ZMod p) = red p z := by
    rw [← red_natCast, ZMod.natCast_zmod_val]
  rw [this, map_mul, red_Stilde, red_uInv (by norm_num) (by omega)]
  norm_num

end Wolstenholme

open Wolstenholme

variable {p : ℕ}

/-- `binom(2p, p) = 2 binom(2p-1, p-1)` for `p ≥ 1`. -/
lemma choose_two_mul_eq (hp : 1 ≤ p) : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
  have h := Nat.add_one_mul_choose_eq (2 * p - 1) (p - 1)
  rw [show 2 * p - 1 + 1 = 2 * p by omega, show p - 1 + 1 = p by omega] at h
  have hp0 : 0 < p := hp
  apply Nat.eq_of_mul_eq_mul_right hp0
  rw [← h]; ring

/-- **Wolstenholme's theorem**: for a prime `p ≥ 5`, `p^3 ∣ binom(2p, p) - 2`. -/
theorem wolstenholme (hp : p.Prime) (hp5 : 5 ≤ p) : (p : ℤ) ^ 3 ∣ (Nat.choose (2 * p) p : ℤ) - 2 := by
  have := Fact.mk hp
  obtain ⟨w, hw, -⟩ := choose_pred_eq (p := p) hp5
  rw [choose_two_mul_eq (by omega)]
  push_cast
  rw [hw]
  exact ⟨2 * w, by ring⟩

/-- `W_p ≡ (2/3) S (mod p)` for primes `p ≥ 5`. -/
theorem W_modEq_S [hp : Fact p.Prime] (hp5 : 5 ≤ p) : (W p : ZMod p) = 2 / 3 * Ssum p := by
  obtain ⟨w, hw, hwS⟩ := choose_pred_eq (p := p) hp5
  have hW : W p = 2 * w := by
    rw [W, choose_two_mul_eq (by omega)]
    push_cast
    rw [hw, show (2 : ℤ) * (1 + (p : ℤ) ^ 3 * w) - 2 = (p : ℤ) ^ 3 * (2 * w) by ring]
    exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  rw [hW]
  push_cast
  rw [hwS, div_eq_mul_inv]; ring

end AlonTarsiTwoP
