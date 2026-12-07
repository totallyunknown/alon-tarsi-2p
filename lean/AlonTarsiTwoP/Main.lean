/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.WordEquality

/-!
# Proof of Theorem 1.1 (Section 5)

* `main_congruence` (**Theorem 1.1**, first statement): for every prime `p ≥ 5`, `W_p` is an integer
  (`p^3 ∣ binom(2p, p) - 2`) and `D_{2p} ≡ 5 p^6 W_p (mod p^7)`.
* `pow_six_dvd_D` (**Theorem 1.1**, second statement): `p^6 ∣ D_{2p}`.
* `alonTarsi_two_p` (**Theorem 1.1**, third statement): if `p ≥ 7` and `p ∤ W_p`, then `v_p(D_{2p}) = 6`, so
  `D_{2p} ≠ 0`, and the Alon-Tarsi conjecture holds at order `2p`: `L_{2p}^e - L_{2p}^o ≠ 0`.
* `alonTarsi_122_302_326` (**Corollary 1.2**, the orders `122`, `302`, `326`): the conjecture holds at these orders,
  since `5 W_p ≡ 11, 109, 136 (mod p)` for `p = 61, 151, 163` (`five_W_residues`, kernel computation with
  `decide +kernel` after writing the binomial coefficient with factorials, `W_eq_factorial`). The range
  `7 ≤ p < 10^{11}` of Corollary 1.2 rests on the published search for Wolstenholme primes and is not formalised.

The proof combines equation (2.1) `D_{2p} = -(p!)^4 Tr_E(M^2)`, Theorem 4.1 `Tr_E(M^2) ≡ Tr_E(N^4)`, Theorem 3.1
with `m = 4` (`Tr_E(N^4) ≡ -5 dim E`), Lemma 2.3 (`dim E ≡ p^2 W_p`) and Wilson's theorem
(`(p!)^4 = p^4 ((p-1)!)^4 ≡ p^4 (mod p^5)`).
-/

namespace AlonTarsiTwoP

open Finset Matrix AlonTarsiOrders
open scoped Nat

variable {p : ℕ}

/-- `Tr_E(M^2) ≡ -5 p^2 W_p (mod p^3)`. -/
theorem trace_M_sq_modEq (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ t : ℤ, trace (M p * M p) = -5 * (p : ℤ) ^ 2 * W p + (p : ℤ) ^ 3 * t := by
  have hW := (word_equality hp hp5).2.2
  have hP := (pure_traces hp hp5 4).1
  have hd := dimE_modEq hp hp5
  -- `2 (Tr M^2 + 5 p^2 W) ≡ 0 (mod p^3)`
  have h2 : (p : ℤ) ^ 3 ∣ 2 * (trace (M p * M p) + 5 * (p : ℤ) ^ 2 * W p) := by
    have e1 : 2 * trace (M p * M p) ≡ 2 * trace (N p ^ 4) [ZMOD (p : ℤ) ^ 3] := Int.ModEq.mul_left 2 hW
    have e2 : (-1 : ℤ) ^ 4 * (2 - 3 * ((4 : ℕ) : ℤ)) * (dimE p : ℤ) ≡
        (-1 : ℤ) ^ 4 * (2 - 3 * ((4 : ℕ) : ℤ)) * ((p : ℤ) ^ 2 * W p) [ZMOD (p : ℤ) ^ 3] :=
      Int.ModEq.mul_left _ hd
    have e3 := (e1.trans hP).trans e2
    have : 2 * (trace (M p * M p) + 5 * (p : ℤ) ^ 2 * W p) =
        2 * trace (M p * M p) - (-1 : ℤ) ^ 4 * (2 - 3 * ((4 : ℕ) : ℤ)) * ((p : ℤ) ^ 2 * W p) := by
      push_cast; ring
    rw [this]
    exact (Int.ModEq.dvd e3.symm)
  have hcop : IsCoprime ((p : ℤ) ^ 3) 2 := by
    have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
    exact IsCoprime.pow_left (Nat.isCoprime_iff_coprime.mpr hc)
  obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left h2
  exact ⟨t, by linear_combination ht⟩

/-- `((p-1)!)^4 ≡ 1 (mod p)` (Wilson's theorem). -/
theorem factorial_pred_pow_four (hp : p.Prime) : ∃ v : ℤ, ((p - 1)! : ℤ) ^ 4 = 1 + p * v := by
  have := Fact.mk hp
  have hw : (((p - 1)! : ℤ) : ZMod p) ^ 4 = 1 := by
    push_cast; rw [ZMod.wilsons_lemma]; norm_num
  have : ((((p - 1)! : ℤ) ^ 4 - 1 : ℤ) : ZMod p) = 0 := by push_cast at hw ⊢; rw [hw]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  obtain ⟨v, hv⟩ := this
  exact ⟨v, by linear_combination hv⟩

/-- **Theorem 1.1**, first statement. For every prime `p ≥ 5`, `p^3 ∣ binom(2p, p) - 2` (so that `W_p` is an
integer) and `D_{2p} ≡ 5 p^6 W_p (mod p^7)`. -/
theorem main_congruence (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ^ 3 ∣ (Nat.choose (2 * p) p : ℤ) - 2 ∧ D (2 * p) ≡ 5 * (p : ℤ) ^ 6 * W p [ZMOD (p : ℤ) ^ 7] := by
  refine ⟨wolstenholme hp hp5, ?_⟩
  have hD := digit_trace hp (by omega)
  obtain ⟨t, ht⟩ := trace_M_sq_modEq hp hp5
  obtain ⟨v, hv⟩ := factorial_pred_pow_four hp
  have hfact : ((p ! : ℕ) : ℤ) = p * ((p - 1)! : ℕ) := by
    rw [← Nat.mul_factorial_pred hp.ne_zero]; push_cast; ring
  rw [hD, ht, hfact]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  refine ⟨5 * v * W p - t * (1 + p * v), ?_⟩
  have : ((p : ℤ) * ((p - 1)! : ℕ)) ^ 4 = (p : ℤ) ^ 4 * (1 + p * v) := by
    rw [mul_pow, hv]
  rw [this]
  ring

/-- **Theorem 1.1**, second statement: `p^6 ∣ D_{2p}` for every prime `p ≥ 5`. -/
theorem pow_six_dvd_D (hp : p.Prime) (hp5 : 5 ≤ p) : (p : ℤ) ^ 6 ∣ D (2 * p) := by
  have h := (main_congruence hp hp5).2
  have h7 : (p : ℤ) ^ 6 ∣ (p : ℤ) ^ 7 := pow_dvd_pow _ (by norm_num)
  have := (Int.ModEq.dvd h.symm)
  have h' : (p : ℤ) ^ 6 ∣ D (2 * p) - 5 * (p : ℤ) ^ 6 * W p := dvd_trans h7 this
  have h6 : (p : ℤ) ^ 6 ∣ 5 * (p : ℤ) ^ 6 * W p := ⟨5 * W p, by ring⟩
  have := dvd_add h' h6
  simpa using this

/-- **Theorem 1.1**, third statement. If `p ≥ 7` is a prime with `p ∤ W_p` (not a Wolstenholme prime), then
`v_p(D_{2p}) = 6`, `D_{2p} ≠ 0`, and the Alon-Tarsi conjecture holds at order `2p`: the numbers of even and odd Latin
squares of order `2p` differ. -/
theorem alonTarsi_two_p (hp : p.Prime) (hp7 : 7 ≤ p) (hW : ¬ (p : ℤ) ∣ W p) :
    padicValInt p (D (2 * p)) = 6 ∧ D (2 * p) ≠ 0 ∧ alonTarsiEvenOdd (2 * p) ≠ 0 := by
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := Int.ModEq.dvd (main_congruence hp (by omega)).2.symm
  have hDk : D (2 * p) = (p : ℤ) ^ 6 * (5 * W p + p * k) := by linear_combination hk
  have hndvd : ¬ (p : ℤ) ∣ 5 * W p + p * k := by
    intro h
    have h5 : (p : ℤ) ∣ 5 * W p := by
      have := dvd_sub h (dvd_mul_right (p : ℤ) k)
      simpa using this
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    rcases hpZ.dvd_or_dvd h5 with h5' | h5'
    · have := Int.le_of_dvd (by norm_num) h5'
      omega
    · exact hW h5'
  have hne : 5 * W p + p * k ≠ 0 := by
    intro h; exact hndvd (h ▸ dvd_zero _)
  have hpow : ((p : ℤ) ^ 6) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hD0 : D (2 * p) ≠ 0 := by rw [hDk]; exact mul_ne_zero hpow hne
  refine ⟨?_, hD0, (alonTarsiEvenOdd_ne_zero_iff_D _).2 hD0⟩
  rw [hDk, padicValInt.mul hpow hne, padicValInt.eq_zero_of_not_dvd hndvd]
  have : ((p : ℤ) ^ 6) = ((p ^ 6 : ℕ) : ℤ) := by push_cast; ring
  rw [this, padicValInt.of_nat, padicValNat.prime_pow]

/-! ## Corollary 1.2 -/

/-- `W_p` with the binomial coefficient written with factorials (suitable for kernel computation). -/
lemma W_eq_factorial (p : ℕ) : W p = (((2 * p)! / (p ! * p !) : ℕ) - 2 : ℤ) / (p : ℤ) ^ 3 := by
  rw [W, Nat.choose_eq_factorial_div_factorial (by omega), show 2 * p - p = p by omega]

/-- `5 W_p mod p` is `11`, `109`, `136` for `p = 61`, `151`, `163`. -/
theorem five_W_residues :
    5 * W 61 % 61 = 11 ∧ 5 * W 151 % 151 = 109 ∧ 5 * W 163 % 163 = 136 := by
  simp only [W_eq_factorial]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **Corollary 1.2** (the orders `122 = 2·61`, `302 = 2·151` and `326 = 2·163`): `L_n^e ≠ L_n^o` for these `n`. -/
theorem alonTarsi_122_302_326 :
    alonTarsiEvenOdd 122 ≠ 0 ∧ alonTarsiEvenOdd 302 ≠ 0 ∧ alonTarsiEvenOdd 326 ≠ 0 := by
  obtain ⟨h61, h151, h163⟩ := five_W_residues
  have key : ∀ q : ℕ, q.Prime → 7 ≤ q → 5 * W q % q ≠ 0 → alonTarsiEvenOdd (2 * q) ≠ 0 := by
    intro q hq hq7 h5
    refine (alonTarsi_two_p hq hq7 fun hdvd => h5 ?_).2.2
    exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd 5)
  refine ⟨key 61 (by norm_num) (by norm_num) (by push_cast; rw [h61]; norm_num),
    key 151 (by norm_num) (by norm_num) (by push_cast; rw [h151]; norm_num),
    key 163 (by norm_num) (by norm_num) (by push_cast; rw [h163]; norm_num)⟩

end AlonTarsiTwoP
