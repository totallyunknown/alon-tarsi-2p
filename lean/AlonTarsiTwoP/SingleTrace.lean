/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.TrinomialNorm
import AlonTarsiOrders.Lucas

/-!
# The single trace and the pure power traces (Section 3.4 and Theorem 3.1)

* `single_trace` (**Proposition 3.8**): `R_1 = Tr_E N ≡ (1/2) dim E (mod p^3)` for primes `p ≥ 5`, stated after
  multiplication by the unit `2`.
* `pure_traces` (**Theorem 3.1**): `Tr_E(N^m) ≡ Tr_E(T^m) ≡ (-1)^m (1 - 3m/2) dim E (mod p^3)` for primes `p ≥ 5` and
  all `m ≥ 0`, stated after multiplication by `2`.

The proof of Proposition 3.8 combines `R_1 ≡ -4 p^2 F_3 (mod p^3)` (`Rtr_one_modEq_F3`), `6 F_3 ≡ 2 Y - B (mod p)`
with `Y = ∑_k w_k u_k` and `B = ∑_k w_k (v_k - u_k) ≡ -S` (`PureRec.six_F3`, `PureRec.Bz_eq`; `u_k`, `v_k` the two
values of the affine counts of Lemma 3.4), the group determinant step `2 Y ≡ V_p - U_p (mod p)`
(`two_Yz_eq`, from Lemma 3.6 modulo `p^3`, module `TrinomialNorm`), the table sum (Lemma 3.9, `table_sum_mod`),
Lemma 3.7 (`S_modEq`),
`d ≡ p^2 W_p` (`dimE_modEq`) and `W_p ≡ 2S/3` (`W_modEq_S`).
-/

namespace AlonTarsiTwoP

open Finset Matrix
open scoped Nat

variable {p : ℕ}

/-- **Proposition 3.8** (single trace). For every prime `p ≥ 5`, `2 Tr_E N ≡ dim E (mod p^3)`. -/
theorem single_trace (hp : p.Prime) (hp5 : 5 ≤ p) : 2 * Rtr p 1 ≡ (dimE p : ℤ) [ZMOD (p : ℤ) ^ 3] := by
  have := Fact.mk hp
  obtain ⟨t1, ht1⟩ := (Rtr_one_modEq_F3 (p := p) hp5).symm.dvd
  obtain ⟨t2, ht2⟩ := (dimE_modEq hp hp5).symm.dvd
  have hF := PureRec.six_F3 (p := p) hp5
  have hB := PureRec.Bz_eq (p := p)
  have hY := two_Yz_eq (p := p) hp5
  have hT := table_sum_mod (p := p) hp5
  have hS := S_modEq (p := p) hp5
  have hW := W_modEq_S (p := p) hp5
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := InvAux.natCast_ne_zero (by norm_num) (by omega)
  have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := InvAux.natCast_ne_zero (by norm_num) (by omega)
  push_cast at h2 h3
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p) = 2 * 2 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  -- `p ∣ W_p + 8 F_3`
  have hZ : (p : ℤ) ∣ W p + 8 * F3 p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : 12 * (((W p + 8 * F3 p : ℤ)) : ZMod p) = 0 := by
      push_cast
      have e : 12 * ((W p : ZMod p) + 8 * (F3 p : ZMod p)) = 4 * (3 * (W p : ZMod p)) + 16 * (6 * (F3 p : ZMod p)) := by
        ring
      have h3W : 3 * (W p : ZMod p) = 2 * Ssum p := by rw [hW]; field_simp
      have e2 : 2 * PureRec.Yz p = 3 * ratMod p (bernoulli (p - 3)) := hY.trans hT
      rw [e, h3W, hF, hB, hS]
      linear_combination 16 * e2
    exact (mul_eq_zero.1 this).resolve_left h12
  obtain ⟨z, hz⟩ := hZ
  rw [Int.modEq_iff_dvd]
  refine ⟨z + t2 - 2 * t1, ?_⟩
  have hd : (dimE p : ℤ) = p ^ 2 * W p + p ^ 3 * t2 := by linear_combination ht2
  have hR1 : Rtr p 1 = -4 * p ^ 2 * F3 p + p ^ 3 * t1 := by linear_combination ht1
  rw [hd, hR1]
  linear_combination (p : ℤ) ^ 2 * hz

/-- `Tr_E(T^m) = Tr_E(N^m)`, since `T` is conjugate to `N`. -/
theorem trace_T_pow (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) : trace (T p ^ m) = trace (N p ^ m) := by
  have hodd := hp.odd_of_ne_two hp2
  rw [T, conj_Hbar_pow hodd, trace_conj_Hbar hodd]

/-- **Theorem 3.1** (pure power traces). For every prime `p ≥ 5` and every `m ≥ 0`,
`2 Tr_E(N^m) ≡ 2 Tr_E(T^m) ≡ (-1)^m (2 - 3m) dim E (mod p^3)`. -/
theorem pure_traces (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    2 * trace (N p ^ m) ≡ (-1) ^ m * (2 - 3 * m) * (dimE p : ℤ) [ZMOD (p : ℤ) ^ 3] ∧
      2 * trace (T p ^ m) ≡ (-1) ^ m * (2 - 3 * m) * (dimE p : ℤ) [ZMOD (p : ℤ) ^ 3] := by
  have hrec := pure_recursion hp hp5 m
  have h1 := single_trace hp hp5
  have hN : 2 * trace (N p ^ m) ≡ (-1) ^ m * (2 - 3 * m) * (dimE p : ℤ) [ZMOD (p : ℤ) ^ 3] := by
    have e1 : 2 * trace (N p ^ m) ≡ 2 * ((-1) ^ m * ((1 - m) * (dimE p : ℤ) - m * Rtr p 1))
        [ZMOD (p : ℤ) ^ 3] := Int.ModEq.mul_left 2 hrec
    have e2 : (-1) ^ m * (m : ℤ) * (2 * Rtr p 1) ≡ (-1) ^ m * (m : ℤ) * (dimE p : ℤ) [ZMOD (p : ℤ) ^ 3] :=
      Int.ModEq.mul_left _ h1
    have e3 := Int.ModEq.sub (Int.ModEq.refl ((-1) ^ m * (2 * ((1 - m) * (dimE p : ℤ))))) e2
    calc 2 * trace (N p ^ m) ≡ 2 * ((-1) ^ m * ((1 - m) * (dimE p : ℤ) - m * Rtr p 1)) [ZMOD (p : ℤ) ^ 3] := e1
      _ = (-1) ^ m * (2 * ((1 - m) * (dimE p : ℤ))) - (-1) ^ m * (m : ℤ) * (2 * Rtr p 1) := by ring
      _ ≡ (-1) ^ m * (2 * ((1 - m) * (dimE p : ℤ))) - (-1) ^ m * (m : ℤ) * (dimE p : ℤ) [ZMOD (p : ℤ) ^ 3] := e3
      _ = (-1) ^ m * (2 - 3 * m) * (dimE p : ℤ) := by ring
  refine ⟨hN, ?_⟩
  rw [trace_T_pow hp (by omega) m]
  exact hN

end AlonTarsiTwoP
