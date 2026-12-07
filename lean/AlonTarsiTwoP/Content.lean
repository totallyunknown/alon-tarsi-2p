/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Words

/-!
# Gauss's lemma for the `p`-content (used in the proof of Lemma 4.3)

The `p`-content of a nonzero polynomial with integer coefficients is the largest power of `p` dividing all its
coefficients. Here `pContent p f ∈ ℕ∞` is its exponent, the minimum of the `p`-adic valuations of the nonzero
coefficients (`⊤` for `f = 0`).

* `pContent_mul` (Gauss's lemma, used in the proof of Lemma 4.3): `pContent p (f g) = pContent p f + pContent p g`.
* `coeffDvd_iff_le_pContent`: `p^k` divides `f` coefficientwise iff `k ≤ pContent p f`.
* `pContent_pow`, `pContent_det_mvPolynomialX` (the generic determinant has content `1`), `coeffDvd_aeval`
  (substitution preserves coefficientwise divisibility).
-/

namespace AlonTarsiTwoP

open Finset MvPolynomial

variable {σ : Type*}

/-- The exponent of the `p`-content of `f ∈ ℤ[σ]`: the minimum of `v_p` over the nonzero coefficients (`⊤` if
`f = 0`). -/
noncomputable def pContent (p : ℕ) (f : MvPolynomial σ ℤ) : ℕ∞ :=
  f.support.inf fun m => (padicValInt p (f.coeff m) : ℕ∞)

/-- `p^k` divides `f` coefficientwise iff `k ≤ pContent p f`. -/
theorem coeffDvd_iff_le_pContent {p : ℕ} (hp : p.Prime) (f : MvPolynomial σ ℤ) (k : ℕ) :
    CoeffDvd ((p : ℤ) ^ k) f ↔ (k : ℕ∞) ≤ pContent p f := by
  have := Fact.mk hp
  constructor
  · intro h
    refine Finset.le_inf fun m hm => ?_
    have hne : f.coeff m ≠ 0 := mem_support_iff.1 hm
    have := (padicValInt_dvd_iff k (f.coeff m)).1 (h m)
    rcases this with h0 | hle
    · exact absurd h0 hne
    · exact_mod_cast hle
  · intro h m
    by_cases hm : m ∈ f.support
    · have hle := (Finset.inf_le hm).trans' h
      rw [padicValInt_dvd_iff]
      right; exact_mod_cast hle
    · rw [notMem_support_iff.1 hm]; exact dvd_zero _

/-- The content exponent is `⊤` exactly for the zero polynomial. -/
lemma pContent_eq_top_iff (p : ℕ) (f : MvPolynomial σ ℤ) : pContent p f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨m, hm⟩ := ne_zero_iff.1 hf
    have := Finset.inf_le (f := fun m => (padicValInt p (f.coeff m) : ℕ∞)) (mem_support_iff.2 hm)
    have h' : (f.support.inf fun m => (padicValInt p (f.coeff m) : ℕ∞)) = ⊤ := h
    rw [h'] at this
    exact ENat.natCast_ne_top _ (top_le_iff.1 this)
  · rintro rfl; simp [pContent]

/-- **Gauss's lemma** (used in the proof of Lemma 4.3). The `p`-content of a product of two integral polynomials is the product of their
`p`-contents. -/
theorem pContent_mul {p : ℕ} (hp : p.Prime) (f g : MvPolynomial σ ℤ) :
    pContent p (f * g) = pContent p f + pContent p g := by
  have := Fact.mk hp
  by_cases hf : f = 0
  · rw [hf, zero_mul, (pContent_eq_top_iff p 0).2 rfl, top_add]
  by_cases hg : g = 0
  · rw [hg, mul_zero, (pContent_eq_top_iff p 0).2 rfl, add_top]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (mt (pContent_eq_top_iff p f).1 hf)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (mt (pContent_eq_top_iff p g).1 hg)
  rw [← ha, ← hb]
  -- factor out the contents
  have hfa : CoeffDvd ((p : ℤ) ^ a) f := (coeffDvd_iff_le_pContent hp f a).2 ha.le
  have hgb : CoeffDvd ((p : ℤ) ^ b) g := (coeffDvd_iff_le_pContent hp g b).2 hb.le
  obtain ⟨f', hf'⟩ := (C_dvd_iff_dvd_coeff _ _).2 hfa
  obtain ⟨g', hg'⟩ := (C_dvd_iff_dvd_coeff _ _).2 hgb
  have hnf : ¬ CoeffDvd ((p : ℤ) ^ (a + 1)) f := by
    rw [coeffDvd_iff_le_pContent hp, ← ha]; norm_cast; omega
  have hng : ¬ CoeffDvd ((p : ℤ) ^ (b + 1)) g := by
    rw [coeffDvd_iff_le_pContent hp, ← hb]; norm_cast; omega
  -- `f' mod p ≠ 0`
  have hmapf : f'.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    apply hnf
    intro m
    have : (p : ℤ) ∣ f'.coeff m := by
      have := congrArg (fun q => q.coeff m) h0
      simpa [coeff_map, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
    rw [hf', coeff_C_mul, pow_succ]
    exact mul_dvd_mul_left _ this
  have hmapg : g'.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    apply hng
    intro m
    have : (p : ℤ) ∣ g'.coeff m := by
      have := congrArg (fun q => q.coeff m) h0
      simpa [coeff_map, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
    rw [hg', coeff_C_mul, pow_succ]
    exact mul_dvd_mul_left _ this
  have hfg : f * g = C ((p : ℤ) ^ (a + b)) * (f' * g') := by
    rw [hf', hg', pow_add, C_mul]; ring
  have hlow : CoeffDvd ((p : ℤ) ^ (a + b)) (f * g) := by
    intro m; rw [hfg, coeff_C_mul]; exact dvd_mul_right _ _
  have hhigh : ¬ CoeffDvd ((p : ℤ) ^ (a + b + 1)) (f * g) := by
    intro h
    have hprod : (f' * g').map (Int.castRingHom (ZMod p)) = 0 := by
      ext m
      have hm := h m
      rw [hfg, coeff_C_mul, pow_succ] at hm
      have hpz : ((p : ℤ) ^ (a + b)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have := (mul_dvd_mul_iff_left hpz).1 hm
      rw [coeff_map, eq_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 this]
      simp
    rw [map_mul] at hprod
    rcases mul_eq_zero.1 hprod with h0 | h0
    · exact hmapf h0
    · exact hmapg h0
  have h1 := (coeffDvd_iff_le_pContent hp _ _).1 hlow
  have h2 := mt (coeffDvd_iff_le_pContent hp _ _).2 hhigh
  push_cast at h1 h2 ⊢
  rw [not_le] at h2
  exact le_antisymm (Order.le_of_lt_add_one h2) h1

/-- A coefficientwise multiple of `n` evaluates to a multiple of `n`. -/
lemma dvd_eval_of_coeffDvd {σ : Type*} {n : ℤ} {q : MvPolynomial σ ℤ} (h : CoeffDvd n q) (x : σ → ℤ) :
    n ∣ eval x q := by
  obtain ⟨q', rfl⟩ := (C_dvd_iff_dvd_coeff _ _).2 h
  rw [map_mul, eval_C]; exact dvd_mul_right _ _

/-- Substitution preserves coefficientwise divisibility. -/
lemma coeffDvd_aeval {σ τ : Type*} {n : ℤ} {q : MvPolynomial σ ℤ} (h : CoeffDvd n q) (f : σ → MvPolynomial τ ℤ) :
    CoeffDvd n (aeval f q) := by
  obtain ⟨q', rfl⟩ := (C_dvd_iff_dvd_coeff _ _).2 h
  intro m
  rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, coeff_C_mul]
  exact dvd_mul_right _ _

open Matrix in
/-- The generic determinant has `p`-content `1` (exponent `0`). -/
lemma pContent_det_mvPolynomialX {p : ℕ} (hp : p.Prime) (n : ℕ) :
    pContent p (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).det = 0 := by
  have h : ¬ CoeffDvd ((p : ℤ) ^ 1) (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).det := by
    intro h
    have := dvd_eval_of_coeffDvd h (fun ij => (1 : Matrix (Fin n) (Fin n) ℤ) ij.1 ij.2)
    rw [eval_det_mvPolynomialX, show (Matrix.of fun i j => (1 : Matrix (Fin n) (Fin n) ℤ) i j) = 1 from rfl,
      det_one, pow_one] at this
    exact hp.one_lt.ne' (Int.natCast_dvd_natCast.1 (by simpa using this) |> Nat.dvd_one.1)
  rw [coeffDvd_iff_le_pContent hp] at h
  push Not at h
  exact Order.lt_one_iff.1 h

lemma pContent_pow {σ : Type*} {p : ℕ} (hp : p.Prime) (f : MvPolynomial σ ℤ) (n : ℕ) :
    pContent p (f ^ n) = n * pContent p f := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    have : ¬ CoeffDvd ((p : ℤ) ^ 1) (1 : MvPolynomial σ ℤ) := by
      intro h
      have := h 0
      rw [AddMonoidAlgebra.coeff_one_zero, pow_one] at this
      exact hp.one_lt.ne' (Int.natCast_dvd_natCast.1 (by simpa using this) |> Nat.dvd_one.1)
    rw [coeffDvd_iff_le_pContent hp] at this
    push Not at this
    exact Order.lt_one_iff.1 this
  | succ n ih => rw [pow_succ, pContent_mul hp, ih]; push_cast; ring

end AlonTarsiTwoP
