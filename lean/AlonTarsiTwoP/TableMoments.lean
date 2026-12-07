/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Harmonic
import AlonTarsiTwoP.Inversion

/-!
# Moments of `2 × 2` tables modulo `p` (tools for Lemma 3.9)

Everything here is computed in `𝔽_p`, with polynomials of degree below `p`; it replaces the Beta integrals,
cumulant integrals and the Euler-Maclaurin formula of the paper's proof of Lemma 3.9.

* `betaI`: the functional `∫_0^1` on `𝔽_p[v]`, `v^n ↦ 1/(n+1)`; `betaI_beta` (Beta integral
  `∫ v^a (1-v)^b = a! b!/(a+b+1)!`), `betaI_derivative` (`∫ P' = P(1) - P(0)`), `betaI_by_parts`.
* `texpS`, `tlogS`: truncated exponential and logarithm on `𝔽_p[v][z]` modulo `z^p` (`texpS_add`, `texpS_tlogS`,
  `tlogS_texpS`: `L(E(z) - 1) ≡ z`).
* `kap`: the Bernoulli cumulant polynomials, `log(1 - v + v e^z) = ∑ κ_n(v) z^n/n!` (explicitly
  `κ_n = n! [z^n] L(v (E(z) - 1))`); `kap_succ` (`κ_{n+1} = v(1-v) κ_n'`), `betaI_kap_eq` (`∫ κ_k = B_k`),
  `betaI_pair` (`∫ κ_{a-1}' κ_b = (-1)^a B_{p-3}` for `a + b = p - 1`, i.e. `∫ κ_a κ_b dv/(v(1-v)) = (-1)^a B_{a+b-2}`).
* The moment generating series of `Δ = m a - l c` for fixed rows `l, m`: `A(mz)^l A(-lz)^m` with
  `A(w) = 1 - v + v E(w)` (`qS_moment`), its cumulant form `E((l + m) l m G)` (`qS_moment_exp`, `qS_Lt_comb`),
  `G = v(1-v) Ĝ` (`Gser_eq`), and the divided moment `D_{l,m}` with the depth expansion `Dpoly_eq`.
* `depth_one`, `depth_two` (with `pair_g_sum`), `deep_hom` (the deep terms are homogeneous of degree `p - 1 - 2j` in
  `(l, m)`, via `HomR` and `GS`).
* Triangle sums over `k_1, k_2 ≥ 1`, `k_1 + k_2 < p`: `sum_Kset_pow` (Faulhaber), `tri_monomial`, `tri_hom`
  (forward differences), `tri_pair` (`∑ (s^{p-2} - k_1^{p-2} - k_2^{p-2}) ≡ -3`).
-/

namespace AlonTarsiTwoP

namespace TabAux

open Finset Polynomial
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The Beta functional -/

/-- `∫_0^1 P(v) dv` on `𝔽_p[v]`: `v^n ↦ 1/(n+1)` (meaningful for degree below `p - 1`). -/
noncomputable def betaI : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
  Polynomial.lsum fun n => (((n + 1 : ℕ) : ZMod p)⁻¹) • LinearMap.id

lemma betaI_monomial (n : ℕ) (a : ZMod p) : betaI (monomial n a) = a * ((n + 1 : ℕ) : ZMod p)⁻¹ := by
  rw [betaI, Polynomial.lsum_apply, sum_monomial_index _ _ (by simp)]
  simp [mul_comm]

lemma betaI_C_mul_X_pow (n : ℕ) (a : ZMod p) : betaI (C a * X ^ n) = a * ((n + 1 : ℕ) : ZMod p)⁻¹ := by
  rw [C_mul_X_pow_eq_monomial, betaI_monomial]

lemma betaI_X_pow (n : ℕ) : betaI (X ^ n : (ZMod p)[X]) = ((n + 1 : ℕ) : ZMod p)⁻¹ := by
  rw [← one_mul (X ^ n), ← C_1, betaI_C_mul_X_pow, one_mul]

lemma factorial_ne_zero' {n : ℕ} (hn : n < p) : ((n ! : ℕ) : ZMod p) ≠ 0 := InvAux.factorial_ne_zero hn

/-- The Beta integral `∫ v^a (1-v)^b = a! b!/(a+b+1)!` for `a + b + 1 < p`. -/
lemma betaI_beta (a b : ℕ) (h : a + b + 1 < p) :
    betaI (X ^ a * (1 - X) ^ b : (ZMod p)[X]) =
      ((a ! * b ! : ℕ) : ZMod p) * (((a + b + 1)! : ℕ) : ZMod p)⁻¹ := by
  induction b generalizing a with
  | zero =>
    rw [pow_zero, mul_one, betaI_X_pow, Nat.factorial_zero, mul_one, add_zero, Nat.factorial_succ]
    have h1 := factorial_ne_zero' (p := p) (n := a) (by omega)
    have h2 := InvAux.natCast_ne_zero (p := p) (n := a + 1) (by omega) (by omega)
    push_cast at h1 h2 ⊢
    field_simp
  | succ b ih =>
    have e : (X ^ a * (1 - X) ^ (b + 1) : (ZMod p)[X]) = X ^ a * (1 - X) ^ b - X ^ (a + 1) * (1 - X) ^ b := by
      ring
    rw [e, map_sub, ih a (by omega), ih (a + 1) (by omega)]
    have f1 := factorial_ne_zero' (p := p) (n := a + b + 1) (by omega)
    have f2 := factorial_ne_zero' (p := p) (n := a + b + 2) (by omega)
    rw [show a + 1 + b + 1 = a + b + 2 by ring, show a + (b + 1) + 1 = a + b + 2 by ring]
    rw [show (a + b + 2)! = (a + b + 2) * (a + b + 1)! from Nat.factorial_succ _,
      show (a + 1)! = (a + 1) * a ! from Nat.factorial_succ _, show (b + 1)! = (b + 1) * b ! from Nat.factorial_succ _]
    rw [show (a + b + 2)! = (a + b + 2) * (a + b + 1)! from Nat.factorial_succ _] at f2
    push_cast at f1 f2 ⊢
    have f3 : ((a : ZMod p) + b + 2) ≠ 0 := by
      have := InvAux.natCast_ne_zero (p := p) (n := a + b + 2) (by omega) (by omega)
      push_cast at this; exact this
    field_simp
    ring

/-- `∫_0^1 P' = P(1) - P(0)` for `deg P < p`. -/
lemma betaI_derivative {P : (ZMod p)[X]} (hP : P.natDegree < p) :
    betaI (derivative P) = P.eval 1 - P.eval 0 := by
  rw [P.as_sum_range' p hP]
  simp only [map_sum, eval_finsetSum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [← C_mul_X_pow_eq_monomial]
  rcases n with _ | n
  · simp
  · rw [derivative_C_mul_X_pow, show n + 1 - 1 = n by omega, betaI_C_mul_X_pow]
    have h1 := InvAux.natCast_ne_zero (p := p) (n := n + 1) (by omega) hn
    push_cast at h1 ⊢
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, zero_pow (Nat.succ_ne_zero n), mul_zero,
      sub_zero]
    field_simp


/-! ### Truncated exponential and logarithm over `𝔽_p[v][z]` -/

/-- Power series in `z` (outer variable) with coefficients in `𝔽_p[v]`. -/
abbrev SR (p : ℕ) := Polynomial (Polynomial (ZMod p))

/-- The truncated exponential `E(f) = ∑_{n<p} f^n/n!`. -/
noncomputable def texpS (f : SR p) : SR p := ∑ n ∈ range p, C (C ((n ! : ZMod p)⁻¹)) * f ^ n

/-- The truncated logarithm `L(f) = ∑_{n=1}^{p-1} (-1)^{n+1} f^n/n`. -/
noncomputable def tlogS (f : SR p) : SR p := ∑ n ∈ Ico 1 p, C (C ((-1) ^ (n + 1) * (n : ZMod p)⁻¹)) * f ^ n

/-- The quotient map `SR → SR/(z^p)`. -/
noncomputable abbrev qS : SR p →+* SR p ⧸ Ideal.span {(X : SR p) ^ p} := Ideal.Quotient.mk _

lemma qS_eq_iff {f g : SR p} : qS f = qS g ↔ (X : SR p) ^ p ∣ f - g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma qS_eq_zero_iff {f : SR p} : qS f = 0 ↔ (X : SR p) ^ p ∣ f := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma algebraMap_SR (c : ZMod p) : algebraMap (ZMod p) (SR p) c = C (C c) := by
  rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

lemma aeval_texp (f : SR p) (g : (ZMod p)[X]) : aeval f (InvAux.texp g) = texpS (aeval f g) := by
  simp [InvAux.texp, texpS, map_sum, aeval_C]

lemma aeval_tlogPoly (f : SR p) : aeval f (InvAux.tlogPoly : (ZMod p)[X]) = tlogS f := by
  simp [InvAux.tlogPoly, tlogS, map_sum, aeval_C]

lemma texpS_tlogS (hp2 : p ≠ 2) {f : SR p} (hf : X ∣ f) : qS (texpS (tlogS f)) = qS (1 + f) := by
  rw [qS_eq_iff]
  obtain ⟨q, hq⟩ := InvAux.texp_tlogPoly (p := p) hp2
  have h := congrArg (aeval f) hq
  rw [map_sub, aeval_texp, aeval_tlogPoly, map_add, map_one, aeval_X, map_mul, map_pow, aeval_X] at h
  rw [h]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hf p) _

lemma texpS_congr {f g : SR p} (h : qS f = qS g) : qS (texpS f) = qS (texpS g) := by
  rw [qS_eq_iff] at h ⊢
  rw [texpS, texpS, ← sum_sub_distrib]
  refine dvd_sum fun n _ => ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow f g n)) _

lemma texpS_zero : texpS (0 : SR p) = 1 := by
  rw [texpS, sum_eq_single 0]
  · simp
  · intro n _ hn; simp [zero_pow hn]
  · intro h; exact absurd (mem_range.2 hp.out.pos) h

lemma sum_triangle' {M : Type*} [AddCommMonoid M] (q : ℕ) (F : ℕ → ℕ → M) :
    ∑ n ∈ range q, ∑ m ∈ range (n + 1), F m (n - m) =
      ∑ i ∈ range q, ∑ j ∈ range q, if i + j < q then F i j else 0 := InvAux.sum_triangle q F

lemma texpS_add {f g : SR p} (hf : X ∣ f) (hg : X ∣ g) :
    qS (texpS (f + g)) = qS (texpS f * texpS g) := by
  rw [qS_eq_iff]
  have h1 : texpS (f + g) = ∑ i ∈ range p, ∑ j ∈ range p,
      if i + j < p then C (C ((i ! : ZMod p)⁻¹)) * f ^ i * (C (C ((j ! : ZMod p)⁻¹)) * g ^ j) else 0 := by
    rw [texpS, ← sum_triangle' p (fun i j => C (C ((i ! : ZMod p)⁻¹)) * f ^ i * (C (C ((j ! : ZMod p)⁻¹)) * g ^ j))]
    refine sum_congr rfl fun n hn => ?_
    rw [add_pow, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hn' : n < p := mem_range.1 hn
    have hm' : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial hm')
    push_cast at hc
    have h1 := InvAux.factorial_ne_zero (p := p) (n := m) (by omega)
    have h2 := InvAux.factorial_ne_zero (p := p) (n := n - m) (by omega)
    have h3 := InvAux.factorial_ne_zero (p := p) hn'
    have hch : ((n.choose m : ℕ) : ZMod p) ≠ 0 := by
      intro h0; rw [h0, zero_mul, zero_mul] at hc; exact h3 hc.symm
    have this : (n ! : ZMod p)⁻¹ * (n.choose m : ZMod p) = (m ! : ZMod p)⁻¹ * ((n - m) ! : ZMod p)⁻¹ := by
      rw [← hc]; field_simp
    rw [show ((n.choose m : ℕ) : SR p) = C (C ((n.choose m : ℕ) : ZMod p)) by simp]
    calc C (C ((n ! : ZMod p)⁻¹)) * (f ^ m * g ^ (n - m) * C (C ((n.choose m : ℕ) : ZMod p)))
        = C (C ((n ! : ZMod p)⁻¹ * (n.choose m : ZMod p))) * (f ^ m * g ^ (n - m)) := by
          rw [C_mul, C_mul]; ring
      _ = _ := by rw [this, C_mul, C_mul]; ring
  have h2 : texpS f * texpS g = ∑ i ∈ range p, ∑ j ∈ range p,
      C (C ((i ! : ZMod p)⁻¹)) * f ^ i * (C (C ((j ! : ZMod p)⁻¹)) * g ^ j) := by
    rw [texpS, texpS, sum_mul_sum]
  rw [dvd_sub_comm, h1, h2, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine dvd_sum fun j _ => ?_
  split_ifs with hij
  · simp
  · have : (X : SR p) ^ (i + j) ∣ C (C ((i ! : ZMod p)⁻¹)) * f ^ i * (C (C ((j ! : ZMod p)⁻¹)) * g ^ j) := by
      rw [pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hf i) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg j) _)
    rw [sub_zero]
    exact (pow_dvd_pow (X : SR p) (show p ≤ i + j by omega)).trans this

lemma texpS_nsmul {f : SR p} (hf : X ∣ f) (n : ℕ) : qS (texpS (n • f)) = qS (texpS f) ^ n := by
  induction n with
  | zero => simp [texpS_zero]
  | succ n ih =>
    have hn : (X : SR p) ∣ n • f := by rw [nsmul_eq_mul]; exact dvd_mul_of_dvd_right hf _
    rw [succ_nsmul, texpS_add hn hf, map_mul, ih, pow_succ]

/-- A truncated exponential equal to `1` modulo `z^p` has a vanishing argument modulo `z^p`. -/
lemma texpS_eq_one {H : SR p} (hH : X ∣ H) (h : qS (texpS H) = 1) : (X : SR p) ^ p ∣ H := by
  rw [← map_one qS, qS_eq_iff] at h
  rw [X_pow_dvd_iff]
  intro d hd
  induction d using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact (X_dvd_iff.1 hH)
    · have hdiv : (X : SR p) ^ (n + 1) ∣ H := X_pow_dvd_iff.2 fun e he => ih e he (by omega)
      have hrest : (X : SR p) ^ (2 * (n + 1)) ∣ texpS H - 1 - H := by
        obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
        rw [texpS, show range p = range (q + 2) by rw [hq], sum_range_succ', sum_range_succ']
        simp only [zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, C_1,
          mul_one, one_mul]
        rw [show ∑ i ∈ range q, C (C (((i + 1 + 1)! : ZMod p)⁻¹)) * H ^ (i + 1 + 1) + H + 1 - 1 - H =
          ∑ i ∈ range q, C (C (((i + 1 + 1)! : ZMod p)⁻¹)) * H ^ (i + 1 + 1) by ring]
        refine dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
        rw [show i + 1 + 1 = 2 + i by ring, pow_add]
        refine dvd_mul_of_dvd_left ?_ _
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd hdiv 2
      have e1 := (X_pow_dvd_iff.1 h) (n + 1) hd
      have e2 := (X_pow_dvd_iff.1 hrest) (n + 1) (by omega)
      rw [coeff_sub, coeff_sub] at e2
      rw [coeff_sub] at e1
      linear_combination e1 - e2

lemma X_dvd_texpS_sub_one {f : SR p} (hf : X ∣ f) : (X : SR p) ∣ texpS f - 1 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.two_le; omega⟩
  rw [texpS, show range p = range (q + 1) by rw [hq], sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, C_1, mul_one, add_sub_cancel_right]
  exact dvd_sum fun i _ => dvd_mul_of_dvd_right (dvd_pow hf (Nat.succ_ne_zero i)) _

lemma X_dvd_tlogS {f : SR p} (hf : X ∣ f) : (X : SR p) ∣ tlogS f := by
  rw [tlogS]
  exact dvd_sum fun n hn => dvd_mul_of_dvd_right (dvd_pow hf (by have := (mem_Ico.1 hn).1; omega)) _

/-- `L(E(z) - 1) ≡ z (mod z^p)`. -/
lemma tlogS_texpS (hp2 : p ≠ 2) : qS (tlogS (texpS (X : SR p) - 1)) = qS (X : SR p) := by
  have hy : (X : SR p) ∣ texpS (X : SR p) - 1 := X_dvd_texpS_sub_one (dvd_refl X)
  set A := tlogS (texpS (X : SR p) - 1) with hA
  have hAX : (X : SR p) ∣ A := X_dvd_tlogS hy
  have h1 : qS (texpS A) = qS (texpS (X : SR p)) := by
    rw [hA, texpS_tlogS hp2 hy]; congr 1; ring
  have h2 : qS (texpS (A - X)) * qS (texpS (X : SR p)) = qS (texpS (X : SR p)) := by
    rw [← map_mul, ← texpS_add (dvd_sub hAX (dvd_refl X)) (dvd_refl X), sub_add_cancel, h1]
  have h3 : qS (texpS (X : SR p)) * qS (texpS (-(X : SR p))) = 1 := by
    rw [← map_mul, ← texpS_add (dvd_refl X) (dvd_neg.2 (dvd_refl X)), add_neg_cancel, texpS_zero, map_one]
  have h4 : qS (texpS (A - X)) = 1 := by
    calc qS (texpS (A - X)) = qS (texpS (A - X)) * qS (texpS (X : SR p)) * qS (texpS (-(X : SR p))) := by
          linear_combination (-(qS (texpS (A - X)))) * h3
      _ = 1 := by rw [h2, h3]
  rw [qS_eq_iff]
  exact texpS_eq_one (dvd_sub hAX (dvd_refl X)) h4

/-! ### Single-variable versions -/

/-- The coefficient embedding `𝔽_p[z] → 𝔽_p[v][z]`. -/
noncomputable abbrev embS : (ZMod p)[X] →+* SR p := Polynomial.mapRingHom (C : ZMod p →+* (ZMod p)[X])

lemma embS_texp (f : (ZMod p)[X]) : embS (InvAux.texp f) = texpS (embS f) := by
  simp [InvAux.texp, texpS, map_sum]

lemma embS_aeval_tlogPoly (f : (ZMod p)[X]) : embS (aeval f (InvAux.tlogPoly : (ZMod p)[X])) = tlogS (embS f) := by
  simp [InvAux.tlogPoly, tlogS, map_sum]

lemma embS_dvd_iff {F : (ZMod p)[X]} {n : ℕ} : (X : SR p) ^ n ∣ embS F ↔ (X : (ZMod p)[X]) ^ n ∣ F := by
  have h := Polynomial.map_dvd_map (C : ZMod p →+* (ZMod p)[X]) (C_injective) (monic_X_pow n) (y := F)
  rw [Polynomial.map_pow, Polynomial.map_X] at h
  exact h

/-- `y₀ = E(z) - 1 ∈ 𝔽_p[z]`. -/
noncomputable def y0 (p : ℕ) [Fact p.Prime] : (ZMod p)[X] := InvAux.texp X - 1

lemma tlog_y0 (hp2 : p ≠ 2) :
    (X : (ZMod p)[X]) ^ p ∣ aeval (y0 p) (InvAux.tlogPoly : (ZMod p)[X]) - X := by
  rw [← embS_dvd_iff, map_sub, embS_aeval_tlogPoly, y0, map_sub, embS_texp, map_one]
  have h := tlogS_texpS (p := p) hp2
  rw [qS_eq_iff] at h
  simpa using h

/-! ### The Bernoulli cumulant polynomials -/

/-- `c_j = (-1)^{j+1}/j`, the coefficients of the truncated logarithm. -/
noncomputable def cL (p : ℕ) [Fact p.Prime] (j : ℕ) : ZMod p := (-1) ^ (j + 1) * (j : ZMod p)⁻¹

/-- The Bernoulli cumulant polynomials `κ_n(v) = n! [z^n] L(v (E(z) - 1))`, i.e.
`log(1 - v + v e^z) = ∑_n κ_n(v) z^n/n!`. -/
noncomputable def kap (p : ℕ) [Fact p.Prime] (n : ℕ) : (ZMod p)[X] :=
  ∑ j ∈ Ico 1 p, C ((n ! : ZMod p) * cL p j * ((y0 p) ^ j).coeff n) * X ^ j

lemma y0_coeff_zero : (y0 p).coeff 0 = 0 := by
  have := InvAux.coeff_texp_C_mul_X (p := p) 1 (n := 0) hp.out.pos
  rw [C_1, one_mul] at this
  rw [y0, coeff_sub, this, coeff_one_zero]; simp

lemma X_dvd_y0 : (X : (ZMod p)[X]) ∣ y0 p := X_dvd_iff.2 y0_coeff_zero

lemma y0_coeff {n : ℕ} (hn : 1 ≤ n) (hnp : n < p) : (y0 p).coeff n = ((n ! : ℕ) : ZMod p)⁻¹ := by
  have := InvAux.coeff_texp_C_mul_X (p := p) 1 (n := n) hnp
  rw [C_1, one_mul, one_pow, mul_one] at this
  rw [y0, coeff_sub, this, coeff_one, ite_eq_right (by omega), sub_zero]

lemma texp_X_eq : InvAux.texp (X : (ZMod p)[X]) = 1 + y0 p := by rw [y0]; ring

lemma y0_pow_coeff_lt {j n : ℕ} (h : n < j) : ((y0 p) ^ j).coeff n = 0 := by
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd (X_dvd_y0 (p := p)) j
  rw [hq, coeff_X_pow_mul', ite_eq_right (by omega)]

lemma y0_pow_coeff_self (j : ℕ) (_hj : j < p) : ((y0 p) ^ j).coeff j = 1 := by
  obtain ⟨q, hq⟩ := X_dvd_y0 (p := p)
  have hq0 : q.coeff 0 = 1 := by
    have h1 := y0_coeff (p := p) (n := 1) le_rfl (by have := hp.out.two_le; omega)
    rw [hq, coeff_X_mul] at h1
    simpa using h1
  rw [hq, mul_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow,
    ← coeff_zero_eq_eval_zero, hq0, one_pow]

/-- `(n+1) [z^{n+1}] y₀^j = j ([z^n] y₀^{j-1} + [z^n] y₀^j)` for `n + 1 < p`: from `y₀' ≡ 1 + y₀`. -/
lemma y0_pow_coeff_succ {j n : ℕ} (hj : 1 ≤ j) (hn : n + 1 < p) :
    ((n + 1 : ℕ) : ZMod p) * ((y0 p) ^ j).coeff (n + 1) =
      (j : ZMod p) * (((y0 p) ^ (j - 1)).coeff n + ((y0 p) ^ j).coeff n) := by
  have hpow : (y0 p) ^ (j - 1) * y0 p = (y0 p) ^ j := by rw [← pow_succ, Nat.sub_add_cancel hj]
  have hd : derivative ((y0 p) ^ j) = C (j : ZMod p) * ((y0 p) ^ (j - 1) + (y0 p) ^ j) -
      C ((j : ZMod p) * (((p - 1) ! : ℕ) : ZMod p)⁻¹) * ((y0 p) ^ (j - 1) * X ^ (p - 1)) := by
    rw [derivative_pow, y0, derivative_sub, derivative_one, sub_zero, InvAux.derivative_texp, derivative_X,
      one_mul, ← y0, texp_X_eq, ← hpow, C_mul]
    simp only [C_eq_natCast]
    ring
  have h := congrArg (fun P => P.coeff n) hd
  simp only [coeff_derivative, coeff_sub, coeff_C_mul, coeff_add] at h
  rw [coeff_mul_X_pow', ite_eq_right (by omega), mul_zero, sub_zero] at h
  push_cast at h ⊢
  linear_combination h

lemma kap_coeff (n i : ℕ) : (kap p n).coeff i =
    if 1 ≤ i ∧ i < p then (n ! : ZMod p) * cL p i * ((y0 p) ^ i).coeff n else 0 := by
  rw [kap, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_Ico]

lemma cL_mul_self {i : ℕ} (h1 : 1 ≤ i) (h2 : i < p) : cL p i * (i : ZMod p) = (-1) ^ (i + 1) := by
  rw [cL, mul_assoc, inv_mul_cancel₀ (InvAux.natCast_ne_zero (by omega) h2), mul_one]

lemma kap_one : kap p 1 = X := by
  have hp2 := hp.out.two_le
  rw [kap, sum_eq_single 1]
  · rw [y0_pow_coeff_self 1 (by omega), cL]
    simp
  · intro j hj hj1
    rw [y0_pow_coeff_lt (by have := (mem_Ico.1 hj).1; omega)]
    simp
  · intro h; exact absurd (mem_Ico.2 ⟨le_rfl, by omega⟩) h

lemma kap_eval_zero (n : ℕ) : (kap p n).eval 0 = 0 := by
  rw [kap, eval_finsetSum]
  refine sum_eq_zero fun j hj => ?_
  rw [eval_mul, eval_pow, eval_X, zero_pow (by have := (mem_Ico.1 hj).1; omega), mul_zero]

lemma kap_natDegree (n : ℕ) : (kap p n).natDegree < p := by
  have hp1 := hp.out.one_le
  rw [Nat.lt_iff_le_pred hp.out.pos]
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
  rw [kap_coeff, ite_eq_right (by omega)]

/-- The cumulant recursion `κ_{n+1} = v (1-v) κ_n'` (`1 ≤ n`, `n + 1 < p`). -/
lemma kap_succ {n : ℕ} (hn1 : 1 ≤ n) (hn : n + 1 < p) :
    kap p (n + 1) = X * (1 - X) * derivative (kap p n) := by
  rw [show (X : (ZMod p)[X]) * (1 - X) * derivative (kap p n) =
    X * derivative (kap p n) - X * (X * derivative (kap p n)) by ring]
  ext i
  rw [coeff_sub]
  rcases i with _ | _ | i
  · simp [kap_coeff]
  · simp only [coeff_X_mul, coeff_X_mul_zero, coeff_derivative, sub_zero]
    rw [kap_coeff, kap_coeff, ite_eq_left ⟨le_rfl, by omega⟩, ite_eq_left ⟨le_rfl, by omega⟩]
    have h := y0_pow_coeff_succ (p := p) (j := 1) le_rfl hn
    rw [pow_zero, coeff_one, ite_eq_right (by omega), zero_add] at h
    rw [Nat.factorial_succ]
    push_cast at h ⊢
    linear_combination (n ! : ZMod p) * cL p 1 * h
  · simp only [coeff_X_mul, coeff_derivative]
    rw [kap_coeff, kap_coeff, kap_coeff]
    by_cases hi : i + 2 < p
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩]
      have h := y0_pow_coeff_succ (p := p) (j := i + 2) (by omega) hn
      have c1 := cL_mul_self (p := p) (i := i + 2) (by omega) hi
      have c2 := cL_mul_self (p := p) (i := i + 1) (by omega) (by omega)
      rw [show i + 2 - 1 = i + 1 by omega] at h
      rw [Nat.factorial_succ]
      simp only [show i + 1 + 1 = i + 2 from rfl] at *
      push_cast at h c1 c2 ⊢
      linear_combination (n ! : ZMod p) * cL p (i + 2) * h + (n ! : ZMod p) * ((y0 p) ^ (i + 1)).coeff n * c1 +
        (n ! : ZMod p) * ((y0 p) ^ (i + 1)).coeff n * c2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul, zero_sub]
      by_cases hi' : i + 1 < p
      · rw [ite_eq_left ⟨by omega, hi'⟩, y0_pow_coeff_lt (by omega)]; simp
      · rw [ite_eq_right (by omega)]; simp

lemma kap_eval_one {n : ℕ} (hn : 2 ≤ n) (hnp : n < p) : (kap p n).eval 1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [kap_succ (by omega) hnp]
  simp

/-! ### `∫ κ_n = B_n` -/

/-- `Ψ(T) = ∑_{j=1}^{p-1} c_j T^j/(j+1)`, so that `∫ κ_n = n! [z^n] Ψ(y₀)`. -/
noncomputable def psiT (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ j ∈ Ico 1 p, C (cL p j * ((j + 1 : ℕ) : ZMod p)⁻¹) * X ^ j

lemma tlogPoly_eq : (InvAux.tlogPoly : (ZMod p)[X]) = ∑ j ∈ Ico 1 p, C (cL p j) * X ^ j := rfl

lemma coeff_sum_Ico (a : ℕ → ZMod p) (i : ℕ) :
    (∑ j ∈ Ico 1 p, C (a j) * X ^ j : (ZMod p)[X]).coeff i = if 1 ≤ i ∧ i < p then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_Ico]

/-- `T Ψ(T) ≡ (1 + T) L(T) - T (mod T^p)`. -/
lemma psiT_rel : (X : (ZMod p)[X]) ^ p ∣ X * psiT p - (1 + X) * InvAux.tlogPoly + X := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [tlogPoly_eq, psiT, add_mul, one_mul, coeff_add, coeff_sub, coeff_add, coeff_X]
  rcases d with _ | d
  · simp
  · rw [coeff_X_mul, coeff_X_mul, coeff_sum_Ico, coeff_sum_Ico, coeff_sum_Ico]
    rcases d with _ | d
    · simp [cL, show 1 < p by omega]
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega)]
      have h1 := InvAux.natCast_ne_zero (p := p) (n := d + 1) (by omega) (by omega)
      have h2 := InvAux.natCast_ne_zero (p := p) (n := d + 2) (by omega) hd
      simp only [cL]
      push_cast at h1 h2 ⊢
      rw [show (d : ZMod p) + 1 + 1 = d + 2 by ring]
      field_simp
      ring

/-- `y₀ Ψ(y₀) ≡ (1 + y₀) z - y₀ (mod z^p)`. -/
lemma psi_y0_rel (hp2 : p ≠ 2) :
    (X : (ZMod p)[X]) ^ p ∣ y0 p * aeval (y0 p) (psiT p) - ((1 + y0 p) * X - y0 p) := by
  obtain ⟨q, hq⟩ := psiT_rel (p := p)
  have h := congrArg (aeval (y0 p)) hq
  simp only [map_add, map_sub, map_mul, map_one, aeval_X, map_pow] at h
  have hd1 : (X : (ZMod p)[X]) ^ p ∣ y0 p * aeval (y0 p) (psiT p) - (1 + y0 p) *
      aeval (y0 p) (InvAux.tlogPoly : (ZMod p)[X]) + y0 p := by
    rw [h]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd X_dvd_y0 p) _
  have hd2 := dvd_mul_of_dvd_right (tlog_y0 (p := p) hp2) (1 + y0 p)
  have := dvd_add hd1 hd2
  convert this using 1
  ring

lemma betaI_kap (n : ℕ) : betaI (kap p n) = (n ! : ZMod p) * (aeval (y0 p) (psiT p)).coeff n := by
  rw [kap, map_sum, psiT, map_sum, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [betaI_C_mul_X_pow, map_mul, aeval_C, map_pow, aeval_X, algebraMap_eq, coeff_C_mul]
  ring

lemma X_dvd_aeval_psiT : (X : (ZMod p)[X]) ∣ aeval (y0 p) (psiT p) := by
  rw [psiT, map_sum]
  refine dvd_sum fun j hj => ?_
  rw [map_mul, map_pow, aeval_X]
  exact dvd_mul_of_dvd_right (dvd_pow X_dvd_y0 (by have := (mem_Ico.1 hj).1; omega)) _

/-- The recursion of `β_k = ∫ κ_k`: `∑_{k<n} binom(n,k) β_k = n - 1` for `2 ≤ n < p` (with `β_0 = 0`). -/
lemma beta_rec (hp2 : p ≠ 2) {n : ℕ} (hn : 2 ≤ n) (hnp : n < p) :
    ∑ k ∈ range n, ((n.choose k : ℕ) : ZMod p) * betaI (kap p k) = (n : ZMod p) - 1 := by
  set Ψ := aeval (y0 p) (psiT p)
  have h := (X_pow_dvd_iff.1 (psi_y0_rel (p := p) hp2)) n hnp
  rw [coeff_sub, coeff_sub, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [show (1 + y0 p) * X = X * (1 + y0 p) by ring] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [coeff_X_mul, coeff_add, coeff_one, ite_eq_right (by omega), zero_add, y0_coeff (by omega) (by omega),
    y0_coeff (by omega) (by omega)] at h
  rw [sum_range_succ', y0_coeff_zero, zero_mul, add_zero] at h
  have hΨ0 : Ψ.coeff 0 = 0 := X_dvd_iff.1 X_dvd_aeval_psiT
  -- rewrite both sides in terms of `β_k = k! Ψ_k`
  have hfac : ∀ k ∈ range (m + 2), ((m + 2).choose k : ZMod p) * betaI (kap p k) =
      ((m + 2) ! : ZMod p) * ((((m + 2 - k)! : ℕ) : ZMod p)⁻¹ * Ψ.coeff k) := by
    intro k hk
    rw [mem_range] at hk
    rw [betaI_kap]
    have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 2 by omega))
    push_cast at hc
    have f1 := InvAux.factorial_ne_zero (p := p) (n := m + 2 - k) (by omega)
    rw [← hc]
    field_simp
    rfl
  rw [sum_congr rfl hfac, ← mul_sum]
  have hsum : ∑ k ∈ range (m + 2), (((m + 2 - k)! : ℕ) : ZMod p)⁻¹ * Ψ.coeff k =
      ∑ i ∈ range (m + 2), (y0 p).coeff (i + 1) * Ψ.coeff (m + 2 - (i + 1)) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [y0_coeff (by omega) (by omega), show m + 2 - 1 - i = m + 2 - (i + 1) by omega,
      show m + 2 - (m + 2 - (i + 1)) = i + 1 by omega]
  rw [hsum]
  simp only at h
  rw [sub_eq_zero] at h
  rw [h]
  have f1 := InvAux.factorial_ne_zero (p := p) (n := m + 1) (by omega)
  have f2 := InvAux.natCast_ne_zero (p := p) (n := m + 2) (by omega) hnp
  rw [show (m + 2)! = (m + 2) * (m + 1)! from Nat.factorial_succ _]
  push_cast at f1 f2 ⊢
  field_simp

lemma kap_zero : kap p 0 = 0 := by
  rw [kap]
  refine sum_eq_zero fun j hj => ?_
  rw [y0_pow_coeff_lt (by have := (mem_Ico.1 hj).1; omega)]
  simp

lemma binom_rec_unique {f g : ℕ → ZMod p} (h0 : f 0 = g 0)
    (h : ∀ n, 2 ≤ n → n < p → ∑ k ∈ range n, ((n.choose k : ℕ) : ZMod p) * f k =
      ∑ k ∈ range n, ((n.choose k : ℕ) : ZMod p) * g k) {k : ℕ} (hk : k + 1 < p) : f k = g k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact h0
    · have hk' := h (k + 1 + 1) (by omega) hk
      have hpart : ∑ x ∈ range (k + 1), (((k + 1 + 1).choose x : ℕ) : ZMod p) * f x =
          ∑ x ∈ range (k + 1), (((k + 1 + 1).choose x : ℕ) : ZMod p) * g x :=
        sum_congr rfl fun j hj => by rw [ih j (mem_range.1 hj) (by have := mem_range.1 hj; omega)]
      have e1 := sum_range_succ (fun x => (((k + 1 + 1).choose x : ℕ) : ZMod p) * f x) (k + 1)
      have e2 := sum_range_succ (fun x => (((k + 1 + 1).choose x : ℕ) : ZMod p) * g x) (k + 1)
      rw [e1, e2, hpart] at hk'
      have hne := InvAux.natCast_ne_zero (p := p) (n := k + 1 + 1) (by omega) hk
      rw [Nat.choose_succ_self_right] at hk'
      exact mul_left_cancel₀ hne (add_left_cancel hk')

lemma pint_bernoulli' {k : ℕ} (hk : k + 2 ≤ p) : PInt p (bernoulli' k) := by
  by_cases h1 : k = 1
  · subst h1
    rw [bernoulli'_one, one_div]
    have := PInt.inv_natCast (p := p) (n := 2) (by norm_num) (by omega)
    simpa using this
  · rw [← bernoulli_eq_bernoulli'_of_ne_one h1]
    exact pint_bernoulli hk

/-- **`∫_0^1 κ_k = B_k`** for `2 ≤ k ≤ p - 2` (modulo `p`). -/
lemma betaI_kap_eq (hp2 : p ≠ 2) {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 2 ≤ p) :
    betaI (kap p k) = ratMod p (bernoulli k) := by
  rw [ratMod_eq_cast, bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  have key := binom_rec_unique (p := p) (f := fun k => betaI (kap p k))
    (g := fun k => if k = 0 then 0 else ((bernoulli' k : ℚ) : ZMod p)) (by simp [kap_zero]) ?_ (k := k) (by omega)
  · simpa [show k ≠ 0 by omega] using key
  intro n hn hnp
  rw [beta_rec hp2 hn hnp]
  have hb := congrArg (fun q : ℚ => (q : ZMod p)) (sum_bernoulli' n)
  rw [cast_sum_pint _ _ fun k hk => (PInt.natCast _).mul (pint_bernoulli' (by have := mem_range.1 hk; omega))] at hb
  rw [sum_congr rfl fun k hk => cast_mul_pint (PInt.natCast _) (pint_bernoulli' (by have := mem_range.1 hk; omega))]
    at hb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ', bernoulli'_zero] at hb
  rw [sum_range_succ']
  simp only [Nat.add_one_ne_zero, ite_false, ite_true, mul_zero, add_zero, Nat.choose_zero_right,
    Nat.cast_one, Rat.cast_one, mul_one, Rat.cast_natCast] at hb ⊢
  push_cast at hb ⊢
  linear_combination -hb

/-! ### The pair integral `∫ κ_a κ_b dv/(v(1-v)) = (-1)^a B_{a+b-2}` -/

lemma kap_natDegree_le (n : ℕ) : (kap p n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
  have hi' : n < i := by exact_mod_cast hi
  rw [kap_coeff]
  split_ifs
  · rw [y0_pow_coeff_lt hi']; simp
  · rfl

lemma derivative_kap_one : derivative (kap p 1) = 1 := by rw [kap_one, derivative_X]

/-- Integration by parts. -/
lemma betaI_by_parts {P Q : (ZMod p)[X]} (h : (P * Q).natDegree < p) :
    betaI (derivative P * Q) = (P * Q).eval 1 - (P * Q).eval 0 - betaI (P * derivative Q) := by
  rw [← betaI_derivative h, derivative_mul, map_add]
  ring

/-- `F(i, j) = ∫ κ_i κ_j' = (-1)^{j-1} ∫ κ_{i+j-1}` for `i, j ≥ 1`, `i + j < p`. -/
lemma betaI_kap_mul_derivative {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j < p) :
    betaI (kap p i * derivative (kap p j)) = (-1) ^ (j - 1) * betaI (kap p (i + j - 1)) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rcases j with _ | j
    · rw [derivative_kap_one, mul_one]; simp
    · -- `κ_{j+2}' ` against `κ_i`: move one derivative
      have hrec := kap_succ (p := p) (n := j + 1) (by omega) (by omega)
      have hrec' := kap_succ (p := p) (n := i) hi (by omega)
      have h1 : betaI (kap p i * derivative (kap p (j + 1 + 1))) =
          -betaI (kap p (i + 1) * derivative (kap p (j + 1))) := by
        have hdeg : (kap p i * kap p (j + 1 + 1)).natDegree < p :=
          lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add (kap_natDegree_le i) (kap_natDegree_le _))) (by omega)
        have hbp := betaI_by_parts (P := kap p i) (Q := kap p (j + 1 + 1)) hdeg
        rw [eval_mul, eval_mul, kap_eval_zero, kap_eval_one (n := j + 1 + 1) (by omega) (by omega),
          mul_zero, zero_mul, sub_zero, zero_sub] at hbp
        rw [hrec', hrec]
        rw [show X * (1 - X) * derivative (kap p i) * derivative (kap p (j + 1)) =
          derivative (kap p i) * (X * (1 - X) * derivative (kap p (j + 1))) by ring, ← hrec, hbp]
        ring
      rw [h1, ih (i := i + 1) (by omega) (by omega) (by omega)]
      rw [show i + 1 + (j + 1) - 1 = i + (j + 1 + 1) - 1 by omega, show j + 1 + 1 - 1 = (j + 1 - 1) + 1 by omega,
        pow_succ]
      ring

/-- The pair integral: `∫ κ_{a-1}' κ_b = (-1)^a B_{p-3}` for `a, b ≥ 2`, `a + b = p - 1`. -/
lemma betaI_pair (hp2 : p ≠ 2) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b + 1 = p) :
    betaI (derivative (kap p (a - 1)) * kap p b) = (-1) ^ a * ratMod p (bernoulli (p - 3)) := by
  rw [mul_comm, betaI_kap_mul_derivative (by omega) (by omega) (by omega),
    betaI_kap_eq hp2 (k := b + (a - 1) - 1) (by omega) (by omega), show b + (a - 1) - 1 = p - 3 by omega]
  congr 1
  rw [show a = (a - 1 - 1) + 2 by omega, pow_add, neg_one_sq, mul_one, show a - 1 - 1 + 2 - 1 - 1 = a - 1 - 1 by omega]

/-! ### Sums over the triangle `k_1, k_2 ≥ 1`, `k_1 + k_2 < p` -/

lemma sum_range_cast_eq (g : ZMod p → ZMod p) : ∑ i ∈ range p, g (i : ZMod p) = ∑ x : ZMod p, g x := by
  refine sum_nbij' (fun i => (i : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact mem_univ _
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro i hi; exact ZMod.val_cast_of_lt (mem_range.1 hi)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro i _; rfl

lemma sum_Kset_eq (f : ℕ → ℕ → ZMod p) :
    ∑ k ∈ InvAux.Kset p, f k.1 k.2 = ∑ l ∈ range p, ∑ m ∈ range (p - l), if 1 ≤ l ∧ 1 ≤ m then f l m else 0 := by
  rw [InvAux.Kset, sum_filter, sum_product]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  simp only
  rw [← sum_subset (s₁ := range (p - l)) (fun m hm => by simp at hm ⊢; omega) fun m hm hm' => ?_]
  · refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    by_cases h : 1 ≤ l ∧ 1 ≤ m
    · rw [ite_eq_left ⟨h.1, h.2, by omega⟩, ite_eq_left h]
    · rw [ite_eq_right (by tauto), ite_eq_right h]
  · simp only [mem_range] at hm hm'
    rw [ite_eq_right (by omega)]

/-- The power sums over the triangle via Faulhaber. -/
lemma sum_Kset_pow {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hBp : B + 2 ≤ p) :
    ∑ k ∈ InvAux.Kset p, (k.1 : ZMod p) ^ A * (k.2 : ZMod p) ^ B =
      ∑ j ∈ range (B + 1), ((bernoulli j : ℚ) : ZMod p) * ((B + 1).choose j : ZMod p) * (-1) ^ (B + 1 - j) *
        ((B + 1 : ℕ) : ZMod p)⁻¹ * ∑ x : ZMod p, x ^ (A + B + 1 - j) := by
  rw [sum_Kset_eq (fun l m => (l : ZMod p) ^ A * (m : ZMod p) ^ B)]
  have hinner : ∀ l ∈ range p, (∑ m ∈ range (p - l), if 1 ≤ l ∧ 1 ≤ m then (l : ZMod p) ^ A * (m : ZMod p) ^ B
      else 0) = ∑ j ∈ range (B + 1), ((bernoulli j : ℚ) : ZMod p) * ((B + 1).choose j : ZMod p) *
        (-1) ^ (B + 1 - j) * ((B + 1 : ℕ) : ZMod p)⁻¹ * (l : ZMod p) ^ (A + B + 1 - j) := by
    intro l hl
    rw [mem_range] at hl
    have h1 : ∀ m ∈ range (p - l), (if 1 ≤ l ∧ 1 ≤ m then (l : ZMod p) ^ A * (m : ZMod p) ^ B else 0) =
        (l : ZMod p) ^ A * (m : ZMod p) ^ B := by
      intro m _
      split_ifs with h
      · rfl
      · rcases Nat.eq_zero_or_pos l with h0 | h0
        · subst h0; simp [zero_pow (by omega : A ≠ 0)]
        · have : m = 0 := by omega
          subst this; simp [zero_pow (by omega : B ≠ 0)]
    rw [sum_congr rfl h1, ← mul_sum, faulhaber_mod (p - l) B hBp, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hcast : ((p - l : ℕ) : ZMod p) = -(l : ZMod p) := by
      rw [Nat.cast_sub hl.le, ZMod.natCast_self, zero_sub]
    rw [hcast, neg_pow, show A + B + 1 - j = A + (B + 1 - j) by omega, pow_add]
    ring
  rw [sum_congr rfl hinner, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, sum_range_cast_eq (fun x => x ^ (A + B + 1 - j))]

lemma sum_pow_eq (e : ℕ) : ∑ x : ZMod p, x ^ e = if 0 < e ∧ p - 1 ∣ e then -1 else 0 := InvAux.sum_pow' e

/-- Alternating sums of binomials against polynomial values of degree below `q` vanish. -/
lemma alt_binom_poly {q : ℕ} {P : (ZMod p)[X]} (hP : P.natDegree < q) :
    ∑ t ∈ range (q + 1), (-1 : ZMod p) ^ (q - t) * (q.choose t : ZMod p) * P.eval (t : ZMod p) = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (R := ZMod p) hP) 0
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h
  rw [← h]
  refine sum_congr rfl fun t _ => ?_
  rw [zsmul_eq_mul, zero_add, nsmul_eq_mul, mul_one]
  push_cast
  ring

lemma choose_div_eq {B k : ℕ} (hk : k + 1 ≤ B + 1) (hB : B + 1 < p) :
    (((B + 1).choose (k + 1) : ℕ) : ZMod p) * ((B + 1 : ℕ) : ZMod p)⁻¹ =
      (((k + 1)! : ℕ) : ZMod p)⁻¹ * ((B.descFactorial k : ℕ) : ZMod p) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (B + 1) (k + 1)
  rw [Nat.succ_descFactorial_succ] at h1
  have h2 := congrArg (Nat.cast : ℕ → ZMod p) h1
  push_cast at h2
  have f1 := InvAux.factorial_ne_zero (p := p) (n := k + 1) (by omega)
  have f2 := InvAux.natCast_ne_zero (p := p) (n := B + 1) (by omega) hB
  push_cast at f1 f2 ⊢
  field_simp
  linear_combination -h2

/-- The monomial triangle sums vanish: `∑_{k_1 + k_2 < p} s^q (k_1 k_2)^q k_1^i k_2^{e-i} ≡ 0` for `q ≥ 2`,
`e + 2q + 3 = p`, `i ≤ e`. -/
lemma tri_monomial {q i e : ℕ} (hq : 2 ≤ q) (he : e + 2 * q + 3 = p) (hi : i ≤ e) :
    ∑ k ∈ InvAux.Kset p, ((k.1 : ZMod p) + k.2) ^ q * ((k.1 : ZMod p) * k.2) ^ q * (k.1 : ZMod p) ^ i *
      (k.2 : ZMod p) ^ (e - i) = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * q + e - i := ⟨_, rfl⟩
  -- expand `(k_1 + k_2)^q`
  have hexp : ∀ k : ℕ × ℕ, ((k.1 : ZMod p) + k.2) ^ q * ((k.1 : ZMod p) * k.2) ^ q * (k.1 : ZMod p) ^ i *
      (k.2 : ZMod p) ^ (e - i) = ∑ t ∈ range (q + 1), (q.choose t : ZMod p) *
        ((k.1 : ZMod p) ^ (q + i + t) * (k.2 : ZMod p) ^ (N - t)) := by
    intro k
    rw [add_pow, sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    rw [show N - t = (q - t) + q + (e - i) by omega, pow_add, pow_add, pow_add, pow_add, mul_pow]
    ring
  rw [sum_congr rfl fun k _ => hexp k, sum_comm]
  simp_rw [← mul_sum]
  -- evaluate each power sum
  have hσ : ∀ t ∈ range (q + 1), ∑ k ∈ InvAux.Kset p, (k.1 : ZMod p) ^ (q + i + t) *
      (k.2 : ZMod p) ^ (N - t) = -((bernoulli (q - 1) : ℚ) : ZMod p) *
        ((((N - t) + 1).choose (q - 1) : ℕ) : ZMod p) * (((N - t) + 1 : ℕ) : ZMod p)⁻¹ *
          (-1) ^ ((N - t) + 1 - (q - 1)) := by
    intro t ht
    rw [mem_range] at ht
    rw [sum_Kset_pow (by omega) (by omega) (by omega), sum_eq_single (q - 1)]
    · rw [sum_pow_eq, ite_eq_left ⟨by omega, ⟨1, by omega⟩⟩]
      push_cast
      ring
    · intro j hj hjq
      rw [mem_range] at hj
      rw [sum_pow_eq, ite_eq_right]
      · simp
      · rintro ⟨-, c, hc⟩
        rcases c with _ | _ | c
        · omega
        · omega
        · have := Nat.mul_le_mul_left (p - 1) (show 2 ≤ c + 1 + 1 by omega)
          omega
    · intro h; exact absurd (mem_range.2 (by omega)) h
  rw [sum_congr rfl fun t ht => by rw [hσ t ht]]
  -- the alternating binomial sum of a polynomial of degree `q - 2`
  set P : (ZMod p)[X] := C ((((q - 1)! : ℕ) : ZMod p)⁻¹) * (descPochhammer (ZMod p) (q - 2)).comp (C (N : ZMod p) - X)
    with hP
  have hPdeg : P.natDegree < q := by
    have h1 : (C (N : ZMod p) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have h2 : ((descPochhammer (ZMod p) (q - 2)).comp (C (N : ZMod p) - X)).natDegree ≤ q - 2 := by
      rw [natDegree_comp, descPochhammer_natDegree]
      calc (q - 2) * (C (N : ZMod p) - X).natDegree ≤ (q - 2) * 1 := Nat.mul_le_mul_left _ h1
        _ = q - 2 := mul_one _
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _ |>.trans h2) (by omega)
  have hPeval : ∀ t, t ≤ q → P.eval (t : ZMod p) = (((N - t + 1).choose (q - 1) : ℕ) : ZMod p) *
      ((N - t + 1 : ℕ) : ZMod p)⁻¹ := by
    intro t ht
    rw [show q - 1 = (q - 2) + 1 by omega, choose_div_eq (by omega) (by omega)]
    simp only [hP, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
    rw [show (N : ZMod p) - t = ((N - t : ℕ) : ZMod p) by rw [Nat.cast_sub (by omega)],
      descPochhammer_eval_eq_descFactorial, show q - 2 + 1 = q - 1 by omega]
  have halt := alt_binom_poly (p := p) hPdeg
  calc ∑ t ∈ range (q + 1), (q.choose t : ZMod p) * (-((bernoulli (q - 1) : ℚ) : ZMod p) *
        ((((N - t) + 1).choose (q - 1) : ℕ) : ZMod p) * (((N - t) + 1 : ℕ) : ZMod p)⁻¹ *
          (-1) ^ ((N - t) + 1 - (q - 1)))
      = -((bernoulli (q - 1) : ℚ) : ZMod p) * (-1) ^ (N + 2 - 2 * q) *
          ∑ t ∈ range (q + 1), (-1 : ZMod p) ^ (q - t) * (q.choose t : ZMod p) * P.eval (t : ZMod p) := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        rw [mem_range] at ht
        rw [hPeval t (by omega), show N - t + 1 - (q - 1) = (N + 2 - 2 * q) + (q - t) by omega, pow_add]
        ring
    _ = 0 := by rw [halt, mul_zero]

/-- Homogeneous polynomial functions of degree `e` on `𝔽_p^2`. -/
def HomP (F : ZMod p → ZMod p → ZMod p) (e : ℕ) : Prop :=
  ∃ c : ℕ → ZMod p, ∀ l m, F l m = ∑ i ∈ range (e + 1), c i * l ^ i * m ^ (e - i)

/-- The depth `j ≥ 3` triangle sums vanish: `∑ (s k_1 k_2)^q F(k_1, k_2) ≡ 0` for `F` homogeneous of degree
`p - 3 - 2q`, `q ≥ 2`. -/
lemma tri_hom {q e : ℕ} (hq : 2 ≤ q) (he : e + 2 * q + 3 = p) {F : ZMod p → ZMod p → ZMod p} (hF : HomP F e) :
    ∑ k ∈ InvAux.Kset p, ((k.1 : ZMod p) + k.2) ^ q * ((k.1 : ZMod p) * k.2) ^ q * F k.1 k.2 = 0 := by
  obtain ⟨c, hc⟩ := hF
  simp_rw [hc, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  have hr : ∀ k : ℕ × ℕ, ((k.1 : ZMod p) + k.2) ^ q * ((k.1 : ZMod p) * k.2) ^ q *
      (c i * (k.1 : ZMod p) ^ i * (k.2 : ZMod p) ^ (e - i)) = c i * (((k.1 : ZMod p) + k.2) ^ q *
        ((k.1 : ZMod p) * k.2) ^ q * (k.1 : ZMod p) ^ i * (k.2 : ZMod p) ^ (e - i)) := fun k => by ring
  rw [sum_congr rfl fun k _ => hr k, ← mul_sum, tri_monomial hq he (by omega), mul_zero]

lemma choose_pred_cast {k : ℕ} (hk : k ≤ p - 1) : (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.choose_succ_right_eq (p - 1) k
    have h2 := congrArg (Nat.cast : ℕ → ZMod p) h
    push_cast at h2
    rw [ih (by omega), Nat.cast_sub (by omega), Nat.cast_sub hp.out.one_le, ZMod.natCast_self] at h2
    have hne := InvAux.natCast_ne_zero (p := p) (n := k + 1) (by omega) (by omega)
    push_cast at hne
    rw [pow_succ]
    apply mul_right_cancel₀ hne
    linear_combination h2

/-- The depth-two triangle sum: `∑ (s^{p-2} - k_1^{p-2} - k_2^{p-2}) ≡ -3`. -/
lemma tri_pair (hp5 : 5 ≤ p) :
    ∑ k ∈ InvAux.Kset p, (((k.1 : ZMod p) + k.2) ^ (p - 2) - (k.1 : ZMod p) ^ (p - 2) - (k.2 : ZMod p) ^ (p - 2)) =
      -3 := by
  have hexp : ∀ k : ℕ × ℕ, ((k.1 : ZMod p) + k.2) ^ (p - 2) - (k.1 : ZMod p) ^ (p - 2) - (k.2 : ZMod p) ^ (p - 2) =
      ∑ t ∈ Ioo 0 (p - 2), (((p - 2).choose t : ℕ) : ZMod p) * ((k.1 : ZMod p) ^ t * (k.2 : ZMod p) ^ (p - 2 - t)) := by
    intro k
    rw [add_pow, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Nat.Ico_succ_right_eq_insert_Ico (by omega),
      sum_insert (by simp), show Ico (0 + 1) (p - 2) = Ioo 0 (p - 2) by ext; simp; omega]
    simp only [pow_zero, one_mul, mul_one, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
      Nat.sub_self]
    rw [sum_congr rfl fun t _ => by rw [mul_comm]]
    ring
  rw [sum_congr rfl fun k _ => hexp k, sum_comm]
  simp_rw [← mul_sum]
  have hterm : ∀ t ∈ Ioo 0 (p - 2), (((p - 2).choose t : ℕ) : ZMod p) *
      ∑ k ∈ InvAux.Kset p, (k.1 : ZMod p) ^ t * (k.2 : ZMod p) ^ (p - 2 - t) = 1 := by
    intro t ht
    rw [mem_Ioo] at ht
    rw [sum_Kset_pow (by omega) (by omega) (by omega), sum_eq_single 0]
    · rw [sum_pow_eq, ite_eq_left ⟨by omega, ⟨1, by omega⟩⟩, show p - 2 - t + 1 = p - 1 - t by omega, Nat.sub_zero]
      simp only [_root_.bernoulli_zero, Rat.cast_one, Nat.choose_zero_right, Nat.cast_one, one_mul]
      have h1 := Nat.choose_mul_succ_eq (p - 2) t
      rw [show p - 2 + 1 = p - 1 by omega, show p - 1 - t = p - 1 - t from rfl] at h1
      have h2 := congrArg (Nat.cast : ℕ → ZMod p) h1
      rw [Nat.cast_mul, Nat.cast_mul, choose_pred_cast (by omega)] at h2
      have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub hp.out.one_le, ZMod.natCast_self]; ring
      rw [hp1] at h2
      have hune := InvAux.natCast_ne_zero (p := p) (n := p - 1 - t) (by omega) (by omega)
      have heven : Even (p - 1) := by
        obtain ⟨r, hr⟩ := hp.out.eq_two_or_odd'.resolve_left (by omega); exact ⟨r, by omega⟩
      have hs : (-1 : ZMod p) ^ (p - 1 - t) * (-1) ^ t = 1 := by
        rw [← pow_add, show p - 1 - t + t = p - 1 by omega, heven.neg_one_pow]
      have hb : (((p - 2).choose t : ℕ) : ZMod p) = -((-1) ^ t * ((p - 1 - t : ℕ) : ZMod p)) := by
        linear_combination -h2
      rw [hb]
      field_simp
      linear_combination hs
    · intro j hj hj0
      rw [mem_range] at hj
      rw [sum_pow_eq, ite_eq_right]
      · simp
      · rintro ⟨-, c, hc⟩
        rcases c with _ | c
        · omega
        · have := Nat.mul_le_mul_left (p - 1) (show 1 ≤ c + 1 by omega)
          omega
    · intro h; exact absurd (mem_range.2 (by omega)) h
  rw [sum_congr rfl hterm, sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_one,
    show p - 2 - 0 - 1 = p - 3 by omega, Nat.cast_sub (by omega), ZMod.natCast_self]
  push_cast; ring

/-! ### The moment generating series of a row-fixed table -/

lemma coeff_comp_C_mul_X (P : (ZMod p)[X]) (t : ZMod p) (n : ℕ) :
    (P.comp (C t * X)).coeff n = t ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [add_comp, coeff_add, coeff_add, hP, hQ, mul_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

lemma texp_comp (t : ZMod p) : (InvAux.texp (X : (ZMod p)[X])).comp (C t * X) = InvAux.texp (C t * X) := by
  simp only [InvAux.texp, comp, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]

/-- `v` as a constant series. -/
noncomputable abbrev vS : SR p := C (X : (ZMod p)[X])

/-- `E(tz)`. -/
noncomputable def Et (t : ZMod p) : SR p := texpS (C (C t) * X)

lemma Et_eq (t : ZMod p) : Et t = embS (InvAux.texp (C t * X)) := by
  simp [Et, embS_texp]

lemma Et_sub_one (t : ZMod p) : Et t - 1 = embS ((y0 p).comp (C t * X)) := by
  rw [Et_eq, y0, sub_comp, one_comp, texp_comp, map_sub, map_one]

lemma X_dvd_Et_sub_one (t : ZMod p) : (X : SR p) ∣ Et t - 1 := by
  rw [Et]; exact X_dvd_texpS_sub_one (dvd_mul_left X _)

lemma coeff_Et {t : ZMod p} {n : ℕ} (hn : n < p) : (Et t).coeff n = C ((n ! : ZMod p)⁻¹ * t ^ n) := by
  rw [Et_eq, show embS (InvAux.texp (C t * X)) = Polynomial.map C (InvAux.texp (C t * X)) from rfl, coeff_map,
    InvAux.coeff_texp_C_mul_X t hn]

lemma qS_Et_mul (x y : ZMod p) : qS (Et x) * qS (Et y) = qS (Et (x + y)) := by
  rw [← map_mul, Et, Et, Et, ← texpS_add (dvd_mul_left X _) (dvd_mul_left X _), ← add_mul, ← C_add, ← C_add]

lemma qS_Et_pow (t : ZMod p) (a : ℕ) : qS (Et t) ^ a = qS (Et ((a : ZMod p) * t)) := by
  rw [Et, ← texpS_nsmul (dvd_mul_left X _), Et, nsmul_eq_mul, ← mul_assoc, show (a : SR p) = C (C (a : ZMod p)) by simp,
    ← C_mul, ← C_mul]

/-- `A(tz) = 1 - v + v E(tz)`, the moment generating series of `t` times a Bernoulli variable. -/
noncomputable def AS (t : ZMod p) : SR p := 1 + vS * (Et t - 1)

/-- `L(tz) = log A(tz)` (truncated). -/
noncomputable def Lt (t : ZMod p) : SR p := tlogS (vS * (Et t - 1))

lemma X_dvd_Lt (t : ZMod p) : (X : SR p) ∣ Lt t := X_dvd_tlogS (dvd_mul_of_dvd_right (X_dvd_Et_sub_one t) _)

lemma qS_AS (hp2 : p ≠ 2) (t : ZMod p) : qS (AS t) = qS (texpS (Lt t)) := by
  rw [Lt, texpS_tlogS hp2 (dvd_mul_of_dvd_right (X_dvd_Et_sub_one t) _), AS]

lemma coeff_Lt (t : ZMod p) {n : ℕ} (hn : n < p) :
    (Lt t).coeff n = C (t ^ n * (n ! : ZMod p)⁻¹) * kap p n := by
  rw [Lt, tlogS, finsetSum_coeff, kap, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e1 : (C (C ((-1) ^ (j + 1) * (j : ZMod p)⁻¹)) * (vS * (Et t - 1)) ^ j : SR p) =
      C (C (cL p j) * X ^ j) * embS ((y0 p ^ j).comp (C t * X)) := by
    rw [mul_pow, Et_sub_one, ← (map_pow embS _ j), ← pow_comp]
    simp only [cL, map_mul, map_pow, map_neg, map_one, vS]
    ring
  rw [e1, coeff_C_mul, show embS ((y0 p ^ j).comp (C t * X)) = Polynomial.map C ((y0 p ^ j).comp (C t * X)) from rfl,
    coeff_map, coeff_comp_C_mul_X]
  have hf := InvAux.factorial_ne_zero (p := p) hn
  calc C (cL p j) * X ^ j * C (t ^ n * ((y0 p) ^ j).coeff n)
      = C (cL p j * (t ^ n * ((y0 p) ^ j).coeff n)) * X ^ j := by simp only [map_mul, map_pow]; ring
    _ = C (t ^ n * (n ! : ZMod p)⁻¹ * ((n ! : ZMod p) * cL p j * ((y0 p) ^ j).coeff n)) * X ^ j := by
        congr 2
        field_simp
    _ = C (t ^ n * (n ! : ZMod p)⁻¹) * (C ((n ! : ZMod p) * cL p j * ((y0 p) ^ j).coeff n) * X ^ j) := by
        rw [C_mul]; ring

lemma qS_AS_eq (t : ZMod p) : qS (AS t) = (1 - qS vS) + qS vS * qS (Et t) := by
  rw [AS, map_add, map_one, map_mul, map_sub, map_one]; ring

/-- The binomial expansion of `A(mz)^l A(-lz)^m`: the moment generating series of `Δ = m a - l c`. -/
lemma qS_moment (l m : ℕ) :
    qS (AS (m : ZMod p)) ^ l * qS (AS (-(l : ZMod p))) ^ m =
      qS (∑ a ∈ range (l + 1), ∑ c ∈ range (m + 1),
        C (C ((l.choose a * m.choose c : ℕ) : ZMod p) * X ^ (a + c) * (1 - X) ^ (l - a + (m - c))) *
          Et ((a : ZMod p) * (m : ZMod p) - (c : ZMod p) * (l : ZMod p))) := by
  have hA : ∀ t : ZMod p, AS t = vS * Et t + (1 - vS) := fun t => by rw [AS]; ring
  rw [← map_pow, ← map_pow, ← map_mul, hA, hA, add_pow, add_pow, sum_mul_sum]
  simp only [map_sum]
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun c _ => ?_
  have e : (vS * Et (m : ZMod p)) ^ a * (1 - vS) ^ (l - a) * (l.choose a : SR p) *
      ((vS * Et (-(l : ZMod p))) ^ c * (1 - vS) ^ (m - c) * (m.choose c : SR p)) =
      C (C ((l.choose a * m.choose c : ℕ) : ZMod p) * X ^ (a + c) * (1 - X) ^ (l - a + (m - c))) *
        (Et (m : ZMod p) ^ a * Et (-(l : ZMod p)) ^ c) := by
    simp only [map_mul, map_pow, map_sub, map_one, map_natCast, vS, Nat.cast_mul]
    ring
  rw [e, map_mul qS, map_mul qS, map_mul qS, map_pow qS, map_pow qS, qS_Et_pow, qS_Et_pow, qS_Et_mul]
  congr 3
  ring

/-- The cumulant form: `A(mz)^l A(-lz)^m = E(l L(mz) + m L(-lz))` modulo `z^p`. -/
lemma qS_moment_exp (hp2 : p ≠ 2) (l m : ℕ) :
    qS (AS (m : ZMod p)) ^ l * qS (AS (-(l : ZMod p))) ^ m =
      qS (texpS (l • Lt (m : ZMod p) + m • Lt (-(l : ZMod p)))) := by
  have h1 : (X : SR p) ∣ l • Lt (m : ZMod p) := by rw [nsmul_eq_mul]; exact dvd_mul_of_dvd_right (X_dvd_Lt _) _
  have h2 : (X : SR p) ∣ m • Lt (-(l : ZMod p)) := by rw [nsmul_eq_mul]; exact dvd_mul_of_dvd_right (X_dvd_Lt _) _
  rw [texpS_add h1 h2, map_mul, texpS_nsmul (X_dvd_Lt _), texpS_nsmul (X_dvd_Lt _), qS_AS hp2, qS_AS hp2]

/-- `g_n(x, y) = (y^{n-1} - (-x)^{n-1})/(x + y)`, homogeneous of degree `n - 2`. -/
def gfun (n : ℕ) (x y : ZMod p) : ZMod p := ∑ i ∈ range (n - 1), (-x) ^ i * y ^ (n - 1 - 1 - i)

lemma gfun_rel {n : ℕ} (hn : 1 ≤ n) (x y : ZMod p) : x * y ^ n + y * (-x) ^ n = (x + y) * x * y * gfun n x y := by
  have h := Commute.geom_sum₂_mul (Commute.all (-x) y) (n - 1)
  rw [gfun]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [show (x + y) * x * y * ∑ i ∈ range k, (-x) ^ i * y ^ (k - 1 - i) =
    -(x * y) * ((∑ i ∈ range k, (-x) ^ i * y ^ (k - 1 - i)) * (-x - y)) by ring, h]
  ring

/-- The series `G = ∑_n g_n(x, y) κ_n z^n/n!`, with `x L(yz) + y L(-xz) = (x + y) x y G`. -/
noncomputable def Gser (x y : ZMod p) : SR p :=
  ∑ n ∈ range p, C (C (gfun n x y * (n ! : ZMod p)⁻¹) * kap p n) * X ^ n

/-- `Ĝ = G/(v(1-v))`: the same series with `κ_{n-1}'` in place of `κ_n`. -/
noncomputable def Ghat (x y : ZMod p) : SR p :=
  ∑ n ∈ range p, C (C (gfun n x y * (n ! : ZMod p)⁻¹) * derivative (kap p (n - 1))) * X ^ n

lemma coeff_Gser (x y : ZMod p) (n : ℕ) :
    (Gser x y).coeff n = if n < p then C (gfun n x y * (n ! : ZMod p)⁻¹) * kap p n else 0 := by
  rw [Gser, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

lemma coeff_Ghat (x y : ZMod p) (n : ℕ) :
    (Ghat x y).coeff n = if n < p then C (gfun n x y * (n ! : ZMod p)⁻¹) * derivative (kap p (n - 1)) else 0 := by
  rw [Ghat, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

lemma Gser_eq (x y : ZMod p) : Gser x y = C (X * (1 - X)) * Ghat x y := by
  ext1 n
  rw [coeff_C_mul, coeff_Gser, coeff_Ghat]
  split_ifs with hn
  · rcases Nat.lt_or_ge n 2 with h2 | h2
    · have : gfun n x y = 0 := by
        rw [gfun, show n - 1 = 0 by omega, range_zero, sum_empty]
      rw [this]; simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [kap_succ (by omega) hn, Nat.add_sub_cancel]
      ring
  · simp

lemma qS_Lt_comb (l m : ℕ) :
    qS ((l • Lt (m : ZMod p) + m • Lt (-(l : ZMod p)) : SR p)) =
      qS (C (C (((l : ZMod p) + m) * l * m)) * Gser (l : ZMod p) (m : ZMod p)) := by
  rw [qS_eq_iff, X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub, coeff_add, nsmul_eq_mul, nsmul_eq_mul, show ((l : SR p)) = C (C (l : ZMod p)) by simp,
    show ((m : SR p)) = C (C (m : ZMod p)) by simp, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_Lt _ hn,
    coeff_Lt _ hn, coeff_Gser, ite_eq_left hn, sub_eq_zero]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [show kap p 0 = 0 from kap_zero]; simp
  · have hrel := gfun_rel (p := p) h0 (l : ZMod p) (m : ZMod p)
    simp only [← C_mul, ← mul_assoc]
    rw [← add_mul]
    congr 2
    rw [← C_add]
    congr 1
    rw [show (l : ZMod p) * m ^ n * (n ! : ZMod p)⁻¹ + m * (-(l : ZMod p)) ^ n * (n ! : ZMod p)⁻¹ =
      ((l : ZMod p) * m ^ n + m * (-(l : ZMod p)) ^ n) * (n ! : ZMod p)⁻¹ by ring, hrel]

lemma coeff_eq_of_qS_eq {f g : SR p} (h : qS f = qS g) {n : ℕ} (hn : n < p) : f.coeff n = g.coeff n := by
  rw [qS_eq_iff, X_pow_dvd_iff] at h
  have := h n hn
  rwa [coeff_sub, sub_eq_zero] at this

lemma coeff_texpS_C_mul (c : ZMod p) (G : SR p) (n : ℕ) :
    (texpS (C (C c) * G)).coeff n = ∑ j ∈ range p, C ((j ! : ZMod p)⁻¹ * c ^ j) * (G ^ j).coeff n := by
  rw [texpS, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← mul_assoc, ← C_mul, ← C_mul, coeff_C_mul]

/-- The moment identity in `𝔽_p[v]` (coefficient of `z^{p-1}`):
`∑_{a,c} binom(l,a) binom(m,c) v^{a+c} (1-v)^{s-a-c} Δ^{p-1}/(p-1)! = ∑_j (slm)^j/j! [z^{p-1}] G^j`. -/
lemma moment_poly (hp2 : p ≠ 2) (l m : ℕ) :
    ∑ a ∈ range (l + 1), ∑ c ∈ range (m + 1),
      C (((l.choose a * m.choose c : ℕ) : ZMod p) * ((((p - 1)! : ℕ) : ZMod p))⁻¹ *
        ((a : ZMod p) * m - c * l) ^ (p - 1)) * X ^ (a + c) * (1 - X) ^ (l - a + (m - c)) =
      ∑ j ∈ range p, C ((j ! : ZMod p)⁻¹ * (((l : ZMod p) + m) * l * m) ^ j) *
        ((Gser (l : ZMod p) (m : ZMod p)) ^ j).coeff (p - 1) := by
  have hp1 : p - 1 < p := Nat.sub_lt hp.out.pos one_pos
  have h := (qS_moment (p := p) l m).symm.trans
    ((qS_moment_exp hp2 l m).trans (texpS_congr (qS_Lt_comb l m)))
  have hc := coeff_eq_of_qS_eq h hp1
  rw [coeff_texpS_C_mul] at hc
  rw [← hc, finsetSum_coeff]
  refine sum_congr rfl fun a _ => ?_
  rw [finsetSum_coeff]
  refine sum_congr rfl fun c _ => ?_
  rw [coeff_C_mul, coeff_Et hp1]
  simp only [map_mul, map_pow, map_natCast]
  ring

/-- The divided moment polynomial `D_{l,m}(v) = ∑_{0 < a + c < s} binom(l,a) binom(m,c) Δ^{p-1}
v^{a+c-1} (1-v)^{s-a-c-1}` (so `v(1-v) D` is the moment of `Δ^{p-1}`). -/
noncomputable def Dpoly (p : ℕ) [Fact p.Prime] (l m : ℕ) : (ZMod p)[X] :=
  ∑ a ∈ range (l + 1), ∑ c ∈ range (m + 1),
    if 1 ≤ a + c ∧ a + c < l + m then
      C (((l.choose a * m.choose c : ℕ) : ZMod p) * ((a : ZMod p) * m - c * l) ^ (p - 1)) *
        X ^ (a + c - 1) * (1 - X) ^ (l + m - a - c - 1)
    else 0

lemma X_mul_one_sub_X_ne_zero : (X * (1 - X) : (ZMod p)[X]) ≠ 0 := by
  refine mul_ne_zero X_ne_zero fun h => ?_
  have := congrArg (eval 0) h
  simp at this

/-- The depth expansion of the divided moment: `D/(p-1)! = ∑_{j ≥ 1} (slm)^j/j! [z^{p-1}] Ĝ G^{j-1}`. -/
lemma Dpoly_eq (hp2 : p ≠ 2) (l m : ℕ) :
    C ((((p - 1)! : ℕ) : ZMod p)⁻¹) * Dpoly p l m =
      ∑ j ∈ Ico 1 p, C ((j ! : ZMod p)⁻¹ * (((l : ZMod p) + m) * l * m) ^ j) *
        (Ghat (l : ZMod p) (m : ZMod p) * (Gser (l : ZMod p) (m : ZMod p)) ^ (j - 1)).coeff (p - 1) := by
  apply mul_left_cancel₀ (X_mul_one_sub_X_ne_zero (p := p))
  have hm := moment_poly (p := p) hp2 l m
  -- the right-hand side
  have hR : (X * (1 - X) : (ZMod p)[X]) * ∑ j ∈ Ico 1 p, C ((j ! : ZMod p)⁻¹ * (((l : ZMod p) + m) * l * m) ^ j) *
      (Ghat (l : ZMod p) (m : ZMod p) * (Gser (l : ZMod p) (m : ZMod p)) ^ (j - 1)).coeff (p - 1) =
      ∑ j ∈ range p, C ((j ! : ZMod p)⁻¹ * (((l : ZMod p) + m) * l * m) ^ j) *
        ((Gser (l : ZMod p) (m : ZMod p)) ^ j).coeff (p - 1) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.out.pos, pow_zero, pow_zero, coeff_one,
      ite_eq_right (by have := hp.out.two_le; omega), mul_zero, zero_add, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [show (Gser (l : ZMod p) (m : ZMod p)) ^ j = C (X * (1 - X)) * (Ghat (l : ZMod p) (m : ZMod p) *
      (Gser (l : ZMod p) (m : ZMod p)) ^ (j - 1)) by
        rw [← mul_assoc, ← Gser_eq, ← pow_succ', Nat.sub_add_cancel hj.1], coeff_C_mul]
    ring
  rw [hR, ← hm, Dpoly, mul_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hc
  split_ifs with h
  · obtain ⟨r, hr⟩ : ∃ r, a + c = r + 1 := ⟨a + c - 1, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, l - a + (m - c) = t + 1 := ⟨l + m - a - c - 1, by omega⟩
    rw [show a + c - 1 = r by omega, show l + m - a - c - 1 = t by omega, hr, ht]
    simp only [map_mul]
    ring
  · -- the boundary tables have `Δ = 0`
    have hΔ : (a : ZMod p) * m - c * l = 0 := by
      rcases Nat.lt_or_ge (a + c) 1 with h1 | h1
      · have : a = 0 := by omega
        have : c = 0 := by omega
        subst a; subst c; simp
      · have : a = l := by omega
        have : c = m := by omega
        subst a; subst c; ring
    rw [hΔ, zero_pow (by have := hp.out.two_le; omega)]
    simp

/-! ### Depths one and two -/

lemma betaI_C_mul (a : ZMod p) (P : (ZMod p)[X]) : betaI (C a * P) = a * betaI P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Depth one vanishes: `∫ κ_{p-2}' = 0`. -/
lemma depth_one (hp5 : 5 ≤ p) (x y : ZMod p) :
    betaI ((Ghat x y * Gser x y ^ (1 - 1)).coeff (p - 1)) = 0 := by
  rw [Nat.sub_self, pow_zero, mul_one, coeff_Ghat, ite_eq_left (by omega), betaI_C_mul,
    betaI_derivative (lt_of_le_of_lt (kap_natDegree_le _) (by omega)),
    kap_eval_one (by omega) (by omega), kap_eval_zero, sub_zero, mul_zero]

/-- `∑_{a=0}^{k} (-1)^a binom(k,a) c_a c_{k-a} = 2 x y (x+y)^k` for even `k`, `c_n = x y^n + y (-x)^n`. -/
lemma pair_binom_sum {k : ℕ} (hk : Even k) (hk1 : 1 ≤ k) (x y : ZMod p) :
    ∑ a ∈ range (k + 1), (-1) ^ a * (k.choose a : ZMod p) * ((x * y ^ a + y * (-x) ^ a) *
      (x * y ^ (k - a) + y * (-x) ^ (k - a))) = 2 * x * y * (x + y) ^ k := by
  have h1 : ∑ a ∈ range (k + 1), (-1 : ZMod p) ^ a * (k.choose a : ZMod p) = if k = 0 then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) (Int.alternating_sum_range_choose (n := k))
    push_cast at this
    rw [this]
  have h2 : ∑ a ∈ range (k + 1), (-1 : ZMod p) ^ a * (k.choose a : ZMod p) * (y ^ a * (-x) ^ (k - a)) =
      (x + y) ^ k := by
    rw [show (x + y) ^ k = (-y + (-x)) ^ k by rw [show -y + -x = -(x + y) by ring, neg_pow, hk.neg_one_pow, one_mul],
      add_pow]
    refine sum_congr rfl fun a _ => ?_
    rw [neg_pow y]; ring
  have h3 : ∑ a ∈ range (k + 1), (-1 : ZMod p) ^ a * (k.choose a : ZMod p) * ((-x) ^ a * y ^ (k - a)) =
      (x + y) ^ k := by
    rw [add_pow]
    refine sum_congr rfl fun a _ => ?_
    have hsq : ((-1 : ZMod p) ^ a) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [neg_pow x]
    linear_combination ((k.choose a : ZMod p) * x ^ a * y ^ (k - a)) * hsq
  have hexp : ∀ a ∈ range (k + 1), (-1 : ZMod p) ^ a * (k.choose a : ZMod p) * ((x * y ^ a + y * (-x) ^ a) *
      (x * y ^ (k - a) + y * (-x) ^ (k - a))) =
      x ^ 2 * y ^ k * ((-1) ^ a * (k.choose a : ZMod p)) +
      x * y * ((-1) ^ a * (k.choose a : ZMod p) * (y ^ a * (-x) ^ (k - a))) +
      x * y * ((-1) ^ a * (k.choose a : ZMod p) * ((-x) ^ a * y ^ (k - a))) +
      y ^ 2 * x ^ k * ((-1) ^ a * (k.choose a : ZMod p)) := by
    intro a ha
    rw [mem_range] at ha
    have e1 : y ^ a * y ^ (k - a) = y ^ k := by rw [← pow_add]; congr 1; omega
    have e2 : (-x) ^ a * (-x) ^ (k - a) = x ^ k := by
      rw [← pow_add, show a + (k - a) = k by omega, neg_pow, hk.neg_one_pow, one_mul]
    linear_combination (-1 : ZMod p) ^ a * (k.choose a : ZMod p) * (x ^ 2 * e1 + y ^ 2 * e2)
  rw [sum_congr rfl hexp, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum, h1, h2, h3]
  rw [ite_eq_right (by omega)]; ring

/-- The pair identity: `(x+y) x y ∑_a (-1)^a binom(k,a) g_a g_{k-a} = 2 ((x+y)^{k-1} - x^{k-1} - y^{k-1})`. -/
lemma pair_g_sum {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (x y : ZMod p) (hxy : (x + y) * x * y ≠ 0) :
    (x + y) * x * y * ∑ a ∈ range (k + 1), (-1) ^ a * (k.choose a : ZMod p) * (gfun a x y * gfun (k - a) x y) =
      2 * ((x + y) ^ (k - 1) - x ^ (k - 1) - y ^ (k - 1)) := by
  apply mul_left_cancel₀ hxy
  have hfull := pair_binom_sum (p := p) hk (by omega) x y
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hg0 : gfun 0 x y = 0 := by simp [gfun]
  set c : ℕ → ZMod p := fun n => x * y ^ n + y * (-x) ^ n with hcdef
  have hc : ∀ n, 1 ≤ n → c n = (x + y) * x * y * gfun n x y := fun n hn => gfun_rel hn x y
  -- peel off `a = 0` and `a = k`
  rw [sum_range_succ, sum_range_succ'] at hfull
  rw [mul_sum, mul_sum, sum_range_succ, sum_range_succ', Nat.sub_self, Nat.sub_zero, hg0]
  simp only [mul_zero, zero_mul, add_zero]
  have hmid : ∑ i ∈ range (k' + 1), (x + y) * x * y * ((x + y) * x * y * ((-1) ^ (i + 1) *
      (((k' + 2).choose (i + 1) : ℕ) : ZMod p) * (gfun (i + 1) x y * gfun (k' + 2 - (i + 1)) x y))) =
      ∑ i ∈ range (k' + 1), (-1) ^ (i + 1) * (((k' + 2).choose (i + 1) : ℕ) : ZMod p) *
        (c (i + 1) * c (k' + 2 - (i + 1))) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [hc (i + 1) (by omega), hc (k' + 2 - (i + 1)) (by omega)]
    ring
  rw [hmid]
  have hev : Even (k' + 2) := hk
  have hxk : (-x) ^ (k' + 2) = x ^ (k' + 2) := by rw [neg_pow, hev.neg_one_pow, one_mul]
  have h2 : (k' + 2).choose (k' + 2) = 1 := Nat.choose_self _
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, h2,
    hev.neg_one_pow] at hfull
  rw [hxk] at hfull
  rw [show (k' + 2 - 1) = k' + 1 by omega]
  have e : ∑ i ∈ range (k' + 1), (-1 : ZMod p) ^ (i + 1) * (((k' + 2).choose (i + 1) : ℕ) : ZMod p) *
      (c (i + 1) * c (k' + 2 - (i + 1))) = ∑ x_1 ∈ range (k' + 1), (-1) ^ (x_1 + 1) *
        (((k' + 2).choose (x_1 + 1) : ℕ) : ZMod p) * ((x * y ^ (x_1 + 1) + y * (-x) ^ (x_1 + 1)) *
          (x * y ^ (k' + 2 - (x_1 + 1)) + y * (-x) ^ (k' + 2 - (x_1 + 1)))) := rfl
  rw [e]
  linear_combination hfull

lemma gfun_of_le_one {a : ℕ} (ha : a ≤ 1) (x y : ZMod p) : gfun a x y = 0 := by
  simp [gfun, show a - 1 = 0 by omega]

/-- Depth two: `(x+y) x y ∫ [z^{p-1}] Ĝ G = (2/(p-1)!) B_{p-3} ((x+y)^{p-2} - x^{p-2} - y^{p-2})`. -/
lemma depth_two (hp5 : 5 ≤ p) (x y : ZMod p) (hxy : (x + y) * x * y ≠ 0) :
    (x + y) * x * y * betaI ((Ghat x y * Gser x y ^ (2 - 1)).coeff (p - 1)) =
      2 * ((((p - 1)! : ℕ) : ZMod p))⁻¹ * ratMod p (bernoulli (p - 3)) *
        ((x + y) ^ (p - 2) - x ^ (p - 2) - y ^ (p - 2)) := by
  have hp2 : p ≠ 2 := by omega
  rw [show 2 - 1 = 1 from rfl, pow_one, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (p - 1).succ = p by omega, map_sum]
  have hterm : ∀ a ∈ range p, betaI ((Ghat x y).coeff a * (Gser x y).coeff (p - 1 - a)) =
      ratMod p (bernoulli (p - 3)) * ((((p - 1)! : ℕ) : ZMod p))⁻¹ *
        ((-1) ^ a * ((p - 1).choose a : ZMod p) * (gfun a x y * gfun (p - 1 - a) x y)) := by
    intro a ha
    rw [mem_range] at ha
    rw [coeff_Ghat, coeff_Gser, ite_eq_left ha, ite_eq_left (by omega),
      show C (gfun a x y * (a ! : ZMod p)⁻¹) * derivative (kap p (a - 1)) *
        (C (gfun (p - 1 - a) x y * ((p - 1 - a)! : ZMod p)⁻¹) * kap p (p - 1 - a)) =
        C (gfun a x y * (a ! : ZMod p)⁻¹ * (gfun (p - 1 - a) x y * ((p - 1 - a)! : ZMod p)⁻¹)) *
          (derivative (kap p (a - 1)) * kap p (p - 1 - a)) by simp only [map_mul]; ring, betaI_C_mul]
    have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial (show a ≤ p - 1 by omega))
    push_cast at hc
    have f1 := InvAux.factorial_ne_zero (p := p) (n := a) ha
    have f2 := InvAux.factorial_ne_zero (p := p) (n := p - 1 - a) (by omega)
    have f3 := InvAux.factorial_ne_zero (p := p) (n := p - 1) (by omega)
    have hch : (((p - 1).choose a : ℕ) : ZMod p) ≠ 0 := by
      intro h0; rw [h0, zero_mul, zero_mul] at hc; exact f3 hc.symm
    by_cases hab : 2 ≤ a ∧ 2 ≤ p - 1 - a
    · rw [betaI_pair hp2 hab.1 hab.2 (by omega), ← hc]
      field_simp
    · have hz : gfun a x y * gfun (p - 1 - a) x y = 0 := by
        rcases not_and_or.1 hab with h | h
        · rw [gfun_of_le_one (a := a) (by omega), zero_mul]
        · rw [gfun_of_le_one (a := p - 1 - a) (by omega), mul_zero]
      rw [show gfun a x y * (a ! : ZMod p)⁻¹ * (gfun (p - 1 - a) x y * ((p - 1 - a)! : ZMod p)⁻¹) =
        (gfun a x y * gfun (p - 1 - a) x y) * ((a ! : ZMod p)⁻¹ * ((p - 1 - a)! : ZMod p)⁻¹) by ring, hz]
      simp
  rw [sum_congr rfl hterm, ← mul_sum]
  have hev : Even (p - 1) := by
    obtain ⟨r, hr⟩ := hp.out.eq_two_or_odd'.resolve_left hp2; exact ⟨r, by omega⟩
  have hpair := pair_g_sum (p := p) hev (by omega) x y hxy
  rw [show p - 1 + 1 = p by omega, show p - 1 - 1 = p - 2 by omega] at hpair
  rw [show (x + y) * x * y * (ratMod p (bernoulli (p - 3)) * ((((p - 1)! : ℕ) : ZMod p))⁻¹ *
      ∑ i ∈ range p, (-1) ^ i * (((p - 1).choose i : ℕ) : ZMod p) * (gfun i x y * gfun (p - 1 - i) x y)) =
      ratMod p (bernoulli (p - 3)) * ((((p - 1)! : ℕ) : ZMod p))⁻¹ * ((x + y) * x * y *
      ∑ i ∈ range p, (-1) ^ i * (((p - 1).choose i : ℕ) : ZMod p) * (gfun i x y * gfun (p - 1 - i) x y)) by ring,
    hpair]
  ring

/-! ### Homogeneity of the deep terms -/

/-- `f(x, y) = ∑_{i ≤ e} x^i y^{e-i} c_i` with coefficients `c_i ∈ 𝔽_p[v]`. -/
def HomR (f : ZMod p → ZMod p → (ZMod p)[X]) (e : ℕ) : Prop :=
  ∃ c : ℕ → (ZMod p)[X], ∀ x y, f x y = ∑ i ∈ range (e + 1), C (x ^ i * y ^ (e - i)) * c i

lemma HomR.zero (e : ℕ) : HomR (p := p) (fun _ _ => 0) e := ⟨fun _ => 0, fun _ _ => by simp⟩

lemma HomR.add {f g : ZMod p → ZMod p → (ZMod p)[X]} {e : ℕ} (hf : HomR f e) (hg : HomR g e) :
    HomR (fun x y => f x y + g x y) e := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨fun i => c i + d i, fun x y => by beta_reduce; rw [hc, hd, ← sum_add_distrib]; simp only [mul_add]⟩

lemma HomR.sum {ι : Type*} (s : Finset ι) {f : ι → ZMod p → ZMod p → (ZMod p)[X]} {e : ℕ}
    (h : ∀ i ∈ s, HomR (f i) e) : HomR (fun x y => ∑ i ∈ s, f i x y) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HomR.zero (p := p) e
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma HomR.mul {f g : ZMod p → ZMod p → (ZMod p)[X]} {e e' : ℕ} (hf : HomR f e) (hg : HomR g e') :
    HomR (fun x y => f x y * g x y) (e + e') := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨fun k => ∑ i ∈ range (e + 1), ∑ j ∈ range (e' + 1), if i + j = k then c i * d j else 0, fun x y => ?_⟩
  beta_reduce
  rw [hc, hd, sum_mul_sum]
  symm
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [sum_ite_eq (range (e + e' + 1)) (i + j), ite_eq_left (mem_range.2 (by omega)),
    show e + e' - (i + j) = (e - i) + (e' - j) by omega, pow_add, pow_add]
  simp only [map_mul]
  ring

lemma HomR.C_mul {f : ZMod p → ZMod p → (ZMod p)[X]} {e : ℕ} (hf : HomR f e) (P : (ZMod p)[X]) :
    HomR (fun x y => P * f x y) e := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun i => P * c i, fun x y => by beta_reduce; rw [hc, mul_sum]; refine sum_congr rfl fun i _ => by ring⟩

lemma HomR.congr_deg {f : ZMod p → ZMod p → (ZMod p)[X]} {e e' : ℕ} (hf : HomR f e) (h : e = e') : HomR f e' :=
  h ▸ hf

lemma HomR.integrate {f : ZMod p → ZMod p → (ZMod p)[X]} {e : ℕ} (hf : HomR f e) :
    HomP (fun x y => betaI (f x y)) e := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun i => betaI (c i), fun x y => ?_⟩
  beta_reduce
  rw [hc, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [betaI_C_mul]
  ring

/-- Graded series: the `z^n` coefficient vanishes for `n < d` and is homogeneous of degree `n - d` in `(x, y)`. -/
def GS (F : ZMod p → ZMod p → SR p) (d : ℕ) : Prop :=
  ∀ n, (n < d → ∀ x y, (F x y).coeff n = 0) ∧ HomR (fun x y => (F x y).coeff n) (n - d)

lemma GS.one : GS (p := p) (fun _ _ => 1) 0 := by
  intro n
  refine ⟨fun h => absurd h (Nat.not_lt_zero n), ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact ⟨fun _ => 1, fun x y => by simp⟩
  · simpa [coeff_one, show n ≠ 0 by omega] using HomR.zero (p := p) (n - 0)

lemma GS.mul {F F' : ZMod p → ZMod p → SR p} {d d' : ℕ} (hF : GS F d) (hF' : GS F' d') :
    GS (fun x y => F x y * F' x y) (d + d') := by
  intro n
  constructor
  · intro hn x y
    rw [coeff_mul]
    refine sum_eq_zero fun ab hab => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : ab.1 < d
    · rw [(hF ab.1).1 ha x y, zero_mul]
    · rw [(hF' ab.2).1 (by omega) x y, mul_zero]
  · simp only [coeff_mul]
    refine HomR.sum _ fun ab hab => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : ab.1 < d
    · have : (fun x y => (F x y).coeff ab.1 * (F' x y).coeff ab.2) = fun _ _ => 0 := by
        funext x y; rw [(hF ab.1).1 ha x y, zero_mul]
      rw [this]; exact HomR.zero _
    · by_cases hb : ab.2 < d'
      · have : (fun x y => (F x y).coeff ab.1 * (F' x y).coeff ab.2) = fun _ _ => 0 := by
          funext x y; rw [(hF' ab.2).1 hb x y, mul_zero]
        rw [this]; exact HomR.zero _
      · exact ((hF ab.1).2.mul (hF' ab.2).2).congr_deg (by omega)

lemma GS.pow {F : ZMod p → ZMod p → SR p} {d : ℕ} (hF : GS F d) (j : ℕ) :
    GS (fun x y => F x y ^ j) (j * d) := by
  induction j with
  | zero => simpa using GS.one (p := p)
  | succ j ih =>
    have := ih.mul hF
    simp only [← pow_succ] at this
    rwa [show j * d + d = (j + 1) * d by ring] at this

lemma HomR_gfun_mul (n : ℕ) (P : (ZMod p)[X]) :
    HomR (fun x y => C (gfun n x y * (n ! : ZMod p)⁻¹) * P) (n - 2) := by
  refine ⟨fun i => if i < n - 1 then C ((-1) ^ i * (n ! : ZMod p)⁻¹) * P else 0, fun x y => ?_⟩
  beta_reduce
  rw [gfun, sum_mul, map_sum, sum_mul]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · rw [show n - 1 = 0 by omega, range_zero, sum_empty]
    symm
    refine sum_eq_zero fun i _ => ?_
    rw [ite_eq_right (by omega), mul_zero]
  · rw [show n - 2 + 1 = n - 1 by omega]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [ite_eq_left hi, show n - 1 - 1 - i = n - 2 - i by omega, neg_pow]
    simp only [map_mul, map_pow]
    ring

lemma GS_Gser : GS (p := p) Gser 2 := by
  intro n
  constructor
  · intro hn x y
    rw [coeff_Gser]
    split_ifs
    · rw [gfun_of_le_one (by omega)]; simp
    · rfl
  · by_cases hn : n < p
    · simp only [coeff_Gser, ite_eq_left hn]
      exact HomR_gfun_mul n (kap p n)
    · simp only [coeff_Gser, ite_eq_right hn]
      exact HomR.zero _

lemma GS_Ghat : GS (p := p) Ghat 2 := by
  intro n
  constructor
  · intro hn x y
    rw [coeff_Ghat]
    split_ifs
    · rw [gfun_of_le_one (by omega)]; simp
    · rfl
  · by_cases hn : n < p
    · simp only [coeff_Ghat, ite_eq_left hn]
      exact HomR_gfun_mul n (derivative (kap p (n - 1)))
    · simp only [coeff_Ghat, ite_eq_right hn]
      exact HomR.zero _

/-- The deep terms are homogeneous: `∫ [z^{p-1}] Ĝ G^{j-1}` is a homogeneous polynomial of degree `p - 1 - 2j`. -/
lemma deep_hom {j : ℕ} (hj : 1 ≤ j) (hjp : 2 * j ≤ p - 1) :
    HomP (p := p) (fun x y => betaI ((Ghat x y * Gser x y ^ (j - 1)).coeff (p - 1))) (p - 1 - 2 * j) := by
  have h := (GS_Ghat (p := p)).mul ((GS_Gser (p := p)).pow (j - 1))
  exact ((h (p - 1)).2.congr_deg (by omega)).integrate

lemma deep_zero {j : ℕ} (hjp : p - 1 < 2 * j) (x y : ZMod p) :
    (Ghat x y * Gser x y ^ (j - 1)).coeff (p - 1) = 0 := by
  have h := (GS_Ghat (p := p)).mul ((GS_Gser (p := p)).pow (j - 1))
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; omega
  · exact (h (p - 1)).1 (by omega) x y

end TabAux

end AlonTarsiTwoP
