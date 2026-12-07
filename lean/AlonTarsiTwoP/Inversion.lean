/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.PsiForm

/-!
# The inversion symmetry of the three-cycle form (Lemma 4.7)

* `inversion` (**Lemma 4.7**): `Ψ(c) = Ψ(c⁻¹)` for every `c ∈ 𝔽_p[C_p]` with `ω(c) = 1`, for primes `p ≥ 5`.

The proof is organised differently from Steps 2 to 5 of the paper; all computations are in `𝔽_p`.

*Truncated exponential and logarithm.* `E(f) = ∑_{n<p} f^n/n!` satisfies `E(f + g) ≡ E(f) E(g) (mod X^p)` for
`X ∣ f, g` (`texp_add`), and every `1 + g` with `X ∣ g` is `E(y) (mod X^p)` for some `y` with `X ∣ y`
(`exists_texp_eq`, via `E(L(T)) ≡ 1 + T` for the truncated logarithm `L`, proved by the differential equation
`(1 + T) F' ≡ F`). The moment map `P^s ↦ E(sX)` is an algebra homomorphism `𝔽_p[C_p] → 𝔽_p[X]/(X^p)` with
`[X^0] = ω` and `[X^{p-1}] = [P^0] - ω` (Step 1 of the paper); hence for `ω(c) = 1`,
`[P^{-tn}] c^n = 1 + [X^{p-1}] E(n(tX + y))` (`exists_log`).

*Reduction to a character sum.* For a partition into parts of sizes `k`, the number `N_k(s_1, s_2)` of ordered
partitions with block sums `(s_1, s_2)` takes one value `v_k` on the line `𝔽_p k` and one value `u_k` off it (affine
relabelling), and `B_k (v_k - u_k) ≡ -1` with `B_k = k_1! k_2! k_3!`. The plane part `∑_{s_1, s_2} ∏ f_c(S_j)` is
`2 ω(c)^p` for every `c`, so it cancels between `c` and `c⁻¹`; the line part turns the difference
`Ψ(c) - Ψ(c⁻¹)` into `Σ/6`, `Σ = ∑_t ∑_{x} ∏_j x_j⁻¹ [X^{p-1}] E(x_j(tX + y))` over the triples `x` of nonzero
residues with `x_1 + x_2 + x_3 = 0`.

*The main computation* (`SigmaZ_eq_zero`). After the translation `t ↦ t - [X^1] y` one may assume `X^2 ∣ y`.
Expanding in `t` and `x` and using `∑_t t^M` and the character sums `T(e) = ∑_x ∏ x_j^{e_j}` (`Tsum_of_two`,
`Tsum_of_one`) only the terms of degree `3` in `y` survive (`term_eq`); those of weight `p - 1` cancel by
`z^3 - 2 X (z^3)' + X^2 (z^3)''/2` having zero coefficient at `X^{p-1}` (`final_cubic`), those of weight `2(p - 1)`
by `∑_{k + k' = 2} (-1)^{k'}/(k! k'!) = 0` (`inner_zero`).
-/

namespace AlonTarsiTwoP

open Finset Polynomial
open scoped Nat

namespace InvAux

variable {p : ℕ} [hp : Fact p.Prime]

lemma factorial_ne_zero {n : ℕ} (hn : n < p) : (n ! : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd ((Nat.Prime.dvd_factorial hp.out).1 h) (by omega)

lemma natCast_ne_zero {n : ℕ} (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

/-- Reindexing the triangle `{(m, n - m) : m ≤ n < p}`. -/
lemma sum_triangle {M : Type*} [AddCommMonoid M] (q : ℕ) (F : ℕ → ℕ → M) :
    ∑ n ∈ range q, ∑ m ∈ range (n + 1), F m (n - m) =
      ∑ i ∈ range q, ∑ j ∈ range q, if i + j < q then F i j else 0 := by
  rw [Finset.sum_comm' (t' := range q) (s' := fun m => Ico m q) (by intro x y; simp; omega)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_Ico_eq_sum_range, ← sum_filter]
  have : (range q).filter (fun j => i + j < q) = range (q - i) := by
    ext j; simp; omega
  rw [this]
  exact sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel_left]

/-- The truncated exponential `E(f) = ∑_{n<p} f^n/n!`. -/
noncomputable def texp (f : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ n ∈ range p, C ((n ! : ZMod p)⁻¹) * f ^ n

lemma texp_add {f g : (ZMod p)[X]} (hf : X ∣ f) (hg : X ∣ g) :
    (X : (ZMod p)[X]) ^ p ∣ texp (f + g) - texp f * texp g := by
  have h1 : texp (f + g) = ∑ i ∈ range p, ∑ j ∈ range p,
      if i + j < p then C ((i ! : ZMod p)⁻¹) * f ^ i * (C ((j ! : ZMod p)⁻¹) * g ^ j) else 0 := by
    rw [texp, ← sum_triangle p (fun i j => C ((i ! : ZMod p)⁻¹) * f ^ i * (C ((j ! : ZMod p)⁻¹) * g ^ j))]
    refine sum_congr rfl fun n hn => ?_
    rw [add_pow, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hn' : n < p := mem_range.1 hn
    have hm' : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial hm')
    push_cast at hc
    have h1 := factorial_ne_zero (p := p) (n := m) (by omega)
    have h2 := factorial_ne_zero (p := p) (n := n - m) (by omega)
    have h3 := factorial_ne_zero (p := p) hn'
    have hch : ((n.choose m : ℕ) : ZMod p) ≠ 0 := by
      intro h0; rw [h0, zero_mul, zero_mul] at hc; exact h3 hc.symm
    have : (n ! : ZMod p)⁻¹ * (n.choose m : ZMod p) = (m ! : ZMod p)⁻¹ * ((n - m) ! : ZMod p)⁻¹ := by
      rw [← hc]; field_simp
    rw [show ((n.choose m : ℕ) : (ZMod p)[X]) = C ((n.choose m : ℕ) : ZMod p) by simp]
    calc C ((n ! : ZMod p)⁻¹) * (f ^ m * g ^ (n - m) * C ((n.choose m : ℕ) : ZMod p))
        = C ((n ! : ZMod p)⁻¹ * (n.choose m : ZMod p)) * (f ^ m * g ^ (n - m)) := by rw [C_mul]; ring
      _ = _ := by rw [this, C_mul]; ring
  have h2 : texp f * texp g = ∑ i ∈ range p, ∑ j ∈ range p,
      C ((i ! : ZMod p)⁻¹) * f ^ i * (C ((j ! : ZMod p)⁻¹) * g ^ j) := by
    rw [texp, texp, sum_mul_sum]
  rw [h1, h2, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine dvd_sum fun j _ => ?_
  split_ifs with hij
  · simp
  · rw [zero_sub, dvd_neg]
    have : (X : (ZMod p)[X]) ^ (i + j) ∣ C ((i ! : ZMod p)⁻¹) * f ^ i * (C ((j ! : ZMod p)⁻¹) * g ^ j) := by
      rw [pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hf i) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg j) _)
    exact (pow_dvd_pow X (by omega)).trans this
lemma texp_zero : texp (0 : (ZMod p)[X]) = 1 := by
  rw [texp, sum_eq_single 0]
  · simp
  · intro n _ hn; simp [zero_pow hn]
  · intro h; exact absurd (mem_range.2 hp.out.pos) h

lemma coeff_texp_C_mul_X (s : ZMod p) {n : ℕ} (hn : n < p) :
    (texp (C s * X)).coeff n = (n ! : ZMod p)⁻¹ * s ^ n := by
  rw [texp, finsetSum_coeff, sum_eq_single n]
  · rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro m _ hm
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, ite_eq_right (Ne.symm hm)]
  · intro h; exact absurd (mem_range.2 hn) h

/-! ### The truncated logarithm -/

/-- The truncated logarithm `L(T) = ∑_{n=1}^{p-1} (-1)^{n+1} T^n / n`. -/
noncomputable def tlogPoly : (ZMod p)[X] := ∑ n ∈ Ico 1 p, C ((-1) ^ (n + 1) * (n : ZMod p)⁻¹) * X ^ n

lemma derivative_texp (f : (ZMod p)[X]) :
    derivative (texp f) = derivative f * (texp f - C (((p - 1) ! : ZMod p)⁻¹) * f ^ (p - 1)) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  subst hq
  have hsub : texp f - C (((q + 1 - 1) ! : ZMod (q + 1))⁻¹) * f ^ (q + 1 - 1) =
      ∑ n ∈ range q, C ((n ! : ZMod (q + 1))⁻¹) * f ^ n := by
    rw [texp, sum_range_succ, Nat.add_sub_cancel, add_sub_cancel_right]
  rw [hsub, texp, derivative_sum, sum_range_succ', mul_sum]
  have h0 : derivative (C ((0 ! : ZMod (q + 1))⁻¹) * f ^ 0) = 0 := by simp
  rw [h0, add_zero]
  refine sum_congr rfl fun n hn => ?_
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow]
  have hn' : n + 1 < q + 1 := Nat.succ_lt_succ (mem_range.1 hn)
  have h1 := factorial_ne_zero (p := q + 1) hn'
  have h2 : ((n + 1 : ℕ) : ZMod (q + 1)) ≠ 0 := natCast_ne_zero (by omega) hn'
  have : ((n + 1) ! : ZMod (q + 1))⁻¹ * ((n + 1 : ℕ) : ZMod (q + 1)) = (n ! : ZMod (q + 1))⁻¹ := by
    rw [Nat.factorial_succ]; push_cast; push_cast at h2; field_simp
  rw [← this, C_mul, Nat.add_sub_cancel]
  ring

lemma one_add_X_mul_derivative_tlogPoly (hp2 : p ≠ 2) :
    (1 + X) * derivative (tlogPoly : (ZMod p)[X]) = 1 - X ^ (p - 1) := by
  have hd : derivative (tlogPoly : (ZMod p)[X]) = ∑ m ∈ range (p - 1), (-X) ^ m := by
    rw [tlogPoly, derivative_sum, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun m hm => ?_
    rw [derivative_C_mul_X_pow]
    have h2 : ((1 + m : ℕ) : ZMod p) ≠ 0 :=
      natCast_ne_zero (by omega) (by have := mem_range.1 hm; omega)
    rw [Nat.add_sub_cancel_left, neg_pow (X : (ZMod p)[X]) m,
      show (-1 : (ZMod p)[X]) ^ m = C ((-1) ^ m) by simp]
    congr 2
    rw [mul_assoc, inv_mul_cancel₀ h2, mul_one, pow_add, pow_add]
    ring
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have heven : Even (p - 1) := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  rw [hd, show (1 : (ZMod p)[X]) + X = 1 - (-X) by ring, mul_neg_geom_sum, heven.neg_pow]

/-- `E(L(T)) ≡ 1 + T (mod T^p)`. -/
lemma texp_tlogPoly (hp2 : p ≠ 2) : (X : (ZMod p)[X]) ^ p ∣ texp tlogPoly - (1 + X) := by
  set F := texp (tlogPoly : (ZMod p)[X]) with hF
  have hL : (X : (ZMod p)[X]) ∣ tlogPoly := by
    rw [tlogPoly]
    exact dvd_sum fun n hn => dvd_mul_of_dvd_right (dvd_pow_self X (by have := (mem_Ico.1 hn).1; omega)) _
  -- `(1 + X) F' ≡ F (mod X^{p-1})`
  have hrel : (X : (ZMod p)[X]) ^ (p - 1) ∣ (1 + X) * derivative F - F := by
    rw [hF, derivative_texp, ← mul_assoc, one_add_X_mul_derivative_tlogPoly hp2]
    have : (1 - X ^ (p - 1)) * (texp tlogPoly - C (((p - 1) ! : ZMod p)⁻¹) * tlogPoly ^ (p - 1)) -
        texp tlogPoly = -(X ^ (p - 1) * (texp tlogPoly - C (((p - 1) ! : ZMod p)⁻¹) * tlogPoly ^ (p - 1)) +
          C (((p - 1) ! : ZMod p)⁻¹) * tlogPoly ^ (p - 1)) := by ring
    rw [this, dvd_neg]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hL _) _)
  have hrec : ∀ n, n < p - 1 → ((n + 1 : ℕ) : ZMod p) * F.coeff (n + 1) + (n : ZMod p) * F.coeff n = F.coeff n := by
    intro n hn
    have hX : ∀ k : ℕ, (X * derivative F).coeff k = (k : ZMod p) * F.coeff k := by
      intro k
      rcases k with _ | k
      · simp
      · rw [coeff_X_mul, coeff_derivative]; push_cast; ring
    have := (X_pow_dvd_iff.1 hrel) n hn
    rw [coeff_sub, sub_eq_zero, add_mul, one_mul, coeff_add, coeff_derivative, hX] at this
    push_cast
    linear_combination this
  have h0 : F.coeff 0 = 1 := by
    have hL0 : eval 0 (tlogPoly : (ZMod p)[X]) = 0 := by rw [← coeff_zero_eq_eval_zero, X_dvd_iff.1 hL]
    rw [coeff_zero_eq_eval_zero, hF, texp, eval_finsetSum, sum_eq_single 0]
    · simp
    · intro n _ hn
      rw [eval_mul, eval_pow, hL0, zero_pow hn, mul_zero]
    · intro h; exact absurd (mem_range.2 hp.out.pos) h
  have h1 : F.coeff 1 = 1 := by
    have := hrec 0 (by have := hp.out.two_le; omega)
    simpa [h0] using this
  have hhigh : ∀ n, 2 ≤ n → n < p → F.coeff n = 0 := by
    intro n h2 hn
    induction n with
    | zero => omega
    | succ n ih =>
      have hr := hrec n (by omega)
      have hne : ((n + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by omega) hn
      rcases Nat.lt_or_ge n 2 with h | h
      · have hn1 : n = 1 := by omega
        subst hn1
        rw [h1] at hr
        have : ((1 + 1 : ℕ) : ZMod p) * F.coeff (1 + 1) = 0 := by
          have := hr; push_cast at this ⊢; linear_combination this
        exact (mul_eq_zero.1 this).resolve_left hne
      · rw [ih h (by omega), mul_zero, add_zero] at hr
        exact (mul_eq_zero.1 hr).resolve_left hne
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_add, coeff_one, coeff_X]
  rcases d with _ | _ | d
  · simp [h0]
  · simp [h1]
  · rw [hhigh (d + 2) (by omega) hd]; simp

/-- Every element `1 + g` with `X ∣ g` has a truncated logarithm. -/
lemma exists_texp_eq (hp2 : p ≠ 2) {g : (ZMod p)[X]} (hg : X ∣ g) :
    ∃ y : (ZMod p)[X], X ∣ y ∧ (X : (ZMod p)[X]) ^ p ∣ texp y - (1 + g) := by
  refine ⟨tlogPoly.comp g, ?_, ?_⟩
  · rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero, X_dvd_iff.1 hg,
      ← coeff_zero_eq_eval_zero, tlogPoly, finsetSum_coeff]
    refine sum_eq_zero fun n hn => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right (by have := (mem_Ico.1 hn).1; omega)]
  · have hc : texp (tlogPoly.comp g) = (texp tlogPoly).comp g := by
      simp only [texp, ← coe_compRingHom_apply, map_sum, map_mul, map_pow]
      simp [coe_compRingHom_apply]
    have := map_dvd (compRingHom g) (texp_tlogPoly hp2)
    rw [map_pow, map_sub, map_add, map_one, coe_compRingHom_apply, coe_compRingHom_apply, X_comp] at this
    rw [hc]
    exact (pow_dvd_pow_of_dvd hg p).trans this

lemma coeff_zero_texp {f : (ZMod p)[X]} (hf : X ∣ f) : (texp f).coeff 0 = 1 := by
  have hf0 : eval 0 f = 0 := by rw [← coeff_zero_eq_eval_zero, X_dvd_iff.1 hf]
  rw [coeff_zero_eq_eval_zero, texp, eval_finsetSum, sum_eq_single 0]
  · simp
  · intro n _ hn
    rw [eval_mul, eval_pow, hf0, zero_pow hn, mul_zero]
  · intro h; exact absurd (mem_range.2 hp.out.pos) h

/-! ### The moment map `𝔽_p[C_p] → 𝔽_p[X]/(X^p)` -/

/-- The truncated polynomial ring `𝔽_p[X]/(X^p)`. -/
abbrev TA (p : ℕ) := (ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X]) ^ p}

/-- The quotient map `𝔽_p[X] → 𝔽_p[X]/(X^p)`. -/
noncomputable abbrev tmk : (ZMod p)[X] →+* TA p := Ideal.Quotient.mk _

lemma tmk_eq_iff {f g : (ZMod p)[X]} : tmk f = tmk g ↔ (X : (ZMod p)[X]) ^ p ∣ f - g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma coeff_eq_of_tmk_eq {f g : (ZMod p)[X]} (h : tmk f = tmk g) {d : ℕ} (hd : d < p) :
    f.coeff d = g.coeff d := by
  have := X_pow_dvd_iff.1 (tmk_eq_iff.1 h) d hd
  rwa [coeff_sub, sub_eq_zero] at this

lemma tmk_texp_add {f g : (ZMod p)[X]} (hf : X ∣ f) (hg : X ∣ g) :
    tmk (texp (f + g)) = tmk (texp f) * tmk (texp g) := by
  rw [← map_mul, tmk_eq_iff]; exact texp_add hf hg

lemma tmk_texp_nsmul {f : (ZMod p)[X]} (hf : X ∣ f) (n : ℕ) :
    tmk (texp (C (n : ZMod p) * f)) = tmk (texp f) ^ n := by
  induction n with
  | zero => simp [texp_zero]
  | succ n ih =>
    rw [pow_succ, ← ih, ← tmk_texp_add (dvd_mul_of_dvd_right hf _) hf]
    congr 2; simp only [Nat.cast_succ, map_add, map_one]; ring

/-- `P^s ↦ E(sX)`. -/
noncomputable def expHom : Multiplicative (ZMod p) →* TA p where
  toFun s := tmk (texp (C (Multiplicative.toAdd s) * X))
  map_one' := by simp [texp_zero]
  map_mul' a b := by
    rw [toAdd_mul, C_add, add_mul, tmk_texp_add (dvd_mul_left _ _) (dvd_mul_left _ _)]

/-- The moment map `𝔽_p[C_p] → 𝔽_p[X]/(X^p)`, `P ↦ E(X)`. -/
noncomputable def momA : AddMonoidAlgebra (ZMod p) (ZMod p) →ₐ[ZMod p] TA p :=
  AddMonoidAlgebra.lift _ _ _ expHom

/-- A polynomial representative of the moment map: `∑_s a_s E(sX)`. -/
noncomputable def momP (a : AddMonoidAlgebra (ZMod p) (ZMod p)) : (ZMod p)[X] :=
  ∑ s, C (a.coeff s) * texp (C s * X)

lemma momA_eq (a : AddMonoidAlgebra (ZMod p) (ZMod p)) : momA a = tmk (momP a) := by
  rw [momA, AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp), momP, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_mul, Algebra.smul_def]
  rfl

lemma coeff_momP (a : AddMonoidAlgebra (ZMod p) (ZMod p)) {n : ℕ} (hn : n < p) :
    (momP a).coeff n = ∑ s, a.coeff s * ((n ! : ZMod p)⁻¹ * s ^ n) := by
  rw [momP, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_texp_C_mul_X _ hn]

lemma coeff_momP_zero (a : AddMonoidAlgebra (ZMod p) (ZMod p)) : (momP a).coeff 0 = ∑ s, a.coeff s := by
  rw [coeff_momP _ hp.out.pos]; simp

lemma coeff_momP_top (a : AddMonoidAlgebra (ZMod p) (ZMod p)) :
    (momP a).coeff (p - 1) = a.coeff 0 - ∑ s, a.coeff s := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  rw [coeff_momP _ (by have := hp.out.pos; omega), ZMod.wilsons_lemma]
  calc ∑ s, a.coeff s * ((-1 : ZMod p)⁻¹ * s ^ (p - 1))
      = ∑ s, ((if s = 0 then a.coeff s else 0) - a.coeff s) := by
        refine sum_congr rfl fun s _ => ?_
        by_cases hs : s = 0
        · subst hs; simp [zero_pow hp1]
        · simp [hs, ZMod.pow_card_sub_one_eq_one hs]
    _ = a.coeff 0 - ∑ s, a.coeff s := by rw [sum_sub_distrib, sum_ite_eq']; simp

/-- For `c ∈ 𝔽_p[C_p]` with `ω(c) = 1` there is a truncated logarithm `y` (`X ∣ y`) with
`[P^{-tn}] c^n = 1 + [X^{p-1}] E(n(tX + y))` for all `n ∈ ℕ` and `t ∈ 𝔽_p`. -/
lemma exists_log (hp2 : p ≠ 2) (c : AddMonoidAlgebra (ZMod p) (ZMod p)) (hc : ∑ s, c.coeff s = 1) :
    ∃ y : (ZMod p)[X], X ∣ y ∧ ∀ (n : ℕ) (t : ZMod p),
      (c ^ n).coeff (-(t * n)) = 1 + (texp (C (n : ZMod p) * (C t * X + y))).coeff (p - 1) := by
  have hg : X ∣ momP c - 1 := by rw [X_dvd_iff, coeff_sub, coeff_momP_zero, hc, coeff_one_zero, sub_self]
  obtain ⟨y, hy, hey⟩ := exists_texp_eq hp2 hg
  have hcy : momA c = tmk (texp y) := by
    rw [momA_eq, eq_comm, tmk_eq_iff]; rwa [add_sub_cancel] at hey
  refine ⟨y, hy, fun n t => ?_⟩
  set b := AddMonoidAlgebra.single (t * (n : ZMod p)) (1 : ZMod p) * c ^ n with hbdef
  have hb : (c ^ n).coeff (-(t * n)) = b.coeff 0 := by
    rw [hbdef, AddMonoidAlgebra.coeff_single_mul_apply]; simp
  have hdiv : X ∣ C (n : ZMod p) * (C t * X + y) := dvd_mul_of_dvd_right (dvd_add (dvd_mul_left _ _) hy) _
  have hmb : tmk (momP b) = tmk (texp (C (n : ZMod p) * (C t * X + y))) := by
    rw [← momA_eq, hbdef, map_mul, map_pow, hcy, ← tmk_texp_nsmul hy, momA, AddMonoidAlgebra.lift_single,
      one_smul, show expHom (Multiplicative.ofAdd (t * (n : ZMod p))) = tmk (texp (C (t * (n : ZMod p)) * X)) from rfl,
      ← tmk_texp_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hy _)]
    congr 2; rw [C_mul]; ring
  have h1 := coeff_eq_of_tmk_eq hmb (by have := hp.out.pos; omega : p - 1 < p)
  have h0 := coeff_eq_of_tmk_eq hmb hp.out.pos
  rw [coeff_momP_top] at h1
  rw [coeff_momP_zero, coeff_zero_texp hdiv] at h0
  rw [hb, ← h1, h0]; ring

/-! ### Character sums over the triples of nonzero residues with sum zero -/

/-- `∑_{x ≠ 0} x^n = -1` if `p - 1 ∣ n` and `0` otherwise. -/
lemma sum_ne_zero_pow (n : ℕ) :
    ∑ x : ZMod p, (if x = 0 then 0 else x ^ n) = if p - 1 ∣ n then -1 else 0 := by
  have h := FiniteField.sum_pow_units (ZMod p) n
  rw [ZMod.card] at h
  rw [← h]
  calc ∑ x : ZMod p, (if x = 0 then 0 else x ^ n)
      = ∑ x ∈ univ.filter (fun x : ZMod p => x ≠ 0), x ^ n := by
        rw [sum_filter]; exact sum_congr rfl fun x _ => by split_ifs <;> simp_all
    _ = ∑ x : {x : ZMod p // x ≠ 0}, (x : ZMod p) ^ n := sum_subtype _ (by simp) _
    _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ n :=
        (Fintype.sum_equiv unitsEquivNeZero.symm _ _ (fun _ => rfl))

/-- `∑_x x^n = -1` if `n > 0` and `p - 1 ∣ n`, and `0` otherwise. -/
lemma sum_pow' (n : ℕ) :
    ∑ x : ZMod p, x ^ n = if 0 < n ∧ p - 1 ∣ n then -1 else 0 := by
  have hsplit : ∑ x : ZMod p, x ^ n = ∑ x : ZMod p, (if x = 0 then 0 else x ^ n) + 0 ^ n := by
    have : ∀ x : ZMod p, x ^ n = (if x = 0 then 0 else x ^ n) + (if x = 0 then x ^ n else 0) := by
      intro x; split_ifs <;> simp
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib, sum_ite_eq']
    simp
  rw [hsplit, sum_ne_zero_pow]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · rw [zero_pow hn.ne']; simp [hn]

/-- Wilson's reflection `a! (p-1-a)! ≡ (-1)^{a+1}`. -/
lemma factorial_mul_factorial_reflect {a : ℕ} (ha : a ≤ p - 1) :
    (a ! : ZMod p) * ((p - 1 - a) ! : ZMod p) = (-1) ^ (a + 1) := by
  induction a with
  | zero => simp [ZMod.wilsons_lemma]
  | succ a ih =>
    have ih := ih (by omega)
    have hpa : ((p - 1 - a : ℕ) : ZMod p) = -((a : ZMod p) + 1) := by
      have : (p - 1 - a) + (a + 1) = p := by have := hp.out.two_le; omega
      have h2 := congrArg (Nat.cast : ℕ → ZMod p) this
      push_cast at h2
      rw [ZMod.natCast_self] at h2
      linear_combination h2
    have hf : ((p - 1 - a) ! : ZMod p) = ((p - 1 - a : ℕ) : ZMod p) * ((p - 1 - (a + 1)) ! : ZMod p) := by
      rw [show p - 1 - a = (p - 1 - (a + 1)) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    rw [hf, hpa] at ih
    rw [Nat.factorial_succ]; push_cast
    rw [pow_succ]
    linear_combination -ih

/-- The sum `T(e) = ∑ x_0^{e_0} x_1^{e_1} x_2^{e_2}` over the triples of nonzero residues with sum zero. -/
noncomputable def Tsum (e0 e1 e2 : ℕ) : ZMod p :=
  ∑ x0 : ZMod p, ∑ x1 : ZMod p,
    if x0 ≠ 0 ∧ x1 ≠ 0 ∧ x0 + x1 ≠ 0 then x0 ^ e0 * x1 ^ e1 * (-(x0 + x1)) ^ e2 else 0

/-- The one-variable part `U(e_1, e_2) = ∑_{b ≠ 0, -1} b^{e_1} (-(1+b))^{e_2}`. -/
noncomputable def Usum (e1 e2 : ℕ) : ZMod p :=
  ∑ b : ZMod p, if b ≠ 0 ∧ 1 + b ≠ 0 then b ^ e1 * (-(1 + b)) ^ e2 else 0

lemma Tsum_eq (e0 e1 e2 : ℕ) :
    Tsum (p := p) e0 e1 e2 = (if p - 1 ∣ e0 + e1 + e2 then -1 else 0) * Usum e1 e2 := by
  rw [← sum_ne_zero_pow, sum_mul, Tsum]
  refine sum_congr rfl fun x0 _ => ?_
  by_cases hx : x0 = 0
  · simp [hx]
  · rw [ite_eq_right hx, Usum, mul_sum]
    refine (Fintype.sum_bijective _ (mulLeft_bijective₀ x0 hx) _ _ (fun b => ?_)).symm
    have h1 : x0 * b ≠ 0 ↔ b ≠ 0 := by simp [hx]
    have h2 : x0 + x0 * b ≠ 0 ↔ 1 + b ≠ 0 := by
      rw [show x0 + x0 * b = x0 * (1 + b) by ring]; simp [hx]
    simp only [hx, ne_eq, not_false_eq_true, true_and]
    by_cases hb : b ≠ 0 ∧ 1 + b ≠ 0
    · rw [ite_eq_left hb, ite_eq_left ⟨h1.2 hb.1, h2.2 hb.2⟩,
        show -(x0 + x0 * b) = x0 * (-(1 + b)) by ring, mul_pow, mul_pow, pow_add, pow_add]
      ring
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb ⟨h1.1 h.1, h2.1 h.2⟩), mul_zero]

/-- `V(e_1, e_2) = ∑_b b^{e_1} (-(1+b))^{e_2}`, expanded binomially. -/
lemma sum_pow_mul_neg_one_add_pow (e1 e2 : ℕ) :
    ∑ b : ZMod p, b ^ e1 * (-(1 + b)) ^ e2 =
      (-1) ^ e2 * ∑ i ∈ range (e2 + 1), (e2.choose i : ZMod p) *
        (if 0 < e1 + i ∧ p - 1 ∣ e1 + i then -1 else 0) := by
  have : ∀ b : ZMod p, b ^ e1 * (-(1 + b)) ^ e2 =
      (-1) ^ e2 * ∑ i ∈ range (e2 + 1), (e2.choose i : ZMod p) * b ^ (e1 + i) := by
    intro b
    rw [neg_pow, add_comm (1 : ZMod p), add_pow, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, pow_add]; ring
  simp_rw [this, ← sum_pow']
  rw [← mul_sum, Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]

lemma Usum_eq (e1 e2 : ℕ) :
    Usum (p := p) e1 e2 =
      ∑ b : ZMod p, b ^ e1 * (-(1 + b)) ^ e2 - 0 ^ e1 * (-1) ^ e2 - (-1) ^ e1 * 0 ^ e2 := by
  have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hterm : ∀ b : ZMod p, b ^ e1 * (-(1 + b)) ^ e2 = (if b ≠ 0 ∧ 1 + b ≠ 0 then b ^ e1 * (-(1 + b)) ^ e2 else 0)
      + (if b = 0 then 0 ^ e1 * (-1) ^ e2 else 0) + (if b = -1 then (-1) ^ e1 * 0 ^ e2 else 0) := by
    intro b
    by_cases h0 : b = 0
    · subst h0; simp [hne.symm]
    · by_cases h1 : b = -1
      · subst h1; simp [hne]
      · have : 1 + b ≠ 0 := fun h => h1 (by linear_combination h)
        simp [h0, h1, this]
  rw [Usum, sum_congr rfl fun b _ => hterm b, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_univ, ite_true]; ring

/-- The multiples of `p - 1` below `3(p - 1)`. -/
lemma dvd_cases {n : ℕ} (hd : p - 1 ∣ n) (hn : n < 3 * (p - 1)) : n = 0 ∨ n = p - 1 ∨ n = 2 * (p - 1) := by
  obtain ⟨q, rfl⟩ := hd
  have : q < 3 := by
    by_contra h
    have := Nat.mul_le_mul_left (p - 1) (not_lt.1 h)
    omega
  interval_cases q <;> simp [mul_comm]

lemma Tsum_of_two {e0 e1 e2 : ℕ} (h0 : e0 ≤ p - 2) (h1 : e1 ≤ p - 2) (h2 : e2 ≤ p - 2)
    (hs : e0 + e1 + e2 = 2 * (p - 1)) :
    Tsum (p := p) e0 e1 e2 = (e0 ! : ZMod p) * (e1 ! : ZMod p) * (e2 ! : ZMod p) := by
  have hp2 := hp.out.two_le
  rw [Tsum_eq, ite_eq_left (by rw [hs]; exact dvd_mul_left _ _), Usum_eq, sum_pow_mul_neg_one_add_pow,
    zero_pow (by omega : e1 ≠ 0), zero_pow (by omega : e2 ≠ 0), sum_eq_single (p - 1 - e1)]
  · rw [ite_eq_left ⟨by omega, by rw [show e1 + (p - 1 - e1) = p - 1 by omega]⟩]
    -- factorials
    have key := congrArg (Nat.cast : ℕ → ZMod p)
      (Nat.choose_mul_factorial_mul_factorial (show p - 1 - e1 ≤ e2 by omega))
    push_cast at key
    rw [show e2 - (p - 1 - e1) = p - 1 - e0 by omega] at key
    have r1 := factorial_mul_factorial_reflect (p := p) (show e1 ≤ p - 1 by omega)
    have r0 := factorial_mul_factorial_reflect (p := p) (show e0 ≤ p - 1 by omega)
    have hpar : (-1 : ZMod p) ^ e2 = (-1) ^ (e0 + e1) := by
      have : Even (e0 + e1 + e2) := ⟨p - 1, by omega⟩
      have h : (-1 : ZMod p) ^ (e0 + e1 + e2) = 1 := this.neg_one_pow
      rw [pow_add] at h
      calc (-1 : ZMod p) ^ e2 = (-1) ^ e2 * ((-1) ^ (e0 + e1) * (-1) ^ (e0 + e1)) := by
            rw [← pow_add, ← two_mul, pow_mul]; simp
        _ = (-1) ^ (e0 + e1) := by rw [← mul_assoc, mul_comm ((-1 : ZMod p) ^ e2), h, one_mul]
    rw [← key]
    have e : (-1 : ZMod p) ^ e2 * (e2.choose (p - 1 - e1) : ZMod p) = (e2.choose (p - 1 - e1) : ZMod p) *
        ((e1 ! : ZMod p) * ((p - 1 - e1) ! : ZMod p)) * ((e0 ! : ZMod p) * ((p - 1 - e0) ! : ZMod p)) := by
      rw [r1, r0, hpar, pow_add, pow_succ, pow_succ]; ring
    linear_combination e
  · intro i hi hne
    rw [ite_eq_right, mul_zero]
    rintro ⟨hpos, hd⟩
    rcases dvd_cases hd (by have := mem_range.1 hi; omega) with h | h | h
    · omega
    · exact hne (by omega)
    · have := mem_range.1 hi; omega
  · intro h; exact absurd (mem_range.2 (by omega)) h

lemma Tsum_of_one {e0 e1 e2 : ℕ} (hs : e0 + e1 + e2 = p - 1) :
    Tsum (p := p) e0 e1 e2 = (if e0 = 0 then (-1) ^ e2 else 0) + 0 ^ e1 * (-1) ^ e2 + (-1) ^ e1 * 0 ^ e2 := by
  have hp2 := hp.out.two_le
  rw [Tsum_eq, ite_eq_left (by rw [hs]), Usum_eq, sum_pow_mul_neg_one_add_pow]
  have hV : ∑ i ∈ range (e2 + 1), (e2.choose i : ZMod p) * (if 0 < e1 + i ∧ p - 1 ∣ e1 + i then -1 else 0) =
      if e0 = 0 then -1 else 0 := by
    split_ifs with he0
    · rw [sum_eq_single e2]
      · rw [ite_eq_left ⟨by omega, by rw [show e1 + e2 = p - 1 by omega]⟩, Nat.choose_self]; simp
      · intro i hi hne
        rw [ite_eq_right, mul_zero]
        rintro ⟨hpos, hd⟩
        rcases dvd_cases hd (by have := mem_range.1 hi; omega) with h | h | h <;>
          · have := mem_range.1 hi; omega
      · intro h; exact absurd (mem_range.2 (by omega)) h
    · refine sum_eq_zero fun i hi => ?_
      rw [ite_eq_right, mul_zero]
      rintro ⟨hpos, hd⟩
      rcases dvd_cases hd (by have := mem_range.1 hi; omega) with h | h | h <;>
        · have := mem_range.1 hi; omega
  rw [hV]
  split_ifs <;> ring

lemma Tsum_zero : Tsum (p := p) 0 0 0 = 2 := by
  rw [Tsum_eq, Usum_eq, sum_pow_mul_neg_one_add_pow]
  simp; norm_num

lemma Tsum_of_not_dvd {e0 e1 e2 : ℕ} (h : ¬p - 1 ∣ e0 + e1 + e2) : Tsum (p := p) e0 e1 e2 = 0 := by
  rw [Tsum_eq, ite_eq_right h, zero_mul]

/-! ### Expansion of the main sum -/

section Main

/-- `ζ_{k,w} = [X^w] z^k`. -/
noncomputable def zeta (z : (ZMod p)[X]) (k w : ℕ) : ZMod p := (z ^ k).coeff w

/-- `α(w,k) = ζ_{k,w}/((p-1-w)! k!)`. -/
noncomputable def alpha (z : (ZMod p)[X]) (g : ℕ × ℕ) : ZMod p :=
  ((p - 1 - g.1) ! : ZMod p)⁻¹ * (g.2 ! : ZMod p)⁻¹ * zeta z g.2 g.1

/-- The exponent `p - 2 - w + k`. -/
def ex (p : ℕ) (g : ℕ × ℕ) : ℕ := p - 2 + g.2 - g.1

/-- The index set `[0, p) × [0, p)` of the pairs `(w, k)`. -/
def Qset (p : ℕ) : Finset (ℕ × ℕ) := range p ×ˢ range p

variable {z : (ZMod p)[X]}

lemma zeta_support (hz : X ^ 2 ∣ z) {k w : ℕ} (h : zeta z k w ≠ 0) : 2 * k ≤ w ∧ (k = 0 → w = 0) := by
  constructor
  · by_contra h'
    apply h
    have : (X : (ZMod p)[X]) ^ (2 * k) ∣ z ^ k := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hz k
    exact (X_pow_dvd_iff.1 this) w (by omega)
  · rintro rfl
    by_contra h'
    exact h (by simp [zeta, coeff_one, h'])

lemma alpha_support (hz : X ^ 2 ∣ z) {g : ℕ × ℕ} (h : alpha z g ≠ 0) : 2 * g.2 ≤ g.1 ∧ (g.2 = 0 → g.1 = 0) :=
  zeta_support hz (fun h' => h (by rw [alpha, h', mul_zero]))

/-- `F_t(x) = x⁻¹ [X^{p-1}] E(x(tX + z))`. -/
noncomputable def Ffun (z : (ZMod p)[X]) (t x : ZMod p) : ZMod p :=
  x⁻¹ * (texp (C x * (C t * X + z))).coeff (p - 1)

lemma coeff_texp_C_mul (x : ZMod p) (w : ℕ) :
    (texp (C x * z)).coeff w = ∑ k ∈ range p, (k ! : ZMod p)⁻¹ * x ^ k * zeta z k w := by
  rw [texp, finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, zeta, mul_assoc]

lemma Ffun_eq (hz : X ^ 2 ∣ z) (t : ZMod p) {x : ZMod p} (hx : x ≠ 0) :
    Ffun z t x = ∑ g ∈ Qset p, alpha z g * t ^ (p - 1 - g.1) * x ^ ex p g := by
  have hp1 : p - 1 < p := by have := hp.out.pos; omega
  have hz1 : (X : (ZMod p)[X]) ∣ z := (dvd_pow_self X two_ne_zero).trans hz
  have h1 : tmk (texp (C x * (C t * X + z))) = tmk (texp (C x * z) * texp (C (x * t) * X)) := by
    rw [map_mul, ← tmk_texp_add (dvd_mul_of_dvd_right hz1 _) (dvd_mul_left _ _)]
    congr 2; rw [C_mul]; ring
  rw [Ffun, coeff_eq_of_tmk_eq h1 hp1, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (texp (C x * z)).coeff i * (texp (C (x * t) * X)).coeff j),
    show (p - 1).succ = p from Nat.succ_pred_eq_of_pos hp.out.pos, Qset, sum_product, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hw' := mem_range.1 hw
  rw [coeff_texp_C_mul, coeff_texp_C_mul_X _ (by omega), sum_mul, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  by_cases hzk : zeta z k w = 0
  · simp [alpha, hzk]
  · have hsup := zeta_support hz hzk
    have hexp : p - 1 - w + k = ex p (w, k) + 1 := by
      simp only [ex]; have := hp.out.two_le; rcases Nat.eq_zero_or_pos k with h | h <;> omega
    calc x⁻¹ * ((k ! : ZMod p)⁻¹ * x ^ k * zeta z k w * (((p - 1 - w) ! : ZMod p)⁻¹ * (x * t) ^ (p - 1 - w)))
        = alpha z (w, k) * t ^ (p - 1 - (w, k).1) * (x ^ (p - 1 - w + k) * x⁻¹) := by
          rw [alpha, mul_pow, pow_add]; ring
      _ = _ := by rw [hexp, pow_succ, mul_assoc (x ^ _), mul_inv_cancel₀ hx, mul_one]

/-- The main sum `Σ = ∑_t ∑_{x ∈ X} F_t(x_0) F_t(x_1) F_t(x_2)`. -/
noncomputable def SigmaZ (z : (ZMod p)[X]) : ZMod p :=
  ∑ t : ZMod p, ∑ x0 : ZMod p, ∑ x1 : ZMod p,
    if x0 ≠ 0 ∧ x1 ≠ 0 ∧ x0 + x1 ≠ 0 then Ffun z t x0 * Ffun z t x1 * Ffun z t (-(x0 + x1)) else 0

omit hp in
lemma sum_comm33 {α β M : Type*} [AddCommMonoid M] (s1 s2 s3 : Finset α) (t1 t2 t3 : Finset β)
    (f : α → α → α → β → β → β → M) :
    ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ x ∈ t1, ∑ y ∈ t2, ∑ u ∈ t3, f a b c x y u =
      ∑ x ∈ t1, ∑ y ∈ t2, ∑ u ∈ t3, ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, f a b c x y u := by
  calc _ = ∑ a ∈ s1, ∑ b ∈ s2, ∑ x ∈ t1, ∑ c ∈ s3, ∑ y ∈ t2, ∑ u ∈ t3, f a b c x y u :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a ∈ s1, ∑ x ∈ t1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ y ∈ t2, ∑ u ∈ t3, f a b c x y u :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ x ∈ t1, ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ y ∈ t2, ∑ u ∈ t3, f a b c x y u := sum_comm
    _ = ∑ x ∈ t1, ∑ a ∈ s1, ∑ b ∈ s2, ∑ y ∈ t2, ∑ c ∈ s3, ∑ u ∈ t3, f a b c x y u :=
        sum_congr rfl fun x _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ x ∈ t1, ∑ a ∈ s1, ∑ y ∈ t2, ∑ b ∈ s2, ∑ c ∈ s3, ∑ u ∈ t3, f a b c x y u :=
        sum_congr rfl fun x _ => sum_congr rfl fun a _ => sum_comm
    _ = ∑ x ∈ t1, ∑ y ∈ t2, ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ u ∈ t3, f a b c x y u :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ x ∈ t1, ∑ y ∈ t2, ∑ a ∈ s1, ∑ b ∈ s2, ∑ u ∈ t3, ∑ c ∈ s3, f a b c x y u :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun a _ =>
          sum_congr rfl fun b _ => sum_comm
    _ = ∑ x ∈ t1, ∑ y ∈ t2, ∑ a ∈ s1, ∑ u ∈ t3, ∑ b ∈ s2, ∑ c ∈ s3, f a b c x y u :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_comm

lemma SigmaZ_eq (hz : X ^ 2 ∣ z) : SigmaZ z = ∑ a ∈ Qset p, ∑ b ∈ Qset p, ∑ c ∈ Qset p,
    alpha z a * alpha z b * alpha z c * (∑ t : ZMod p, t ^ ((p - 1 - a.1) + (p - 1 - b.1) + (p - 1 - c.1))) *
      Tsum (ex p a) (ex p b) (ex p c) := by
  have hterm : ∀ t x0 x1 : ZMod p,
      (if x0 ≠ 0 ∧ x1 ≠ 0 ∧ x0 + x1 ≠ 0 then Ffun z t x0 * Ffun z t x1 * Ffun z t (-(x0 + x1)) else 0) =
      ∑ a ∈ Qset p, ∑ b ∈ Qset p, ∑ c ∈ Qset p, alpha z a * alpha z b * alpha z c *
        t ^ ((p - 1 - a.1) + (p - 1 - b.1) + (p - 1 - c.1)) *
        (if x0 ≠ 0 ∧ x1 ≠ 0 ∧ x0 + x1 ≠ 0 then x0 ^ ex p a * x1 ^ ex p b * (-(x0 + x1)) ^ ex p c else 0) := by
    intro t x0 x1
    split_ifs with h
    · rw [Ffun_eq hz t h.1, Ffun_eq hz t h.2.1, Ffun_eq hz t (neg_ne_zero.2 h.2.2), sum_mul_sum, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [pow_add, pow_add]; ring
    · simp
  rw [SigmaZ]
  simp_rw [hterm]
  rw [sum_comm33]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have h2 : ∀ t : ZMod p, (∑ x0 : ZMod p, ∑ x1 : ZMod p, alpha z a * alpha z b * alpha z c *
      t ^ ((p - 1 - a.1) + (p - 1 - b.1) + (p - 1 - c.1)) *
      (if x0 ≠ 0 ∧ x1 ≠ 0 ∧ x0 + x1 ≠ 0 then x0 ^ ex p a * x1 ^ ex p b * (-(x0 + x1)) ^ ex p c else 0)) =
      alpha z a * alpha z b * alpha z c * t ^ ((p - 1 - a.1) + (p - 1 - b.1) + (p - 1 - c.1)) *
        Tsum (ex p a) (ex p b) (ex p c) := by
    intro t; rw [Tsum, mul_sum]; simp_rw [mul_sum]
  rw [sum_congr rfl fun t _ => h2 t, ← sum_mul, ← mul_sum]

/-- `β(w,k) = α(w,k) (p-2-w+k)!`. -/
noncomputable def beta (z : (ZMod p)[X]) (g : ℕ × ℕ) : ZMod p := alpha z g * ((ex p g) ! : ZMod p)

/-- The boundary part of `T(e)` at `∑ e = p - 1`. -/
noncomputable def Bt (a b c : ℕ × ℕ) : ZMod p :=
  (if ex p a = 0 then (-1) ^ ex p c else 0) + 0 ^ ex p b * (-1) ^ ex p c + (-1) ^ ex p b * 0 ^ ex p c

omit hp in
lemma dvd_cases' {n : ℕ} (hd : p - 1 ∣ n) (hn : n ≤ 3 * (p - 1)) :
    n = 0 ∨ n = p - 1 ∨ n = 2 * (p - 1) ∨ n = 3 * (p - 1) := by
  obtain ⟨q, rfl⟩ := hd
  rcases Nat.eq_zero_or_pos (p - 1) with h0 | h0
  · left; rw [h0, zero_mul]
  have : q ≤ 3 := by
    by_contra h
    have := Nat.mul_le_mul_left (p - 1) (show 4 ≤ q by omega)
    omega
  interval_cases q <;> simp [mul_comm]

/-- The termwise evaluation: only `W = p - 1` and `W = 2(p - 1)` with `K = 3` contribute. -/
lemma term_eq (hp5 : 5 ≤ p) (hz : X ^ 2 ∣ z) {a b c : ℕ × ℕ} (ha : a ∈ Qset p) (hb : b ∈ Qset p)
    (hc : c ∈ Qset p) :
    alpha z a * alpha z b * alpha z c * (∑ t : ZMod p, t ^ ((p - 1 - a.1) + (p - 1 - b.1) + (p - 1 - c.1))) *
      Tsum (ex p a) (ex p b) (ex p c) =
    (if a.1 + b.1 + c.1 = p - 1 ∧ a.2 + b.2 + c.2 = 3 then -(beta z a * beta z b * beta z c) else 0) +
    (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
      -(alpha z a * alpha z b * alpha z c * Bt a b c) else 0) := by
  have hbeta : beta z a * beta z b * beta z c =
      alpha z a * alpha z b * alpha z c * ((ex p a) ! * (ex p b) ! * (ex p c) ! : ZMod p) := by
    simp only [beta]; ring
  by_cases hα : alpha z a * alpha z b * alpha z c = 0
  · rw [hbeta, hα]; simp
  have hαa : alpha z a ≠ 0 := fun h => hα (by rw [h]; ring)
  have hαb : alpha z b ≠ 0 := fun h => hα (by rw [h]; ring)
  have hαc : alpha z c ≠ 0 := fun h => hα (by rw [h]; ring)
  obtain ⟨sa1, sa2⟩ := alpha_support hz hαa
  obtain ⟨sb1, sb2⟩ := alpha_support hz hαb
  obtain ⟨sc1, sc2⟩ := alpha_support hz hαc
  simp only [Qset, mem_product, mem_range] at ha hb hc
  have hea : ex p a ≤ p - 2 ∧ ex p a + a.1 = p - 2 + a.2 := by
    simp only [ex]; rcases Nat.eq_zero_or_pos a.2 with h | h <;> omega
  have heb : ex p b ≤ p - 2 ∧ ex p b + b.1 = p - 2 + b.2 := by
    simp only [ex]; rcases Nat.eq_zero_or_pos b.2 with h | h <;> omega
  have hec : ex p c ≤ p - 2 ∧ ex p c + c.1 = p - 2 + c.2 := by
    simp only [ex]; rcases Nat.eq_zero_or_pos c.2 with h | h <;> omega
  rw [sum_pow']
  set M := (p - 1 - a.1) + (p - 1 - b.1) + (p - 1 - c.1) with hM
  by_cases hS : 0 < M ∧ p - 1 ∣ M
  · rw [ite_eq_left hS]
    rcases dvd_cases' hS.2 (by omega) with h | h | h | h
    · omega
    · -- `W = 2(p - 1)`
      have hW : a.1 + b.1 + c.1 = 2 * (p - 1) := by omega
      rw [ite_eq_right (by omega), zero_add]
      by_cases hK : a.2 + b.2 + c.2 = 3
      · rw [ite_eq_left ⟨hW, hK⟩, Tsum_of_one (by omega), Bt]; ring
      · rw [ite_eq_right (fun h' => hK h'.2), Tsum_of_not_dvd, mul_zero]
        intro hd
        rcases dvd_cases hd (by omega) with h' | h' | h' <;> omega
    · -- `W = p - 1`
      have hW : a.1 + b.1 + c.1 = p - 1 := by omega
      rw [ite_eq_right (show ¬(a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3) by omega), add_zero]
      by_cases hK : a.2 + b.2 + c.2 = 3
      · rw [ite_eq_left ⟨hW, hK⟩, Tsum_of_two hea.1 heb.1 hec.1 (by omega), hbeta]; ring
      · rw [ite_eq_right (fun h' => hK h'.2), Tsum_of_not_dvd, mul_zero]
        intro hd
        rcases dvd_cases hd (by omega) with h' | h' | h' <;> omega
    · -- `W = 0`
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Tsum_of_not_dvd, mul_zero, add_zero]
      intro hd
      rcases dvd_cases hd (by omega) with h' | h' | h' <;> omega
  · rw [ite_eq_right hS, ite_eq_right, ite_eq_right, mul_zero, zero_mul, add_zero]
    · rintro ⟨hW, -⟩; exact hS ⟨by omega, ⟨1, by omega⟩⟩
    · rintro ⟨hW, -⟩; exact hS ⟨by omega, ⟨2, by omega⟩⟩

omit hp in
/-- Reordering `(w₀, k₀, w₁, k₁, w₂, k₂)` to `(k₀, k₁, k₂, w₀, w₁, w₂)`. -/
lemma sum_reorder6 {M : Type*} [AddCommMonoid M] (s t : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → M) :
    ∑ w0 ∈ s, ∑ k0 ∈ t, ∑ w1 ∈ s, ∑ k1 ∈ t, ∑ w2 ∈ s, ∑ k2 ∈ t, f w0 k0 w1 k1 w2 k2 =
      ∑ k0 ∈ t, ∑ k1 ∈ t, ∑ k2 ∈ t, ∑ w0 ∈ s, ∑ w1 ∈ s, ∑ w2 ∈ s, f w0 k0 w1 k1 w2 k2 := by
  calc _ = ∑ k0 ∈ t, ∑ w0 ∈ s, ∑ w1 ∈ s, ∑ k1 ∈ t, ∑ w2 ∈ s, ∑ k2 ∈ t, f w0 k0 w1 k1 w2 k2 := sum_comm
    _ = ∑ k0 ∈ t, ∑ w0 ∈ s, ∑ k1 ∈ t, ∑ w1 ∈ s, ∑ w2 ∈ s, ∑ k2 ∈ t, f w0 k0 w1 k1 w2 k2 :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k0 ∈ t, ∑ k1 ∈ t, ∑ w0 ∈ s, ∑ w1 ∈ s, ∑ w2 ∈ s, ∑ k2 ∈ t, f w0 k0 w1 k1 w2 k2 :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k0 ∈ t, ∑ k1 ∈ t, ∑ w0 ∈ s, ∑ w1 ∈ s, ∑ k2 ∈ t, ∑ w2 ∈ s, f w0 k0 w1 k1 w2 k2 :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_comm
    _ = ∑ k0 ∈ t, ∑ k1 ∈ t, ∑ w0 ∈ s, ∑ k2 ∈ t, ∑ w1 ∈ s, ∑ w2 ∈ s, f w0 k0 w1 k1 w2 k2 :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- The generating polynomial `B_k = ∑_{w < p} β(w,k) X^w`. -/
noncomputable def Bp (z : (ZMod p)[X]) (k : ℕ) : (ZMod p)[X] := ∑ w ∈ range p, C (beta z (w, k)) * X ^ w

lemma coeff_Bp (z : (ZMod p)[X]) (k : ℕ) {w : ℕ} (hw : w < p) : (Bp z k).coeff w = beta z (w, k) := by
  rw [Bp, finsetSum_coeff, sum_eq_single w]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro v _ hv; rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hv)]
  · intro h; exact absurd (mem_range.2 hw) h

lemma conv3 (z : (ZMod p)[X]) (k0 k1 k2 N : ℕ) :
    ∑ w0 ∈ range p, ∑ w1 ∈ range p, ∑ w2 ∈ range p,
      (if w0 + w1 + w2 = N then beta z (w0, k0) * beta z (w1, k1) * beta z (w2, k2) else 0) =
    (Bp z k0 * Bp z k1 * Bp z k2).coeff N := by
  rw [Bp, Bp, Bp, sum_mul_sum, sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun w0 _ => ?_
  rw [sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun w1 _ => ?_
  rw [mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun w2 _ => ?_
  rw [show C (beta z (w0, k0)) * X ^ w0 * (C (beta z (w1, k1)) * X ^ w1) * (C (beta z (w2, k2)) * X ^ w2) =
    C (beta z (w0, k0) * beta z (w1, k1) * beta z (w2, k2)) * X ^ (w0 + w1 + w2) by
      rw [C_mul, C_mul, pow_add, pow_add]; ring, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-- The weight-`(p-1)` part as a sum over the patterns `k`. -/
lemma sigmaA_eq (z : (ZMod p)[X]) :
    ∑ a ∈ Qset p, ∑ b ∈ Qset p, ∑ c ∈ Qset p,
      (if a.1 + b.1 + c.1 = p - 1 ∧ a.2 + b.2 + c.2 = 3 then -(beta z a * beta z b * beta z c) else 0) =
    -∑ k0 ∈ range p, ∑ k1 ∈ range p, ∑ k2 ∈ range p,
      (if k0 + k1 + k2 = 3 then (Bp z k0 * Bp z k1 * Bp z k2).coeff (p - 1) else 0) := by
  simp only [Qset, sum_product]
  rw [sum_reorder6 (range p) (range p)
    (fun w0 k0 w1 k1 w2 k2 => if w0 + w1 + w2 = p - 1 ∧ k0 + k1 + k2 = 3 then
      -(beta z (w0, k0) * beta z (w1, k1) * beta z (w2, k2)) else 0)]
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun k0 _ => sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
  split_ifs with hk
  · rw [← conv3, ← sum_neg_distrib]
    refine sum_congr rfl fun w0 _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w1 _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w2 _ => ?_
    simp only [hk, and_true]
    split_ifs <;> simp
  · simp [hk]

omit hp in
/-- The patterns `k_0 + k_1 + k_2 = 3`. -/
lemma sum_patterns3 {R : Type*} [CommRing R] (f : ℕ → R) :
    ∑ k0 ∈ range 4, ∑ k1 ∈ range 4, ∑ k2 ∈ range 4, (if k0 + k1 + k2 = 3 then f k0 * f k1 * f k2 else 0) =
      f 1 ^ 3 + 6 * (f 0 * f 1 * f 2) + 3 * (f 0 ^ 2 * f 3) := by
  simp [sum_range_succ]; ring

omit hp in
lemma sum_range_restrict {M : Type*} [AddCommMonoid M] {q : ℕ} (hq : 4 ≤ q) (g : ℕ → M)
    (hg : ∀ k, 4 ≤ k → g k = 0) : ∑ k ∈ range q, g k = ∑ k ∈ range 4, g k := by
  refine (sum_subset (range_subset_range.2 hq) fun k hk hk' => hg k ?_).symm
  simp only [mem_range] at hk'; omega

/-- The explicit forms `Z_0 = -1`, `Z_1 = z`, `Z_2 = -X (z^2)'/2`, `Z_3 = X^2 (z^3)''/6`. -/
noncomputable def Zf (z : (ZMod p)[X]) : ℕ → (ZMod p)[X]
  | 0 => C (-1)
  | 1 => z
  | 2 => C (-(2 : ZMod p)⁻¹) * (X * derivative (z ^ 2))
  | 3 => C ((6 : ZMod p)⁻¹) * (X ^ 2 * derivative (derivative (z ^ 3)))
  | _ + 4 => 0

lemma coeff_X_mul_derivative (f : (ZMod p)[X]) (n : ℕ) :
    (X * derivative f).coeff n = (n : ZMod p) * f.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma coeff_X_sq_mul_derivative_derivative (f : (ZMod p)[X]) (n : ℕ) :
    (X ^ 2 * derivative (derivative f)).coeff n = (n : ZMod p) * ((n : ZMod p) - 1) * f.coeff n := by
  rcases n with _ | _ | n
  · simp
  · simp [coeff_X_pow_mul']
  · rw [show n + 1 + 1 = n + 2 by ring, coeff_X_pow_mul, coeff_derivative, coeff_derivative]
    push_cast; ring

lemma natCast_sub_self {w : ℕ} (hw : w ≤ p) : ((p - w : ℕ) : ZMod p) = -(w : ZMod p) := by
  have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.sub_add_cancel hw)
  push_cast at h
  rw [ZMod.natCast_self] at h
  linear_combination h

lemma tmk_Bp (z : (ZMod p)[X]) {k : ℕ} (hk : k < 4) (hp5 : 5 ≤ p) : tmk (Bp z k) = tmk (Zf z k) := by
  rw [tmk_eq_iff, X_pow_dvd_iff]
  intro w hw
  rw [coeff_sub, coeff_Bp z k hw, sub_eq_zero, beta, alpha, ex]
  simp only
  have h1 := factorial_ne_zero (p := p) (n := p - 1 - w) (by omega)
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
  have h3' : ((3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
  push_cast at h2 h3'
  have h3 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3'
  interval_cases k
  · -- `k = 0`
    rw [zeta, pow_zero, Zf, coeff_C, coeff_one]
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h
      have hw1 : p - 1 = (p - 2) + 1 := by omega
      have hf : ((p - 1) ! : ZMod p) = -((p - 2) ! : ZMod p) := by
        rw [hw1, Nat.factorial_succ]; push_cast
        rw [show ((p - 2 : ℕ) : ZMod p) + 1 = ((p - 1 : ℕ) : ZMod p) by
          rw [hw1]; push_cast; ring, natCast_sub_self hp.out.one_le]; push_cast; ring
      have hne := factorial_ne_zero (p := p) (n := p - 2) (by omega)
      simp only [Nat.sub_zero, Nat.add_zero, ite_true, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
      rw [hf]; field_simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · -- `k = 1`
    rw [show p - 2 + 1 - w = p - 1 - w by omega, Zf, zeta, pow_one, Nat.factorial_one, Nat.cast_one, inv_one]
    field_simp
  · -- `k = 2`
    rw [show p - 2 + 2 - w = (p - 1 - w) + 1 by omega, Nat.factorial_succ (p - 1 - w), Zf, coeff_C_mul,
      coeff_X_mul_derivative, zeta]
    push_cast
    rw [show ((p - 1 - w : ℕ) : ZMod p) + 1 = ((p - w : ℕ) : ZMod p) by
      rw [show p - w = (p - 1 - w) + 1 by omega]; push_cast; ring, natCast_sub_self (by omega)]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    field_simp
  · -- `k = 3`
    rw [show p - 2 + 3 - w = (p - 1 - w) + 1 + 1 by omega, Nat.factorial_succ (p - 1 - w + 1),
      Nat.factorial_succ (p - 1 - w), Zf, coeff_C_mul, coeff_X_sq_mul_derivative_derivative, zeta]
    have h6 : ((Nat.factorial 3 : ℕ) : ZMod p) = 6 := by norm_num [Nat.factorial]
    rw [h6]
    push_cast
    rw [show ((p - 1 - w : ℕ) : ZMod p) + 1 = ((p - w : ℕ) : ZMod p) by
      rw [show p - w = (p - 1 - w) + 1 by omega]; push_cast; ring, natCast_sub_self (by omega)]
    field_simp
    ring

/-- The cubic cancellation: `[X^{p-1}] (Z_1^3 + 6 Z_0 Z_1 Z_2 + 3 Z_0^2 Z_3) = 0`. -/
lemma final_cubic (hp5 : 5 ≤ p) (z : (ZMod p)[X]) :
    (Zf z 1 ^ 3 + 6 * (Zf z 0 * Zf z 1 * Zf z 2) + 3 * (Zf z 0 ^ 2 * Zf z 3)).coeff (p - 1) = 0 := by
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
  have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
  push_cast at h2 h3
  simp only [Zf]
  set G := X * (z ^ 2 * derivative z) with hGdef
  have hd2 : derivative (z ^ 2) = C 2 * (z * derivative z) := by
    rw [derivative_pow]; simp; ring
  have hd3 : derivative (z ^ 3) = C 3 * (z ^ 2 * derivative z) := by
    rw [derivative_pow]; simp; ring
  have e2 : (6 : (ZMod p)[X]) * (C (-1) * z * (C (-(2 : ZMod p)⁻¹) * (X * derivative (z ^ 2)))) =
      C ((6 : ZMod p) * (-1) * (-(2 : ZMod p)⁻¹) * 2) * G := by
    rw [hd2, show (6 : (ZMod p)[X]) = C 6 from (map_ofNat C 6).symm]; simp only [C_mul]; ring
  have e3 : (3 : (ZMod p)[X]) * (C (-1) ^ 2 * (C ((6 : ZMod p)⁻¹) * (X ^ 2 * derivative (derivative (z ^ 3))))) =
      C ((3 : ZMod p) * (-1) ^ 2 * (6 : ZMod p)⁻¹) * (X ^ 2 * derivative (derivative (z ^ 3))) := by
    rw [show (3 : (ZMod p)[X]) = C 3 from (map_ofNat C 3).symm]; simp only [C_mul, C_pow]; ring
  have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [natCast_sub_self hp.out.one_le]; simp
  have hG : G.coeff (p - 1) * 3 = -(z ^ 3).coeff (p - 1) := by
    have := coeff_X_mul_derivative (z ^ 3) (p - 1)
    rw [hd3, show X * (C 3 * (z ^ 2 * derivative z)) = C 3 * G by rw [hGdef]; ring, coeff_C_mul, hc] at this
    linear_combination this
  rw [e2, e3, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_sq_mul_derivative_derivative, hc]
  have k2 : (6 : ZMod p) * (-1) * (-(2 : ZMod p)⁻¹) * 2 = 6 := by field_simp
  have k3 : (3 : ZMod p) * (-1) ^ 2 * (6 : ZMod p)⁻¹ = 2⁻¹ := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; field_simp
  rw [k2, k3]
  linear_combination (2 : ZMod p) * hG + (z ^ 3).coeff (p - 1) * inv_mul_cancel₀ h2

/-- The weight-`(p-1)` part vanishes. -/
lemma sigmaA_zero (hp5 : 5 ≤ p) (hz : X ^ 2 ∣ z) :
    ∑ a ∈ Qset p, ∑ b ∈ Qset p, ∑ c ∈ Qset p,
      (if a.1 + b.1 + c.1 = p - 1 ∧ a.2 + b.2 + c.2 = 3 then -(beta z a * beta z b * beta z c) else 0) = 0 := by
  rw [sigmaA_eq, neg_eq_zero,
    sum_range_restrict (by omega) _ (fun k0 hk0 => sum_eq_zero fun k1 _ => sum_eq_zero fun k2 _ =>
      ite_eq_right (by omega))]
  rw [sum_congr rfl fun k0 _ => sum_range_restrict (by omega) _ (fun k1 hk1 => sum_eq_zero fun k2 _ =>
      ite_eq_right (by omega))]
  rw [sum_congr rfl fun k0 _ => sum_congr rfl fun k1 _ => sum_range_restrict (by omega) _ (fun k2 hk2 =>
      ite_eq_right (by omega))]
  have hrep : ∀ k0 ∈ range 4, ∀ k1 ∈ range 4, ∀ k2 ∈ range 4,
      (if k0 + k1 + k2 = 3 then (Bp z k0 * Bp z k1 * Bp z k2).coeff (p - 1) else 0) =
      (if k0 + k1 + k2 = 3 then Zf z k0 * Zf z k1 * Zf z k2 else 0).coeff (p - 1) := by
    intro k0 hk0 k1 hk1 k2 hk2
    split_ifs
    · refine coeff_eq_of_tmk_eq ?_ (by omega)
      simp only [map_mul, tmk_Bp z (mem_range.1 hk0) hp5, tmk_Bp z (mem_range.1 hk1) hp5,
        tmk_Bp z (mem_range.1 hk2) hp5]
    · simp
  rw [sum_congr rfl fun k0 hk0 => sum_congr rfl fun k1 hk1 => sum_congr rfl fun k2 hk2 =>
    hrep k0 hk0 k1 hk1 k2 hk2]
  simp only [← finsetSum_coeff]
  rw [sum_patterns3]
  exact final_cubic hp5 z

/-! ### The boundary part -/

omit hp in
lemma sum_reorder4 {M : Type*} [AddCommMonoid M] (s t : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ w0 ∈ s, ∑ k0 ∈ t, ∑ w1 ∈ s, ∑ k1 ∈ t, f w0 k0 w1 k1 =
      ∑ k0 ∈ t, ∑ k1 ∈ t, ∑ w0 ∈ s, ∑ w1 ∈ s, f w0 k0 w1 k1 := by
  calc _ = ∑ k0 ∈ t, ∑ w0 ∈ s, ∑ w1 ∈ s, ∑ k1 ∈ t, f w0 k0 w1 k1 := sum_comm
    _ = ∑ k0 ∈ t, ∑ w0 ∈ s, ∑ k1 ∈ t, ∑ w1 ∈ s, f w0 k0 w1 k1 :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- The truncation `∑_{w < p} ζ_{k,w} X^w` of `z^k`. -/
noncomputable def Tp (z : (ZMod p)[X]) (k : ℕ) : (ZMod p)[X] := ∑ w ∈ range p, C (zeta z k w) * X ^ w

lemma tmk_Tp (z : (ZMod p)[X]) (k : ℕ) : tmk (Tp z k) = tmk (z ^ k) := by
  rw [tmk_eq_iff, X_pow_dvd_iff]
  intro w hw
  rw [coeff_sub, Tp, finsetSum_coeff, sum_eq_single w, coeff_C_mul_X_pow, ite_eq_left rfl, zeta, sub_self]
  · intro v _ hv; rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hv)]
  · intro h; exact absurd (mem_range.2 hw) h

lemma conv2 (z : (ZMod p)[X]) (k0 k1 : ℕ) {N : ℕ} (hN : N < p) :
    ∑ w0 ∈ range p, ∑ w1 ∈ range p, (if w0 + w1 = N then zeta z k0 w0 * zeta z k1 w1 else 0) =
      (z ^ (k0 + k1)).coeff N := by
  have hT : tmk (Tp z k0 * Tp z k1) = tmk (z ^ k0 * z ^ k1) := by rw [map_mul, map_mul, tmk_Tp, tmk_Tp]
  rw [pow_add, ← coeff_eq_of_tmk_eq hT hN, Tp, Tp, sum_mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun w0 _ => ?_
  rw [finsetSum_coeff]
  refine sum_congr rfl fun w1 _ => ?_
  rw [show C (zeta z k0 w0) * X ^ w0 * (C (zeta z k1 w1) * X ^ w1) =
    C (zeta z k0 w0 * zeta z k1 w1) * X ^ (w0 + w1) by rw [C_mul, pow_add]; ring, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-- The inner sum of the boundary part, termwise. -/
lemma inner_term (hz : X ^ 2 ∣ z) {u v : ℕ × ℕ} (hu : u ∈ Qset p) (hv : v ∈ Qset p)
    (hw : u.1 + v.1 = p - 1) (hk : u.2 + v.2 = 2) :
    alpha z u * alpha z v * (-1) ^ ex p v =
      (-1) ^ v.2 * ((u.2 ! : ZMod p)⁻¹ * (v.2 ! : ZMod p)⁻¹) * (zeta z u.2 u.1 * zeta z v.2 v.1) := by
  by_cases hζ : zeta z u.2 u.1 = 0 ∨ zeta z v.2 v.1 = 0
  · rcases hζ with h | h <;> simp [alpha, h]
  rw [not_or] at hζ
  obtain ⟨su1, su2⟩ := zeta_support hz hζ.1
  simp only [Qset, mem_product, mem_range] at hu hv
  have r := factorial_mul_factorial_reflect (p := p) (a := u.1) (by omega)
  rw [show p - 1 - u.1 = v.1 by omega] at r
  have hex : ex p v + 1 = u.1 + v.2 := by simp only [ex]; rcases Nat.eq_zero_or_pos u.1 with h | h <;> omega
  have hu1 := factorial_ne_zero (p := p) (n := u.1) (by omega)
  have hv1 := factorial_ne_zero (p := p) (n := v.1) (by omega)
  rw [alpha, alpha, show p - 1 - u.1 = v.1 by omega, show p - 1 - v.1 = u.1 by omega]
  have key : (-1 : ZMod p) ^ ex p v = (-1) ^ v.2 * ((u.1 ! : ZMod p) * (v.1 ! : ZMod p)) := by
    rw [r, ← pow_add, show v.2 + (u.1 + 1) = ex p v + 2 by omega, pow_add]; norm_num
  rw [key]
  field_simp

/-- The inner sum `∑_{u,v} α_u α_v (-1)^{e_v}` over `w_u + w_v = p - 1`, `k_u + k_v = 2` vanishes. -/
lemma inner_zero (hp5 : 5 ≤ p) (hz : X ^ 2 ∣ z) :
    ∑ u ∈ Qset p, ∑ v ∈ Qset p,
      (if u.1 + v.1 = p - 1 ∧ u.2 + v.2 = 2 then alpha z u * alpha z v * (-1) ^ ex p v else 0) = 0 := by
  have h1 : ∀ u ∈ Qset p, ∀ v ∈ Qset p,
      (if u.1 + v.1 = p - 1 ∧ u.2 + v.2 = 2 then alpha z u * alpha z v * (-1) ^ ex p v else 0) =
      (if u.1 + v.1 = p - 1 ∧ u.2 + v.2 = 2 then
        (-1) ^ v.2 * ((u.2 ! : ZMod p)⁻¹ * (v.2 ! : ZMod p)⁻¹) * (zeta z u.2 u.1 * zeta z v.2 v.1) else 0) := by
    intro u hu v hv
    split_ifs with h
    · exact inner_term hz hu hv h.1 h.2
    · rfl
  rw [sum_congr rfl fun u hu => sum_congr rfl fun v hv => h1 u hu v hv]
  simp only [Qset, sum_product]
  rw [sum_reorder4 (range p) (range p) (fun w0 k0 w1 k1 => if w0 + w1 = p - 1 ∧ k0 + k1 = 2 then
    (-1) ^ k1 * ((k0 ! : ZMod p)⁻¹ * (k1 ! : ZMod p)⁻¹) * (zeta z k0 w0 * zeta z k1 w1) else 0)]
  have h2 : ∀ k0 k1 : ℕ, ∑ w0 ∈ range p, ∑ w1 ∈ range p,
      (if w0 + w1 = p - 1 ∧ k0 + k1 = 2 then
        (-1) ^ k1 * ((k0 ! : ZMod p)⁻¹ * (k1 ! : ZMod p)⁻¹) * (zeta z k0 w0 * zeta z k1 w1) else 0) =
      if k0 + k1 = 2 then (-1) ^ k1 * ((k0 ! : ZMod p)⁻¹ * (k1 ! : ZMod p)⁻¹) * (z ^ 2).coeff (p - 1)
      else 0 := by
    intro k0 k1
    split_ifs with hk
    · rw [← hk, ← conv2 z k0 k1 (by omega), mul_sum]
      refine sum_congr rfl fun w0 _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun w1 _ => ?_
      simp only [hk, and_true]
      split_ifs <;> simp
    · simp [hk]
  simp only [h2]
  rw [sum_range_restrict (by omega) _ (fun k0 hk0 => sum_eq_zero fun k1 _ => ite_eq_right (by omega)),
    sum_congr rfl fun k0 _ => sum_range_restrict (by omega) _ (fun k1 hk1 => ite_eq_right (by omega))]
  simp [sum_range_succ]
  have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
  push_cast at h2'
  field_simp
  ring

lemma alpha_pt : alpha z (p - 1, 1) = z.coeff (p - 1) := by
  simp [alpha, zeta]

lemma ex_pt : ex p (p - 1, 1) = 0 := by
  have := hp.out.two_le; simp only [ex]; omega

lemma pt_mem (hp5 : 5 ≤ p) : (p - 1, 1) ∈ Qset p := by
  simp only [Qset, mem_product, mem_range]; omega

lemma ex_ne_zero (hp5 : 5 ≤ p) (hz : X ^ 2 ∣ z) {a : ℕ × ℕ} (ha : a ∈ Qset p) (hα : alpha z a ≠ 0)
    (hne : a ≠ (p - 1, 1)) : ex p a ≠ 0 := by
  obtain ⟨s1, s2⟩ := alpha_support hz hα
  simp only [Qset, mem_product, mem_range] at ha
  intro h
  simp only [ex] at h
  apply hne
  rcases Nat.eq_zero_or_pos a.2 with h' | h'
  · have := s2 h'; omega
  · have h1 : a.2 = 1 := by omega
    have h2 : a.1 = p - 1 := by omega
    exact Prod.ext h2 h1

lemma boundary1_zero (hp5 : 5 ≤ p) (hz : X ^ 2 ∣ z) :
    ∑ a ∈ Qset p, ∑ b ∈ Qset p, ∑ c ∈ Qset p,
      (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
        alpha z a * alpha z b * alpha z c * (if ex p a = 0 then (-1) ^ ex p c else 0) else 0) = 0 := by
  rw [sum_eq_single (p - 1, 1)]
  · rw [alpha_pt, ex_pt]
    calc _ = z.coeff (p - 1) * ∑ b ∈ Qset p, ∑ c ∈ Qset p,
          (if b.1 + c.1 = p - 1 ∧ b.2 + c.2 = 2 then alpha z b * alpha z c * (-1) ^ ex p c else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun c _ => ?_
          have : (p - 1 + b.1 + c.1 = 2 * (p - 1) ∧ 1 + b.2 + c.2 = 3) ↔ (b.1 + c.1 = p - 1 ∧ b.2 + c.2 = 2) := by
            constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
          simp only [this, ite_true]
          split_ifs <;> ring
      _ = 0 := by rw [inner_zero hp5 hz, mul_zero]
  · intro a ha hne
    refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    by_cases hα : alpha z a = 0
    · simp [hα]
    · simp [ex_ne_zero hp5 hz ha hα hne]
  · intro h; exact absurd (pt_mem hp5) h

lemma boundary2_zero (hp5 : 5 ≤ p) (hz : X ^ 2 ∣ z) :
    ∑ a ∈ Qset p, ∑ b ∈ Qset p, ∑ c ∈ Qset p,
      (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
        alpha z a * alpha z b * alpha z c * (0 ^ ex p b * (-1) ^ ex p c) else 0) = 0 := by
  have h : ∀ a ∈ Qset p, ∑ b ∈ Qset p, ∑ c ∈ Qset p,
      (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
        alpha z a * alpha z b * alpha z c * (0 ^ ex p b * (-1) ^ ex p c) else 0) =
      z.coeff (p - 1) * ∑ c ∈ Qset p,
        (if a.1 + c.1 = p - 1 ∧ a.2 + c.2 = 2 then alpha z a * alpha z c * (-1) ^ ex p c else 0) := by
    intro a _
    rw [sum_eq_single (p - 1, 1)]
    · rw [alpha_pt, ex_pt, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      have : (a.1 + (p - 1) + c.1 = 2 * (p - 1) ∧ a.2 + 1 + c.2 = 3) ↔ (a.1 + c.1 = p - 1 ∧ a.2 + c.2 = 2) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
      simp only [this]
      split_ifs <;> simp; ring
    · intro b hb hne
      refine sum_eq_zero fun c _ => ?_
      by_cases hα : alpha z b = 0
      · simp [hα]
      · simp [zero_pow (ex_ne_zero hp5 hz hb hα hne)]
    · intro h; exact absurd (pt_mem hp5) h
  rw [sum_congr rfl h, ← mul_sum, inner_zero hp5 hz, mul_zero]

lemma boundary3_zero (hp5 : 5 ≤ p) (hz : X ^ 2 ∣ z) :
    ∑ a ∈ Qset p, ∑ b ∈ Qset p, ∑ c ∈ Qset p,
      (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
        alpha z a * alpha z b * alpha z c * ((-1) ^ ex p b * 0 ^ ex p c) else 0) = 0 := by
  have h : ∀ a ∈ Qset p, ∀ b ∈ Qset p, ∑ c ∈ Qset p,
      (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
        alpha z a * alpha z b * alpha z c * ((-1) ^ ex p b * 0 ^ ex p c) else 0) =
      z.coeff (p - 1) *
        (if a.1 + b.1 = p - 1 ∧ a.2 + b.2 = 2 then alpha z a * alpha z b * (-1) ^ ex p b else 0) := by
    intro a _ b _
    rw [sum_eq_single (p - 1, 1)]
    · rw [alpha_pt, ex_pt]
      have : (a.1 + b.1 + (p - 1) = 2 * (p - 1) ∧ a.2 + b.2 + 1 = 3) ↔ (a.1 + b.1 = p - 1 ∧ a.2 + b.2 = 2) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
      simp only [this]
      split_ifs <;> simp; ring
    · intro c hc hne
      by_cases hα : alpha z c = 0
      · simp [hα]
      · simp [zero_pow (ex_ne_zero hp5 hz hc hα hne)]
    · intro h; exact absurd (pt_mem hp5) h
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => h a ha b hb]
  simp only [← mul_sum]
  rw [inner_zero hp5 hz, mul_zero]

/-- The weight-`2(p-1)` (boundary) part vanishes. -/
lemma sigmaB_zero (hp5 : 5 ≤ p) (hz : X ^ 2 ∣ z) :
    ∑ a ∈ Qset p, ∑ b ∈ Qset p, ∑ c ∈ Qset p,
      (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
        -(alpha z a * alpha z b * alpha z c * Bt a b c) else 0) = 0 := by
  have h : ∀ a b c : ℕ × ℕ,
      (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
        -(alpha z a * alpha z b * alpha z c * Bt a b c) else 0) =
      -((if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
          alpha z a * alpha z b * alpha z c * (if ex p a = 0 then (-1) ^ ex p c else 0) else 0) +
        (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
          alpha z a * alpha z b * alpha z c * (0 ^ ex p b * (-1) ^ ex p c) else 0) +
        (if a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3 then
          alpha z a * alpha z b * alpha z c * ((-1) ^ ex p b * 0 ^ ex p c) else 0)) := by
    intro a b c
    by_cases hC : a.1 + b.1 + c.1 = 2 * (p - 1) ∧ a.2 + b.2 + c.2 = 3
    · simp only [ite_eq_left hC, Bt]; ring
    · simp only [ite_eq_right hC]; ring
  simp only [h, sum_neg_distrib, sum_add_distrib]
  rw [boundary1_zero hp5 hz, boundary2_zero hp5 hz, boundary3_zero hp5 hz]
  simp

/-- **The main computation**: `Σ = 0` for every `z` with `X^2 ∣ z`. -/
theorem SigmaZ_eq_zero (hp5 : 5 ≤ p) (hz : X ^ 2 ∣ z) : SigmaZ z = 0 := by
  rw [SigmaZ_eq hz]
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => term_eq hp5 hz ha hb hc]
  simp only [sum_add_distrib]
  rw [sigmaA_zero hp5 hz, sigmaB_zero hp5 hz, add_zero]

end Main

/-! ### Group ring basics -/

/-- The augmentation `ω`. -/
noncomputable def aug : AddMonoidAlgebra (ZMod p) (ZMod p) →ₐ[ZMod p] ZMod p :=
  AddMonoidAlgebra.lift (ZMod p) (ZMod p) (ZMod p) 1

lemma aug_apply (a : AddMonoidAlgebra (ZMod p) (ZMod p)) : aug a = ∑ s, a.coeff s := by
  rw [aug, AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · simp
  · simp

lemma sum_single_coeff (a : AddMonoidAlgebra (ZMod p) (ZMod p)) :
    ∑ s, AddMonoidAlgebra.single s (a.coeff s) = a := by
  ext e
  rw [AddMonoidAlgebra.coeff_sum]
  simp [AddMonoidAlgebra.coeff_single]

/-- Frobenius: `a^p = ω(a)` in `𝔽_p[C_p]`. -/
lemma pow_p_eq (a : AddMonoidAlgebra (ZMod p) (ZMod p)) :
    a ^ p = AddMonoidAlgebra.single 0 (∑ s, a.coeff s) := by
  have hinj : Function.Injective (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod p))) := by
    intro x y h
    have := congrArg (fun f : AddMonoidAlgebra (ZMod p) (ZMod p) => f.coeff 0) h
    simpa [AddMonoidAlgebra.coe_algebraMap] using this
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod p)) p := charP_of_injective_algebraMap hinj p
  conv_lhs => rw [← sum_single_coeff a]
  rw [sum_pow_char, show AddMonoidAlgebra.single (0 : ZMod p) (∑ s, a.coeff s) =
    AddMonoidAlgebra.singleAddHom (0 : ZMod p) (∑ s, a.coeff s) from rfl, map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [AddMonoidAlgebra.singleAddHom_apply, AddMonoidAlgebra.single_pow, ZMod.pow_card, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

/-- The coefficients of `Ψ` evaluated at `c`. -/
lemma eval_coeff_cGen_pow' (c : AddMonoidAlgebra (ZMod p) (ZMod p)) (k : ℕ) (e : ZMod p) :
    MvPolynomial.eval (fun d => c.coeff d) ((cGen p ^ k).coeff e) = (c ^ k).coeff e := by
  have hmap : AddMonoidAlgebra.mapRingHom (ZMod p) (MvPolynomial.eval (fun d => c.coeff d)) (cGen p) = c := by
    rw [cGen, map_sum]
    conv_rhs => rw [← sum_single_coeff c]
    simp
  rw [← AddMonoidAlgebra.coeff_mapRingHom, map_pow, hmap]

/-- The number `|S_j|` of elements with label `j`. -/
def kk (part : ZMod p → Fin 3) (j : Fin 3) : ℕ := #{x | part x = j}

/-- The sum `s(S_j)` of the elements with label `j`. -/
def ss (part : ZMod p → Fin 3) (j : Fin 3) : ZMod p := ∑ x ∈ ({x | part x = j} : Finset (ZMod p)), x

/-- The summand of `6 Ψ(c)`: `G_c(k, s) = (k-1)! (ω^k - [P^{-s}] c^k)`. -/
noncomputable def Gc (c : AddMonoidAlgebra (ZMod p) (ZMod p)) (k : ℕ) (s : ZMod p) : ZMod p :=
  ((k - 1)! : ZMod p) * ((∑ x, c.coeff x) ^ k - (c ^ k).coeff (-s))

lemma six_PsiEval (hp5 : 5 ≤ p) (c : AddMonoidAlgebra (ZMod p) (ZMod p)) :
    6 * PsiEval p c = ∑ part ∈ univ.filter (fun part : ZMod p → Fin 3 => Function.Surjective part),
      ∏ j : Fin 3, Gc c (kk part j) (ss part j) := by
  have h6 : (6 : ZMod p) ≠ 0 := by
    have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
    push_cast at h2 h3
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [PsiEval, PsiPoly, map_mul, MvPolynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ h6, one_mul, map_sum]
  refine sum_congr rfl fun part _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.eval_C, fS, map_sub, map_pow, eval_coeff_cGen_pow', Gc, kk, ss]
  congr 2
  simp [omegaPoly]

/-! ### Counting ordered partitions -/

omit hp in
lemma card_maps_fin3 {α : Type*} [Fintype α] [DecidableEq α] (k1 k2 : ℕ) :
    #{l : α → Fin 3 | #{x | l x = 0} = k1 ∧ #{x | l x = 1} = k2} =
      (Fintype.card α).choose k1 * (Fintype.card α - k1).choose k2 := by
  set T := (powersetCard k1 (univ : Finset α)).sigma (fun A => powersetCard k2 (univ \ A)) with hT
  have hcardT : #T = (Fintype.card α).choose k1 * (Fintype.card α - k1).choose k2 := by
    rw [hT, card_sigma, sum_congr rfl (g := fun _ => (Fintype.card α - k1).choose k2), sum_const,
      card_powersetCard, card_univ, smul_eq_mul]
    intro A hA
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ A), card_univ, (mem_powersetCard.1 hA).2]
  have hfin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have key : ∀ A B : Finset α, (∀ x ∈ B, x ∉ A) →
      (univ.filter (fun x => (if x ∈ A then (0 : Fin 3) else if x ∈ B then 1 else 2) = 0) = A ∧
       univ.filter (fun x => (if x ∈ A then (0 : Fin 3) else if x ∈ B then 1 else 2) = 1) = B) := by
    intro A B hdisj
    constructor
    · ext x
      by_cases hx : x ∈ A
      · simp [hx]
      · by_cases hxB : x ∈ B <;> simp [hx, hxB]
    · ext x
      by_cases hx : x ∈ A
      · have hxB : x ∉ B := fun h => hdisj x h hx
        simp [hx, hxB]
      · by_cases hxB : x ∈ B <;> simp [hx, hxB]
  rw [← hcardT]
  refine card_nbij' (fun l => ⟨univ.filter (fun x => l x = 0), univ.filter (fun x => l x = 1)⟩)
    (fun AB x => if x ∈ AB.1 then 0 else if x ∈ AB.2 then 1 else 2) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hl
    simp only [hT, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ, true_and]
    refine ⟨hl.1, ?_, hl.2⟩
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp [hx]
  · rintro ⟨A, B⟩ hAB
    simp only [hT, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ, true_and] at hAB
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    obtain ⟨h1, h2⟩ := key A B fun x hx => (mem_sdiff.1 (hAB.2.1 hx)).2
    exact ⟨by rw [h1, hAB.1], by rw [h2, hAB.2.2]⟩
  · intro l _
    funext x
    simp only [mem_filter, mem_univ, true_and]
    rcases hfin (l x) with h | h | h <;> simp [h]
  · rintro ⟨A, B⟩ hAB
    simp only [hT, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ, true_and] at hAB
    obtain ⟨h1, h2⟩ := key A B fun x hx => (mem_sdiff.1 (hAB.2.1 hx)).2
    simp only [h1, h2]

lemma sum_kk (part : ZMod p → Fin 3) : ∑ j, kk part j = p := by
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod p))) (t := univ) (f := part)
    (fun _ _ => mem_univ _)
  rw [card_univ, ZMod.card] at this
  exact this.symm

lemma sum_univ_zmod (hp2 : p ≠ 2) : ∑ x : ZMod p, x = 0 := by
  have h : ∑ x : ZMod p, x = ∑ x : ZMod p, -x := (Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => by simp)).symm
  rw [sum_neg_distrib] at h
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by have := hp.out.two_le; omega)
  push_cast at h2
  have : (2 : ZMod p) * ∑ x : ZMod p, x = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left h2

lemma sum_ss (hp2 : p ≠ 2) (part : ZMod p → Fin 3) : ∑ j, ss part j = 0 := by
  simp only [ss]
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _), sum_univ_zmod hp2]

/-- The size vectors `(k_1, k_2)` of three nonempty parts. -/
def Kset (p : ℕ) : Finset (ℕ × ℕ) :=
  ((range p) ×ˢ (range p)).filter (fun k => 1 ≤ k.1 ∧ 1 ≤ k.2 ∧ k.1 + k.2 < p)

/-- Sizes and block sums of the first two parts. -/
def phi (part : ZMod p → Fin 3) : (ℕ × ℕ) × (ZMod p × ZMod p) :=
  ((kk part 0, kk part 1), (ss part 0, ss part 1))

/-- `N_k(s)`: the number of ordered partitions with sizes `k` and block sums `s`. -/
def Ncount (k : ℕ × ℕ) (s : ZMod p × ZMod p) : ℕ := #{part : ZMod p → Fin 3 | phi part = (k, s)}

lemma surj_of_kk {part : ZMod p → Fin 3} (h : ∀ j, 1 ≤ kk part j) : Function.Surjective part := by
  intro j
  obtain ⟨x, hx⟩ := card_pos.1 (h j)
  exact ⟨x, (mem_filter.1 hx).2⟩

lemma decomp (hp2 : p ≠ 2) (G : ℕ → ZMod p → ZMod p) :
    ∑ part ∈ univ.filter (fun part : ZMod p → Fin 3 => Function.Surjective part),
      ∏ j : Fin 3, G (kk part j) (ss part j) =
    ∑ k ∈ Kset p, ∑ s : ZMod p × ZMod p,
      (Ncount k s : ZMod p) * (G k.1 s.1 * G k.2 s.2 * G (p - k.1 - k.2) (-(s.1 + s.2))) := by
  have hmaps : ∀ part ∈ univ.filter (fun part : ZMod p → Fin 3 => Function.Surjective part),
      phi part ∈ Kset p ×ˢ (univ : Finset (ZMod p × ZMod p)) := by
    intro part hpart
    have hs := (mem_filter.1 hpart).2
    have hk : ∀ j, 1 ≤ kk part j := fun j => by
      obtain ⟨x, hx⟩ := hs j
      exact card_pos.2 ⟨x, by simp [hx]⟩
    have h3 := sum_kk part
    rw [Fin.sum_univ_three] at h3
    have := hk 0; have := hk 1; have := hk 2
    simp only [phi, Kset, mem_product, mem_filter, mem_range, mem_univ, and_true]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps, sum_product]
  refine sum_congr rfl fun k hk => sum_congr rfl fun s _ => ?_
  simp only [Kset, mem_filter, mem_product, mem_range] at hk
  have hfib : (univ.filter (fun part : ZMod p → Fin 3 => Function.Surjective part)).filter
      (fun part => phi part = (k, s)) = univ.filter (fun part => phi part = (k, s)) := by
    ext part
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    simp only [phi, Prod.ext_iff] at h
    have h3 := sum_kk part
    rw [Fin.sum_univ_three] at h3
    have hfin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    exact surj_of_kk fun j => by rcases hfin j with rfl | rfl | rfl <;> omega
  rw [hfib, sum_congr rfl (g := fun _ => G k.1 s.1 * G k.2 s.2 * G (p - k.1 - k.2) (-(s.1 + s.2))), sum_const,
    nsmul_eq_mul, Ncount]
  intro part hpart
  simp only [mem_filter, mem_univ, true_and, phi, Prod.ext_iff] at hpart
  have h3 := sum_kk part
  have h4 := sum_ss hp2 part
  rw [Fin.sum_univ_three] at h3 h4
  rw [Fin.prod_univ_three, hpart.1.1, hpart.1.2, hpart.2.1, hpart.2.2,
    show kk part 2 = p - k.1 - k.2 by omega,
    show ss part 2 = -(s.1 + s.2) by rw [← hpart.2.1, ← hpart.2.2]; linear_combination h4]

/-! ### The affine relabelling -/

/-- The affine bijection `y ↦ a y + b`. -/
def affPerm (a b : ZMod p) (ha : a ≠ 0) : Equiv.Perm (ZMod p) where
  toFun y := a * y + b
  invFun x := a⁻¹ * (x - b)
  left_inv y := by field_simp; ring
  right_inv x := by field_simp; ring

lemma filter_comp_symm (σ : Equiv.Perm (ZMod p)) (part : ZMod p → Fin 3) (j : Fin 3) :
    (univ.filter (fun x => part (σ.symm x) = j)) = (univ.filter (fun y => part y = j)).map σ.toEmbedding := by
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h; exact ⟨σ.symm x, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; simpa using hy

lemma phi_comp (a b : ZMod p) (ha : a ≠ 0) (part : ZMod p → Fin 3) :
    phi (part ∘ (affPerm a b ha).symm) =
      ((kk part 0, kk part 1), (a * ss part 0 + b * (kk part 0 : ZMod p), a * ss part 1 + b * (kk part 1 : ZMod p))) := by
  have hkk : ∀ j, kk (part ∘ (affPerm a b ha).symm) j = kk part j := by
    intro j
    simp only [kk, Function.comp_apply]
    rw [filter_comp_symm, card_map]
  have hss : ∀ j, ss (part ∘ (affPerm a b ha).symm) j = a * ss part j + b * (kk part j : ZMod p) := by
    intro j
    simp only [ss, kk, Function.comp_apply]
    rw [filter_comp_symm, sum_map]
    simp only [Equiv.coe_toEmbedding, affPerm, Equiv.coe_fn_mk]
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (b : ZMod p)]
  simp only [phi, hkk, hss]

lemma Ncount_affine (k : ℕ × ℕ) (s : ZMod p × ZMod p) (a b : ZMod p) (ha : a ≠ 0) :
    Ncount k (a * s.1 + b * (k.1 : ZMod p), a * s.2 + b * (k.2 : ZMod p)) = Ncount k s := by
  symm
  refine card_nbij' (fun part => part ∘ (affPerm a b ha).symm) (fun part => part ∘ (affPerm a b ha))
    ?_ ?_ ?_ ?_
  · intro part hpart
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hpart ⊢
    rw [phi_comp]
    simp only [phi, Prod.ext_iff] at hpart
    simp only [hpart.1.1, hpart.1.2, hpart.2.1, hpart.2.2]
  · intro part hpart
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hpart ⊢
    have h := phi_comp a b ha (part ∘ affPerm a b ha)
    rw [show (part ∘ affPerm a b ha) ∘ (affPerm a b ha).symm = part by
      funext x; simp, hpart] at h
    simp only [Prod.ext_iff] at h
    simp only [phi, Prod.ext_iff]
    refine ⟨⟨h.1.1.symm, h.1.2.symm⟩, ?_, ?_⟩
    · have := h.2.1; rw [← h.1.1] at this
      exact (mul_left_cancel₀ ha (by linear_combination this)).symm
    · have := h.2.2; rw [← h.1.2] at this
      exact (mul_left_cancel₀ ha (by linear_combination this)).symm
  · intro part _; funext x; simp
  · intro part _; funext x; simp

/-! ### `N_k` is two-valued -/

lemma kk_cast_ne_zero {k : ℕ × ℕ} (hk : k ∈ Kset p) : (k.1 : ZMod p) ≠ 0 ∧ (k.2 : ZMod p) ≠ 0 := by
  simp only [Kset, mem_filter, mem_product, mem_range] at hk
  exact ⟨natCast_ne_zero (by omega) (by omega), natCast_ne_zero (by omega) (by omega)⟩

lemma Ncount_eq {k : ℕ × ℕ} (hk : k ∈ Kset p) (s : ZMod p × ZMod p) :
    Ncount k s = if (∃ t : ZMod p, s = (t * k.1, t * k.2)) then Ncount k ((0, 0) : ZMod p × ZMod p) else Ncount k ((1, 0) : ZMod p × ZMod p) := by
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have := Ncount_affine k (0, 0) 1 t one_ne_zero
    simp only [mul_zero, zero_add] at this
    exact this
  · set b := s.2 / (k.2 : ZMod p)
    set a := s.1 - b * k.1
    have ha : a ≠ 0 := by
      intro ha
      apply h
      refine ⟨b, ?_⟩
      ext
      · linear_combination ha
      · simp only [b]; field_simp
    have := Ncount_affine k ((1, 0) : ZMod p × ZMod p) a b ha
    have hs : (a * ((1, 0) : ZMod p × ZMod p).1 + b * (k.1 : ZMod p),
        a * ((1, 0) : ZMod p × ZMod p).2 + b * (k.2 : ZMod p)) = s := by
      ext
      · simp only [a]; ring
      · simp only [b, mul_zero, zero_add]; field_simp
    rw [hs] at this
    exact this

lemma sum_Ncount (k : ℕ × ℕ) :
    ∑ s : ZMod p × ZMod p, Ncount k s = #{part : ZMod p → Fin 3 | kk part 0 = k.1 ∧ kk part 1 = k.2} := by
  rw [card_eq_sum_card_fiberwise (f := fun part => (ss part 0, ss part 1)) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun s _ => ?_
  rw [Ncount, filter_filter]
  congr 1
  ext part
  simp [phi, Prod.ext_iff, and_assoc]

/-- `B_k (v_k - u_k) ≡ -1`. -/
lemma count_rel {k : ℕ × ℕ} (hk : k ∈ Kset p) :
    ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p)) * ((k.1 ! * k.2 ! * (p - k.1 - k.2) ! : ℕ) : ZMod p) = -1 := by
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  set v := Ncount k ((0, 0) : ZMod p × ZMod p)
  set u := Ncount k ((1, 0) : ZMod p × ZMod p)
  -- the line has `p` points
  have hline : #(univ.filter (fun s : ZMod p × ZMod p => ∃ t : ZMod p, s = (t * k.1, t * k.2))) = p := by
    have : univ.filter (fun s : ZMod p × ZMod p => ∃ t : ZMod p, s = (t * k.1, t * k.2)) =
        univ.image (fun t : ZMod p => (t * k.1, t * k.2)) := by
      ext s; simp [eq_comm]
    rw [this, card_image_of_injective, card_univ, ZMod.card]
    intro t t' h
    simp only [Prod.mk.injEq] at h
    exact mul_right_cancel₀ hk2 h.2
  have hcomp : #(univ.filter (fun s : ZMod p × ZMod p => ¬∃ t : ZMod p, s = (t * k.1, t * k.2))) = p * p - p := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod p × ZMod p)))
      (fun s : ZMod p × ZMod p => ∃ t : ZMod p, s = (t * k.1, t * k.2))
    rw [hline, card_univ, Fintype.card_prod, ZMod.card] at this
    omega
  have htot : ∑ s : ZMod p × ZMod p, Ncount k s = p * v + (p * p - p) * u := by
    rw [sum_congr rfl fun s _ => Ncount_eq hk s, sum_ite, sum_const, sum_const, hline, hcomp, smul_eq_mul,
      smul_eq_mul]
  have hcount : #{part : ZMod p → Fin 3 | kk part 0 = k.1 ∧ kk part 1 = k.2} * (k.1 ! * k.2 ! * (p - k.1 - k.2) !) =
      p ! := by
    have h := card_maps_fin3 (α := ZMod p) k.1 k.2
    rw [ZMod.card] at h
    have h' : #{part : ZMod p → Fin 3 | kk part 0 = k.1 ∧ kk part 1 = k.2} = p.choose k.1 * (p - k.1).choose k.2 := by
      rw [← h]; rfl
    rw [h']
    have e1 := Nat.choose_mul_factorial_mul_factorial (show k.2 ≤ p - k.1 by omega)
    have e2 := Nat.choose_mul_factorial_mul_factorial (show k.1 ≤ p by omega)
    rw [show p - k.1 - k.2 = p - k.1 - k.2 from rfl] at e1
    calc p.choose k.1 * (p - k.1).choose k.2 * (k.1 ! * k.2 ! * (p - k.1 - k.2)!)
        = p.choose k.1 * k.1 ! * ((p - k.1).choose k.2 * k.2 ! * (p - k.1 - k.2)!) := by ring
      _ = p ! := by rw [e1, e2]
  rw [← sum_Ncount, htot] at hcount
  have hp1 := hp.out.one_le
  have hfac : p ! = p * (p - 1) ! := (Nat.mul_factorial_pred (by omega)).symm
  rw [hfac, show p * p - p = p * (p - 1) by rw [Nat.mul_sub_one], mul_assoc,
    ← mul_add, mul_assoc] at hcount
  have hc := Nat.eq_of_mul_eq_mul_left (by omega) hcount
  have hc' := congrArg (Nat.cast : ℕ → ZMod p) hc
  push_cast at hc'
  rw [ZMod.wilsons_lemma, natCast_sub_self hp1] at hc'
  push_cast
  linear_combination hc'

/-! ### The plane part -/

lemma sum_coeff_neg (a : AddMonoidAlgebra (ZMod p) (ZMod p)) (e : ZMod p) :
    ∑ s : ZMod p, a.coeff (e - s) = ∑ s, a.coeff s :=
  Fintype.sum_equiv (Equiv.subLeft e) _ _ (fun _ => rfl)

lemma sum_coeff_add (a : AddMonoidAlgebra (ZMod p) (ZMod p)) (e : ZMod p) :
    ∑ s : ZMod p, a.coeff (e + s) = ∑ s, a.coeff s :=
  Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun _ => rfl)

lemma coeff_mul3_zero (x y w : AddMonoidAlgebra (ZMod p) (ZMod p)) :
    (x * y * w).coeff 0 = ∑ s1 : ZMod p, ∑ s2 : ZMod p, x.coeff (-s1) * y.coeff (-s2) * w.coeff (s1 + s2) := by
  rw [mul_assoc, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
  refine (Fintype.sum_equiv (Equiv.neg _) _ _ (fun s1 => ?_)).symm
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp), mul_sum]
  refine (Fintype.sum_equiv (Equiv.neg _) _ _ (fun s2 => ?_)).symm
  simp only [Equiv.neg_apply, neg_neg, add_zero]
  rw [add_comm (-s2) s1]; ring

/-- The plane part: `∑_{s_1, s_2} ∏ (1 - [P^{-s_j}] c^{k_j}) = 2` (with `s_3 = -s_1 - s_2`, `k_1 + k_2 + k_3 = p`). -/
lemma plane_eq (c : AddMonoidAlgebra (ZMod p) (ZMod p)) (hc : ∑ x, c.coeff x = 1) {k1 k2 k3 : ℕ}
    (hk : k1 + k2 + k3 = p) :
    ∑ s1 : ZMod p, ∑ s2 : ZMod p, (1 - (c ^ k1).coeff (-s1)) * (1 - (c ^ k2).coeff (-s2)) *
      (1 - (c ^ k3).coeff (-(-(s1 + s2)))) = 2 := by
  have haug : ∀ n, ∑ s, (c ^ n).coeff s = 1 := by
    intro n; rw [← aug_apply, map_pow, aug_apply, hc, one_pow]
  have hA : ∀ n, ∑ s : ZMod p, (c ^ n).coeff (-s) = 1 := by
    intro n; rw [← haug n]; exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hE : ∀ n s1, ∑ s2 : ZMod p, (c ^ n).coeff (s1 + s2) = 1 := by
    intro n s1; rw [sum_coeff_add, haug]
  have hE' : ∀ n s2, ∑ s1 : ZMod p, (c ^ n).coeff (s1 + s2) = 1 := by
    intro n s2; rw [← haug n]; exact Fintype.sum_equiv (Equiv.addRight s2) _ _ (fun _ => rfl)
  have htriple : ∑ s1 : ZMod p, ∑ s2 : ZMod p, (c ^ k1).coeff (-s1) * (c ^ k2).coeff (-s2) *
      (c ^ k3).coeff (s1 + s2) = 1 := by
    rw [← coeff_mul3_zero, ← pow_add, ← pow_add, hk, pow_p_eq, hc]; simp
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  simp only [neg_neg]
  have expand : ∀ s1 s2 : ZMod p, (1 - (c ^ k1).coeff (-s1)) * (1 - (c ^ k2).coeff (-s2)) *
      (1 - (c ^ k3).coeff (s1 + s2)) =
      1 - (c ^ k1).coeff (-s1) - (c ^ k2).coeff (-s2) - (c ^ k3).coeff (s1 + s2) +
        (c ^ k1).coeff (-s1) * (c ^ k2).coeff (-s2) + (c ^ k1).coeff (-s1) * (c ^ k3).coeff (s1 + s2) +
        (c ^ k2).coeff (-s2) * (c ^ k3).coeff (s1 + s2) -
        (c ^ k1).coeff (-s1) * (c ^ k2).coeff (-s2) * (c ^ k3).coeff (s1 + s2) := by intros; ring
  simp only [expand, sum_add_distrib, sum_sub_distrib]
  rw [htriple]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, hp0, zero_mul, mul_zero]
  have e1 : ∑ x : ZMod p, ∑ x_1 : ZMod p, (c ^ k1).coeff (-x) = 0 := by
    simp [sum_const, card_univ, ZMod.card]
  have e2 : ∑ x : ZMod p, ∑ x_1 : ZMod p, (c ^ k2).coeff (-x_1) = 0 := by
    simp only [hA, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hp0, zero_mul]
  have e3 : ∑ x : ZMod p, ∑ x_1 : ZMod p, (c ^ k3).coeff (x + x_1) = 0 := by
    simp only [hE, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hp0, zero_mul]
  have e4 : ∑ x : ZMod p, ∑ x_1 : ZMod p, (c ^ k1).coeff (-x) * (c ^ k2).coeff (-x_1) = 1 := by
    simp only [← mul_sum, hA, mul_one]
  have e5 : ∑ x : ZMod p, ∑ x_1 : ZMod p, (c ^ k1).coeff (-x) * (c ^ k3).coeff (x + x_1) = 1 := by
    simp only [← mul_sum, hE, mul_one, hA]
  have e6 : ∑ x : ZMod p, ∑ x_1 : ZMod p, (c ^ k2).coeff (-x_1) * (c ^ k3).coeff (x + x_1) = 1 := by
    rw [Finset.sum_comm]; simp only [← mul_sum, hE', mul_one, hA]
  rw [e3, e4, e5, e6]; norm_num

/-! ### From size vectors to pairs of residues -/

lemma val_add_ne (x0 x1 : ZMod p) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) :
    x0 + x1 ≠ 0 ↔ x0.val + x1.val ≠ p := by
  have hv0 := ZMod.val_lt x0
  have hv1 := ZMod.val_lt x1
  have hp0 : 0 < x0.val := Nat.pos_of_ne_zero (by rwa [ne_eq, ZMod.val_eq_zero])
  have hp1 : 0 < x1.val := Nat.pos_of_ne_zero (by rwa [ne_eq, ZMod.val_eq_zero])
  rw [ne_eq, ne_eq, ← ZMod.val_eq_zero, ZMod.val_add]
  constructor
  · intro h h'; apply h; rw [h', Nat.mod_self]
  · intro h h'
    apply h
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h'
    have hq2 : q < 2 := by
      by_contra hc
      have := Nat.mul_le_mul_left p (show 2 ≤ q by omega)
      omega
    interval_cases q <;> omega

lemma sum_Kset_eq (g : ZMod p → ZMod p → ZMod p) :
    ∑ k ∈ Kset p, (g k.1 k.2 + g (-(k.1 : ZMod p)) (-(k.2 : ZMod p))) =
      ∑ x0 : ZMod p, ∑ x1 : ZMod p, if x0 ≠ 0 ∧ x1 ≠ 0 ∧ x0 + x1 ≠ 0 then g x0 x1 else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun x0 x1 => if x0 ≠ 0 ∧ x1 ≠ 0 ∧ x0 + x1 ≠ 0 then g x0 x1 else 0),
    ← sum_filter, sum_add_distrib]
  set S1 := (univ : Finset (ZMod p × ZMod p)).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1.val + x.2.val < p)
  set S2 := (univ : Finset (ZMod p × ZMod p)).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ p < x.1.val + x.2.val)
  have hsplit : (univ : Finset (ZMod p × ZMod p)).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 + x.2 ≠ 0) =
      S1 ∪ S2 := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, S1, S2]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have := (val_add_ne x.1 x.2 h0 h1).1 h2
      rcases Nat.lt_or_gt_of_ne this with h | h
      · exact Or.inl ⟨h0, h1, h⟩
      · exact Or.inr ⟨h0, h1, h⟩
    · rintro (⟨h0, h1, h⟩ | ⟨h0, h1, h⟩) <;> exact ⟨h0, h1, (val_add_ne x.1 x.2 h0 h1).2 (by omega)⟩
  have hdisj : Disjoint S1 S2 := by
    rw [disjoint_filter]; intro x _ h1 h2; omega
  rw [hsplit, sum_union hdisj]
  congr 1
  · refine sum_nbij' (fun k => ((k.1 : ZMod p), (k.2 : ZMod p))) (fun x => (x.1.val, x.2.val)) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Kset, mem_filter, mem_product, mem_range] at hk
      simp only [S1, mem_filter, mem_univ, true_and]
      rw [ZMod.val_natCast_of_lt hk.1.1, ZMod.val_natCast_of_lt hk.1.2]
      exact ⟨natCast_ne_zero (by omega) hk.1.1, natCast_ne_zero (by omega) hk.1.2, hk.2.2.2⟩
    · intro x hx
      simp only [S1, mem_filter, mem_univ, true_and] at hx
      simp only [Kset, mem_filter, mem_product, mem_range]
      have h0 : 0 < x.1.val := Nat.pos_of_ne_zero (by rw [ne_eq, ZMod.val_eq_zero]; exact hx.1)
      have h1 : 0 < x.2.val := Nat.pos_of_ne_zero (by rw [ne_eq, ZMod.val_eq_zero]; exact hx.2.1)
      exact ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, h0, h1, hx.2.2⟩
    · intro k hk
      simp only [Kset, mem_filter, mem_product, mem_range] at hk
      simp [ZMod.val_natCast_of_lt hk.1.1, ZMod.val_natCast_of_lt hk.1.2]
    · intro x _; simp
    · intro k _; rfl
  · refine sum_nbij' (fun k => (-(k.1 : ZMod p), -(k.2 : ZMod p))) (fun x => ((-x.1).val, (-x.2).val))
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Kset, mem_filter, mem_product, mem_range] at hk
      simp only [S2, mem_filter, mem_univ, true_and]
      have hk1 : (k.1 : ZMod p) ≠ 0 := natCast_ne_zero (by omega) hk.1.1
      have hk2 : (k.2 : ZMod p) ≠ 0 := natCast_ne_zero (by omega) hk.1.2
      rw [ZMod.neg_val, ZMod.neg_val, ite_eq_right hk1, ite_eq_right hk2, ZMod.val_natCast_of_lt hk.1.1,
        ZMod.val_natCast_of_lt hk.1.2]
      exact ⟨neg_ne_zero.2 hk1, neg_ne_zero.2 hk2, by omega⟩
    · intro x hx
      simp only [S2, mem_filter, mem_univ, true_and] at hx
      simp only [Kset, mem_filter, mem_product, mem_range]
      rw [ZMod.neg_val, ZMod.neg_val, ite_eq_right hx.1, ite_eq_right hx.2.1]
      have := ZMod.val_lt x.1; have := ZMod.val_lt x.2
      have h0 : 0 < x.1.val := Nat.pos_of_ne_zero (by rw [ne_eq, ZMod.val_eq_zero]; exact hx.1)
      have h1 : 0 < x.2.val := Nat.pos_of_ne_zero (by rw [ne_eq, ZMod.val_eq_zero]; exact hx.2.1)
      omega
    · intro k hk
      simp only [Kset, mem_filter, mem_product, mem_range] at hk
      simp [ZMod.val_natCast_of_lt hk.1.1, ZMod.val_natCast_of_lt hk.1.2]
    · intro x _; simp
    · intro k _; rfl

/-! ### Assembly -/

lemma line_plane_split {k : ℕ × ℕ} (hk : k ∈ Kset p) (H : ZMod p × ZMod p → ZMod p) :
    ∑ s : ZMod p × ZMod p, (Ncount k s : ZMod p) * H s =
      (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p) * ∑ s, H s +
        ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p)) *
          ∑ t : ZMod p, H (t * k.1, t * k.2) := by
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
  have h1 : ∀ s, (Ncount k s : ZMod p) * H s = (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p) * H s +
      ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p)) *
        (if ∃ t : ZMod p, s = (t * k.1, t * k.2) then H s else 0) := by
    intro s
    rw [Ncount_eq hk s]
    split_ifs <;> ring
  rw [sum_congr rfl fun s _ => h1 s, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
  congr 2
  have : univ.filter (fun s : ZMod p × ZMod p => ∃ t : ZMod p, s = (t * k.1, t * k.2)) =
      univ.image (fun t : ZMod p => (t * k.1, t * k.2)) := by
    ext s; simp [eq_comm]
  rw [this, sum_image]
  intro t _ t' _ h
  simp only [Prod.mk.injEq] at h
  exact mul_right_cancel₀ hk2 h.2

lemma Gc_eq (c : AddMonoidAlgebra (ZMod p) (ZMod p)) (hc : ∑ x, c.coeff x = 1) (k : ℕ) (s : ZMod p) :
    Gc c k s = ((k - 1)! : ZMod p) * (1 - (c ^ k).coeff (-s)) := by
  rw [Gc, hc, one_pow]

lemma Ffun_mul (y : (ZMod p)[X]) (t : ZMod p) {x : ZMod p} (hx : x ≠ 0) :
    x * Ffun y t x = (texp (C x * (C t * X + y))).coeff (p - 1) := by
  rw [Ffun, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

/-- The contribution of one size vector `k` to `6 (Ψ(c) - Ψ(d))`. -/
lemma per_k (hp5 : 5 ≤ p) {k : ℕ × ℕ} (hk : k ∈ Kset p) (c d : AddMonoidAlgebra (ZMod p) (ZMod p))
    (hc : ∑ x, c.coeff x = 1) (hd : ∑ x, d.coeff x = 1) (hdn : ∀ n ≤ p, d ^ n = c ^ (p - n))
    (y : (ZMod p)[X])
    (hlog : ∀ (n : ℕ) (t : ZMod p), (c ^ n).coeff (-(t * n)) = 1 + (texp (C (n : ZMod p) * (C t * X + y))).coeff (p - 1)) :
    ∑ s : ZMod p × ZMod p, (Ncount k s : ZMod p) * (Gc c k.1 s.1 * Gc c k.2 s.2 * Gc c (p - k.1 - k.2) (-(s.1 + s.2))) -
      ∑ s : ZMod p × ZMod p, (Ncount k s : ZMod p) * (Gc d k.1 s.1 * Gc d k.2 s.2 * Gc d (p - k.1 - k.2) (-(s.1 + s.2))) =
    ∑ t : ZMod p, (Ffun y t k.1 * Ffun y t k.2 * Ffun y t (-((k.1 : ZMod p) + k.2)) +
      Ffun y t (-(k.1 : ZMod p)) * Ffun y t (-(k.2 : ZMod p)) * Ffun y t (-(-(k.1 : ZMod p) + -(k.2 : ZMod p)))) := by
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  set k3 := p - k.1 - k.2 with hk3def
  have hk3c : (k3 : ZMod p) = -((k.1 : ZMod p) + k.2) := by
    have := congrArg (Nat.cast : ℕ → ZMod p) (show k3 + (k.1 + k.2) = p by omega)
    push_cast at this; rw [ZMod.natCast_self] at this; linear_combination this
  have hk3 : (k3 : ZMod p) ≠ 0 := natCast_ne_zero (by omega) (by omega)
  -- constants
  have hW : ((Ncount k ((0, 0) : ZMod p × ZMod p) : ZMod p) - Ncount k ((1, 0) : ZMod p × ZMod p)) *
      (((k.1 - 1) ! : ℕ) * ((k.2 - 1) ! : ℕ) * ((k3 - 1) ! : ℕ) : ZMod p) * ((k.1 : ZMod p) * k.2 * k3) = -1 := by
    have h := count_rel hk
    rw [← hk3def] at h
    rw [← Nat.mul_factorial_pred (show k.1 ≠ 0 by omega), ← Nat.mul_factorial_pred (show k.2 ≠ 0 by omega),
      ← Nat.mul_factorial_pred (show k3 ≠ 0 by omega)] at h
    push_cast at h
    linear_combination h
  -- plane parts
  have hplane : ∀ e : AddMonoidAlgebra (ZMod p) (ZMod p), ∑ x, e.coeff x = 1 → e ^ p = 1 →
      ∑ s : ZMod p × ZMod p, Gc e k.1 s.1 * Gc e k.2 s.2 * Gc e k3 (-(s.1 + s.2)) =
        (((k.1 - 1) ! : ℕ) * ((k.2 - 1) ! : ℕ) * ((k3 - 1) ! : ℕ) : ZMod p) * 2 := by
    intro e he _
    rw [← plane_eq e he (show k.1 + k.2 + k3 = p by omega), Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun s1 _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s2 _ => ?_
    simp only [Gc_eq e he]; ring
  have hcp : c ^ p = 1 := by rw [pow_p_eq, hc]; rfl
  have hdp : d ^ p = 1 := by rw [pow_p_eq, hd]; rfl
  rw [line_plane_split hk, line_plane_split hk, hplane c hc hcp, hplane d hd hdp]
  -- line parts
  have hlc : ∀ (n : ℕ) (t : ZMod p), (n : ZMod p) ≠ 0 →
      1 - (c ^ n).coeff (-(t * n)) = -((n : ZMod p) * Ffun y t n) := by
    intro n t hn
    rw [hlog n t, Ffun_mul y t hn]; ring
  have hld : ∀ (n : ℕ) (t : ZMod p), n ≤ p → (n : ZMod p) ≠ 0 →
      1 - (d ^ n).coeff (-(t * n)) = (n : ZMod p) * Ffun y (-t) (-(n : ZMod p)) := by
    intro n t hn hn0
    have hpn : ((p - n : ℕ) : ZMod p) = -(n : ZMod p) := natCast_sub_self hn
    rw [hdn n hn, show -(t * (n : ZMod p)) = -((-t) * ((p - n : ℕ) : ZMod p)) by rw [hpn]; ring, hlog,
      hpn, ← Ffun_mul y (-t) (neg_ne_zero.2 hn0)]
    ring
  have hc3 : ∀ t : ZMod p, -(-(t * (k.1 : ZMod p) + t * k.2)) = -(t * k3) := by
    intro t; rw [hk3c]; ring
  have eq1 : ∑ t : ZMod p, Gc c k.1 (t * k.1, t * (k.2 : ZMod p)).1 * Gc c k.2 (t * k.1, t * (k.2 : ZMod p)).2 *
      Gc c k3 (-((t * k.1, t * (k.2 : ZMod p)).1 + (t * k.1, t * (k.2 : ZMod p)).2)) =
      (((k.1 - 1) ! : ℕ) * ((k.2 - 1) ! : ℕ) * ((k3 - 1) ! : ℕ) : ZMod p) *
        (-((k.1 : ZMod p) * k.2 * k3)) * ∑ t : ZMod p, Ffun y t k.1 * Ffun y t k.2 * Ffun y t k3 := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [Gc_eq c hc]
    rw [hc3, hlc _ _ hk1, hlc _ _ hk2, hlc _ _ hk3]
    ring
  have eq2 : ∑ t : ZMod p, Gc d k.1 (t * k.1, t * (k.2 : ZMod p)).1 * Gc d k.2 (t * k.1, t * (k.2 : ZMod p)).2 *
      Gc d k3 (-((t * k.1, t * (k.2 : ZMod p)).1 + (t * k.1, t * (k.2 : ZMod p)).2)) =
      (((k.1 - 1) ! : ℕ) * ((k.2 - 1) ! : ℕ) * ((k3 - 1) ! : ℕ) : ZMod p) *
        ((k.1 : ZMod p) * k.2 * k3) *
          ∑ t : ZMod p, Ffun y t (-(k.1 : ZMod p)) * Ffun y t (-(k.2 : ZMod p)) * Ffun y t (-(k3 : ZMod p)) := by
    rw [mul_sum]
    refine (Fintype.sum_equiv (Equiv.neg _) _ _ (fun t => ?_))
    simp only [Gc_eq d hd, Equiv.neg_apply]
    rw [hc3, hld _ _ (by omega) hk1, hld _ _ (by omega) hk2, hld _ _ (by omega) hk3]
    ring
  rw [eq1, eq2]
  have e3 : (k3 : ZMod p) = -((k.1 : ZMod p) + k.2) := hk3c
  have hneg3 : -(k3 : ZMod p) = -(-(k.1 : ZMod p) + -(k.2 : ZMod p)) := by rw [hk3c]; ring
  simp only [← e3, ← hneg3]
  rw [sum_add_distrib]
  linear_combination (-(∑ t : ZMod p, Ffun y t k.1 * Ffun y t k.2 * Ffun y t k3 +
    ∑ t : ZMod p, Ffun y t (-(k.1 : ZMod p)) * Ffun y t (-(k.2 : ZMod p)) * Ffun y t (-(k3 : ZMod p)))) * hW

lemma SigmaZ_translate (a : ZMod p) (z : (ZMod p)[X]) : SigmaZ (C a * X + z) = SigmaZ z := by
  have hF : ∀ t x, Ffun (C a * X + z) t x = Ffun z (t + a) x := by
    intro t x
    rw [Ffun, Ffun, show C t * X + (C a * X + z) = C (t + a) * X + z by rw [C_add]; ring]
  simp only [SigmaZ, hF]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma SigmaZ_eq_zero_of_dvd (hp5 : 5 ≤ p) {y : (ZMod p)[X]} (hy : X ∣ y) : SigmaZ y = 0 := by
  have hz : (X : (ZMod p)[X]) ^ 2 ∣ y - C (y.coeff 1) * X := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · simp [X_dvd_iff.1 hy]
    · simp
  rw [show y = C (y.coeff 1) * X + (y - C (y.coeff 1) * X) by ring, SigmaZ_translate]
  exact SigmaZ_eq_zero hp5 hz

end InvAux

open InvAux in
/-- **Lemma 4.7** (inversion symmetry). For a prime `p ≥ 5` and every `c ∈ 𝔽_p[C_p]` with `ω(c) = 1`,
`Ψ(c) = Ψ(c⁻¹)`; here `c⁻¹` is any `d` with `c d = 1`. -/
theorem inversion {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (c d : AddMonoidAlgebra (ZMod p) (ZMod p))
    (hc : ∑ x, c.coeff x = 1) (hcd : c * d = 1) : PsiEval p c = PsiEval p d := by
  have hp2 : p ≠ 2 := by omega
  have hd : ∑ x, d.coeff x = 1 := by
    have := congrArg aug hcd
    rw [map_mul, map_one, aug_apply, aug_apply, hc, one_mul] at this
    exact this
  have hcp : c ^ p = 1 := by rw [pow_p_eq, hc]; rfl
  have hdn : ∀ n ≤ p, d ^ n = c ^ (p - n) := by
    intro n hn
    calc d ^ n = d ^ n * c ^ p := by rw [hcp, mul_one]
      _ = (c * d) ^ n * c ^ (p - n) := by
        rw [mul_pow, show c ^ p = c ^ n * c ^ (p - n) by rw [← pow_add, Nat.add_sub_cancel' hn]]; ring
      _ = c ^ (p - n) := by rw [hcd, one_pow, one_mul]
  obtain ⟨y, hy, hlog⟩ := exists_log hp2 c hc
  have key : 6 * PsiEval p c - 6 * PsiEval p d = SigmaZ y := by
    rw [six_PsiEval hp5 c, six_PsiEval hp5 d, decomp hp2, decomp hp2, ← sum_sub_distrib,
      sum_congr rfl fun k hk => per_k hp5 hk c d hc hd hdn y hlog, Finset.sum_comm, SigmaZ]
    refine sum_congr rfl fun t _ => ?_
    exact sum_Kset_eq (fun x0 x1 => Ffun y t x0 * Ffun y t x1 * Ffun y t (-(x0 + x1)))
  rw [SigmaZ_eq_zero_of_dvd hp5 hy, ← mul_sub] at key
  have h6 : (6 : ZMod p) ≠ 0 := by
    have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by norm_num) (by omega)
    push_cast at h2 h3
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left h6)

end AlonTarsiTwoP
