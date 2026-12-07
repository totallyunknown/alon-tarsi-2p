/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Affine determination (Lemma 4.8)

* `affine_determination` (**Lemma 4.8**): let `p` be an odd prime and `f ∈ 𝔽_p[x_i : i ∈ 𝔽_p]` homogeneous of degree
  `p` and invariant under the substitutions `x_i ↦ x_{ai+b}`, `a ≠ 0`. If `f` vanishes at all points of `𝔽_p^p` with
  `∑_i x_i = 1`, then `f = 0`.

## Proof

The linear substitution `x_0 ↦ x_0 - ∑_{i ≠ 0} x_i` turns `ω = ∑_i x_i` into `x_0`; the transformed form `f̃` is
homogeneous of degree `p` and vanishes on the hyperplane `x_0 = 1`. Subtracting `∑_{i ≠ 0} c_i (x_i^p - x_i x_0^{p-1})`
with `c_i` the coefficient of `x_i^p` leaves a form without the monomials `x_i^p`; its dehomogenisation at `x_0 = 1`
(`dehom`) has degree less than `p` in every variable and vanishes on `𝔽_p^p`, so it is zero by Mathlib's
`eq_zero_of_eval_zero_at_prod_finset`, and a homogeneous form with zero dehomogenisation is zero
(`eq_zero_of_dehom_eq_zero`). Hence `f = ∑_{i ≠ 0} c_i (x_i^p - x_i ω^{p-1})`, and on the hyperplane `ω = 0` the
function `f` is the linear form `∑_i c_i x_i` (`c_0 = 0`). The invariance under translations makes `c` affine in `i`,
the multiplier `i ↦ 2i` makes it constant, so `c = 0` and `f = 0`. This is the argument of the paper, with the
homogenisation step made explicit.
-/

namespace AlonTarsiTwoP

open Finset MvPolynomial

section Dehom

variable {R σ : Type*} [CommRing R] [DecidableEq σ] [Fintype σ]

/-- Dehomogenisation at the variable `i0`: the substitution `x_{i0} = 1`. -/
noncomputable def dehom (i0 : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j => if j = i0 then 1 else X j

omit [Fintype σ] in
/-- The dehomogenisation of a monomial erases the `i0`-entry of its exponent. -/
lemma dehom_monomial (i0 : σ) (m : σ →₀ ℕ) (r : R) :
    dehom i0 (monomial m r) = monomial (m.erase i0) r := by
  rw [dehom, aeval_monomial, monomial_eq, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one]
  congr 1
  rw [Finsupp.prod, Finsupp.prod, Finsupp.support_erase]
  rw [← Finset.prod_erase (s := m.support) (a := i0) (by simp)]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj0 : j ≠ i0 := Finset.ne_of_mem_erase hj
  rw [ite_eq_right hj0, Finsupp.erase_ne hj0]

omit [Fintype σ] in
/-- The dehomogenisation as a sum over the monomials. -/
lemma dehom_eq_sum (i0 : σ) (F : MvPolynomial σ R) :
    dehom i0 F = ∑ m ∈ F.support, monomial (m.erase i0) (F.coeff m) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  simp only [dehom_monomial]

/-- An exponent vector is determined by its total degree and its entries outside `i0`. -/
lemma eq_of_erase_eq_of_degree_eq {i0 : σ} {m m' : σ →₀ ℕ} (h1 : m.erase i0 = m'.erase i0)
    (h2 : m.degree = m'.degree) : m = m' := by
  ext j
  by_cases hj : j = i0
  · subst hj
    have e1 := Finsupp.degree_eq_sum m
    have e2 := Finsupp.degree_eq_sum m'
    rw [← Finset.add_sum_erase _ _ (mem_univ j)] at e1 e2
    have : ∑ x ∈ univ.erase j, m x = ∑ x ∈ univ.erase j, m' x :=
      Finset.sum_congr rfl fun x hx => by
        have := DFunLike.congr_fun h1 x
        rwa [Finsupp.erase_ne (Finset.ne_of_mem_erase hx), Finsupp.erase_ne (Finset.ne_of_mem_erase hx)] at this
    omega
  · have := DFunLike.congr_fun h1 j
    rwa [Finsupp.erase_ne hj, Finsupp.erase_ne hj] at this

/-- For `F` homogeneous of degree `n` and `|m| = n`, the coefficient of `m` in `F` is the coefficient of `m` with the
`i0`-entry erased in the dehomogenisation. -/
lemma coeff_dehom {n : ℕ} {F : MvPolynomial σ R} (hF : F.IsHomogeneous n) (i0 : σ) {m : σ →₀ ℕ}
    (hm : m.degree = n) : (dehom i0 F).coeff (m.erase i0) = F.coeff m := by
  rw [dehom_eq_sum, coeff_sum]
  simp only [coeff_monomial]
  by_cases hmF : m ∈ F.support
  · rw [Finset.sum_eq_single m]
    · rw [ite_eq_left rfl]
    · intro m' hm' hne
      rw [ite_eq_right]
      intro h
      apply hne
      refine eq_of_erase_eq_of_degree_eq h ?_
      rw [hm]
      by_contra hd
      exact (mem_support_iff.1 hm') (hF.coeff_eq_zero hd)
    · intro h; exact absurd hmF h
  · rw [notMem_support_iff.1 hmF]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [ite_eq_right]
    intro h
    apply hmF
    have : m' = m := by
      refine eq_of_erase_eq_of_degree_eq h ?_
      rw [hm]
      by_contra hd
      exact (mem_support_iff.1 hm') (hF.coeff_eq_zero hd)
    rwa [← this]

/-- A homogeneous polynomial whose dehomogenisation vanishes is zero. -/
lemma eq_zero_of_dehom_eq_zero {n : ℕ} {F : MvPolynomial σ R} (hF : F.IsHomogeneous n) (i0 : σ)
    (h : dehom i0 F = 0) : F = 0 := by
  ext m
  by_cases hm : m.degree = n
  · rw [← coeff_dehom hF i0 hm, h]; simp
  · rw [hF.coeff_eq_zero hm]; simp

omit [Fintype σ] in
/-- Every monomial of the dehomogenisation is a monomial of `F` with the `i0`-entry erased. -/
lemma exists_of_mem_support_dehom (i0 : σ) (F : MvPolynomial σ R) {m : σ →₀ ℕ}
    (hm : m ∈ (dehom i0 F).support) : ∃ m' ∈ F.support, m = m'.erase i0 := by
  rw [dehom_eq_sum] at hm
  obtain ⟨m', hm', hmm⟩ := Finset.mem_biUnion.1 (support_sum hm)
  exact ⟨m', hm', (Finset.mem_singleton.1 (support_monomial_subset hmm))⟩

omit [DecidableEq σ] [Fintype σ] in
/-- Evaluation of a substitution. -/
lemma eval_aeval {τ : Type*} (x : τ → R) (g : σ → MvPolynomial τ R) (F : MvPolynomial σ R) :
    eval x (aeval g F) = eval (fun i => eval x (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

omit [Fintype σ] in
/-- Evaluating the dehomogenisation at `x` is evaluating `F` at `x` with the `i0`-entry replaced by `1`. -/
lemma eval_dehom (i0 : σ) (F : MvPolynomial σ R) (x : σ → R) :
    eval x (dehom i0 F) = eval (Function.update x i0 1) F := by
  rw [dehom, eval_aeval]
  have : (fun j => eval x (if j = i0 then (1 : MvPolynomial σ R) else X j)) = Function.update x i0 1 := by
    funext j
    by_cases hj : j = i0
    · subst hj; simp
    · simp [hj]
  rw [this]

end Dehom

section Affine

variable {p : ℕ} [Fact p.Prime]

/-- A homogeneous form of degree `p` over `𝔽_p` without the monomials `x_i^p` (`i ≠ 0`) that vanishes on the
hyperplane `x_0 = 1` is zero. -/
lemma eq_zero_of_reduced_of_vanish (F : MvPolynomial (ZMod p) (ZMod p)) (hF : F.IsHomogeneous p)
    (hred : ∀ i, i ≠ 0 → F.coeff (Finsupp.single i p) = 0)
    (hvan : ∀ x : ZMod p → ZMod p, x 0 = 1 → eval x F = 0) : F = 0 := by
  apply eq_zero_of_dehom_eq_zero hF 0
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => univ)
  · intro j
    rw [card_univ, ZMod.card, degreeOf_lt_iff (Fact.out : p.Prime).pos]
    intro m hm
    obtain ⟨m', hm', rfl⟩ := exists_of_mem_support_dehom 0 F hm
    have hdeg : m'.degree = p := by
      by_contra hd; exact (mem_support_iff.1 hm') (hF.coeff_eq_zero hd)
    by_cases hj : j = 0
    · subst hj; simp [(Fact.out : p.Prime).pos]
    · rw [Finsupp.erase_ne hj]
      by_contra hlt
      push Not at hlt
      have hle : m' j ≤ p := by have := Finsupp.le_degree j m'; omega
      have hmj : m' j = p := le_antisymm hle hlt
      have hsingle : m' = Finsupp.single j p := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [hmj]
        · rw [Finsupp.single_eq_of_ne hk]
          have := Finsupp.degree_eq_sum m'
          rw [← Finset.add_sum_erase _ _ (mem_univ j)] at this
          have h0 : ∑ x ∈ univ.erase j, m' x = 0 := by omega
          exact (Finset.sum_eq_zero_iff.1 h0) k (mem_erase.2 ⟨hk, mem_univ k⟩)
      exact (mem_support_iff.1 hm') (hsingle ▸ hred j hj)
  · intro x _
    rw [eval_dehom]
    exact hvan _ (by simp)

/-- **Lemma 4.8** (affine determination). -/
theorem affine_determination (hp2 : p ≠ 2) (f : MvPolynomial (ZMod p) (ZMod p)) (hhom : f.IsHomogeneous p)
    (hinv : ∀ a b : ZMod p, a ≠ 0 → rename (fun i => a * i + b) f = f)
    (hvan : ∀ x : ZMod p → ZMod p, ∑ i, x i = 1 → eval x f = 0) : f = 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  -- the linear change of variables `x_0 ↦ x_0 - ∑_{i ≠ 0} x_i`, which maps `ω` to `x_0`
  set s : MvPolynomial (ZMod p) (ZMod p) := ∑ i ∈ univ.erase 0, X i with hs
  set T : MvPolynomial (ZMod p) (ZMod p) →ₐ[ZMod p] MvPolynomial (ZMod p) (ZMod p) :=
    aeval fun j => if j = 0 then X 0 - s else X j with hT
  set Tinv : MvPolynomial (ZMod p) (ZMod p) →ₐ[ZMod p] MvPolynomial (ZMod p) (ZMod p) :=
    aeval fun j => if j = 0 then X 0 + s else X j with hTinv
  have hTs : Tinv s = s := by
    rw [hs, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hTinv, aeval_X, ite_eq_right (Finset.ne_of_mem_erase hi)]
  have hTT : ∀ F, Tinv (T F) = F := by
    intro F
    have : Tinv.comp T = AlgHom.id _ _ := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = 0
      · subst hj
        rw [AlgHom.comp_apply, hT, aeval_X, ite_eq_left rfl, map_sub, hTs, hTinv, aeval_X,
          ite_eq_left rfl, AlgHom.id_apply]
        ring
      · rw [AlgHom.comp_apply, hT, aeval_X, ite_eq_right hj, hTinv, aeval_X, ite_eq_right hj, AlgHom.id_apply]
    exact AlgHom.congr_fun this F
  set ft := T f with hft_def
  have hshom : s.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X _ i
  have hft : ft.IsHomogeneous p := by
    have := hhom.aeval (fun j => if j = 0 then X 0 - s else X j) (n := 1) (fun j => by
      split_ifs
      · exact (isHomogeneous_X _ 0).sub hshom
      · exact isHomogeneous_X _ j)
    rwa [one_mul] at this
  have hftvan : ∀ x : ZMod p → ZMod p, x 0 = 1 → eval x ft = 0 := by
    intro x hx
    rw [hft_def, hT, eval_aeval]
    apply hvan
    rw [← Finset.add_sum_erase _ _ (mem_univ 0), ite_eq_left rfl, map_sub, eval_X, hs, map_sum]
    have : ∑ i ∈ univ.erase (0 : ZMod p), eval x (if i = 0 then X 0 - ∑ i ∈ univ.erase 0, X i else X i) =
        ∑ i ∈ univ.erase (0 : ZMod p), eval x (X i) :=
      Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [this, hx]
    ring
  -- remove the monomials `x_i^p`
  set c : ZMod p → ZMod p := fun i => ft.coeff (Finsupp.single i p) with hc
  set corr : MvPolynomial (ZMod p) (ZMod p) :=
    ∑ i ∈ univ.erase 0, C (c i) * (X i ^ p - X i * X 0 ^ (p - 1)) with hcorr
  have hcorr_hom : corr.IsHomogeneous p := by
    refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.C_mul ?_ _
    refine (isHomogeneous_X_pow i p).sub ?_
    have := (isHomogeneous_X (ZMod p) i).mul (isHomogeneous_X_pow (0 : ZMod p) (p - 1))
    rwa [show 1 + (p - 1) = p by have := hp.two_le; omega] at this
  have hGred : ∀ i, i ≠ 0 → (ft - corr).coeff (Finsupp.single i p) = 0 := by
    intro i hi
    rw [coeff_sub, hcorr, coeff_sum, Finset.sum_eq_single i]
    · rw [coeff_C_mul, coeff_sub, coeff_X_pow, ite_eq_left rfl]
      have : (X i * X 0 ^ (p - 1) : MvPolynomial (ZMod p) (ZMod p)).coeff (Finsupp.single i p) = 0 := by
        rw [show (X i * X 0 ^ (p - 1) : MvPolynomial (ZMod p) (ZMod p)) =
            monomial (Finsupp.single i 1 + Finsupp.single 0 (p - 1)) 1 by
          rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul], coeff_monomial, ite_eq_right]
        intro h
        have := DFunLike.congr_fun h 0
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hi,
          Finsupp.single_eq_of_ne' hi] at this
        have := hp.two_le
        omega
      rw [this, sub_zero, mul_one, hc, sub_self]
    · intro k _ hk
      rw [coeff_C_mul, coeff_sub, coeff_X_pow, ite_eq_right]
      · have : (X k * X 0 ^ (p - 1) : MvPolynomial (ZMod p) (ZMod p)).coeff (Finsupp.single i p) = 0 := by
          rw [show (X k * X 0 ^ (p - 1) : MvPolynomial (ZMod p) (ZMod p)) =
              monomial (Finsupp.single k 1 + Finsupp.single 0 (p - 1)) 1 by
            rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul], coeff_monomial, ite_eq_right]
          intro h
          have := DFunLike.congr_fun h 0
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hi] at this
          have := hp.two_le
          omega
        rw [this, sub_zero, mul_zero]
      · intro h
        apply hk
        have := DFunLike.congr_fun h i
        rw [Finsupp.single_eq_same] at this
        by_contra hki
        rw [Finsupp.single_eq_of_ne' hki] at this
        exact hp.ne_zero this.symm
    · intro h; exact absurd (mem_erase.2 ⟨hi, mem_univ i⟩) h
  have hGvan : ∀ x : ZMod p → ZMod p, x 0 = 1 → eval x (ft - corr) = 0 := by
    intro x hx
    rw [map_sub, hftvan x hx, hcorr, map_sum]
    simp [hx, ZMod.pow_card]
  have hft_eq : ft = corr := sub_eq_zero.1 (eq_zero_of_reduced_of_vanish _ (hft.sub hcorr_hom) hGred hGvan)
  -- the values of `f` on the hyperplane `ω = 0`
  set c' : ZMod p → ZMod p := fun i => if i = 0 then 0 else c i with hc'
  have hfeval : ∀ x : ZMod p → ZMod p, ∑ i, x i = 0 → eval x f = ∑ i, c' i * x i := by
    intro x hx
    rw [← hTT f, ← hft_def, hft_eq, hTinv, eval_aeval, hcorr, map_sum]
    have h0 : eval x (X 0 + s) = 0 := by
      rw [map_add, eval_X, hs, map_sum]
      simp only [eval_X]
      rw [Finset.add_sum_erase _ _ (mem_univ 0), hx]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    simp only [hc', ite_true, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 := Finset.ne_of_mem_erase hi
    simp only [map_mul, eval_C, map_sub, map_pow, eval_X, ite_eq_right hi0, ite_eq_left, h0,
      zero_pow (by have := hp.two_le; omega : p - 1 ≠ 0), mul_zero, sub_zero, ZMod.pow_card]
  -- invariance of the coefficients
  have hinvc : ∀ a b : ZMod p, a ≠ 0 → ∀ i j, c' (a * i + b) - c' (a * j + b) = c' i - c' j := by
    intro a b ha i j
    by_cases hij : i = j
    · subst hij; simp only [sub_self]
    have hg : Function.Injective (fun k : ZMod p => a * k + b) := fun u v h => by
      simpa [ha] using h
    set x : ZMod p → ZMod p := Pi.single (a * i + b) 1 - Pi.single (a * j + b) 1 with hx
    have hxs : ∑ k, x k = 0 := by simp [hx, Finset.sum_sub_distrib]
    have hxg : (x ∘ fun k => a * k + b) = Pi.single i 1 - Pi.single j 1 := by
      funext k
      simp only [hx, Function.comp_apply, Pi.sub_apply, Pi.single_apply, hg.eq_iff]
    have hxgs : ∑ k, (x ∘ fun k => a * k + b) k = 0 := by
      rw [hxg]; simp [Finset.sum_sub_distrib]
    have h1 := hfeval x hxs
    have h2 := hfeval _ hxgs
    rw [← eval_rename, hinv a b ha, h1, hxg] at h2
    simp only [hx, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', mem_univ, ite_true] at h2
    exact h2
  -- `c'` is affine, then constant, then zero
  set t := c' 1 with ht
  have hc'0 : c' 0 = 0 := by simp [hc']
  have hstep : ∀ i, c' (i + 1) = c' i + t := by
    intro i
    have := hinvc 1 1 one_ne_zero i 0
    simp only [one_mul, zero_add, hc'0, sub_zero] at this
    rw [ht]; linear_combination this
  have hlin : ∀ n : ℕ, c' n = n * t := by
    intro n
    induction n with
    | zero => simp [hc'0]
    | succ n ih => push_cast; rw [hstep, ih]; ring
  have hlin' : ∀ i : ZMod p, c' i = i * t := by
    intro i
    have := hlin i.val
    rwa [ZMod.natCast_zmod_val] at this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')
  have ht0 : t = 0 := by
    have := hinvc 2 0 h2 1 0
    simp only [mul_one, add_zero, mul_zero, hc'0, sub_zero, hlin' 2] at this
    rw [← ht] at this
    linear_combination this
  have hc0 : ∀ i, i ≠ 0 → c i = 0 := by
    intro i hi
    have := hlin' i
    rw [ht0, mul_zero] at this
    simpa [hc', hi] using this
  have hcorr0 : corr = 0 := by
    rw [hcorr]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hc0 i (Finset.ne_of_mem_erase hi), map_zero, zero_mul]
  rw [← hTT f, ← hft_def, hft_eq, hcorr0, map_zero]

end Affine

end AlonTarsiTwoP
