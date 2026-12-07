/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.DetCoeff
import AlonTarsiOrders.Janssen

/-!
# The numbers `D_n` and the Wolstenholme quotient

This file fixes the two numbers in the statement of Theorem 1.1:

* `D n`: the coefficient of the monomial `∏_{i,j} x_ij` in `det(X)^n`, where `X = (x_ij)` is the generic `n × n`
  matrix over `ℤ` (`Matrix.mvPolynomialX`). This is the definition in the introduction of the paper.
* `W p = (binom(2p, p) - 2) / p^3`, the Wolstenholme quotient (integer division; by Wolstenholme's theorem the
  division is exact for primes `p ≥ 5`, see `AlonTarsiTwoP.Dimension`).

It also connects `D n` with Latin squares:

* `D_eq_signedLatinCount`: `D_n` is the signed count of Latin squares of order `n`, the sum over all Latin squares of
  the product of the signs of the symbol permutations (equation (2.1) of the copied module `DetCoeff`, and the
  bijection between `n`-tuples of permutations covering every cell and Latin squares).
* `alonTarsiEvenOdd_eq_D`: Janssen's identity in the form `L_n^e - L_n^o = (-1)^(n(n-1)/2) D_n`, where
  `L_n^e - L_n^o` (`AlonTarsiOrders.alonTarsiEvenOdd n`) is the number of even minus the number of odd Latin squares
  of order `n`, the sign of a Latin square being the product of the signs of its rows and columns.

The proof of `D_eq_signedLatinCount` is copied from the library of the paper "The Alon-Tarsi constants of orders 11 to
16" (`detCoeff_J_eq_signedLatinCount`).
-/

namespace AlonTarsiTwoP

open Finset MvPolynomial Equiv LatinSquare PermanentFormula DeterminantFormula AlonTarsiOrders
open scoped Nat

/-- The exponent vector of the monomial `∏_{i,j} x_ij` (all exponents `1`). -/
noncomputable def allOnesExp (n : ℕ) : Fin n × Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => 1

@[simp] lemma allOnesExp_apply (n : ℕ) (w : Fin n × Fin n) : allOnesExp n w = 1 := rfl

/-- `D_n = [∏_{i,j} x_ij] det(X)^n`: the coefficient of the product of all entries of the generic `n × n` matrix `X`
in `det(X)^n`. -/
noncomputable def D (n : ℕ) : ℤ :=
  ((Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).det ^ n).coeff (allOnesExp n)

/-- The Wolstenholme quotient `W_p = (binom(2p, p) - 2) / p^3` (integer division, exact for primes `p ≥ 5`). -/
def W (p : ℕ) : ℤ := ((Nat.choose (2 * p) p : ℤ) - 2) / (p : ℤ) ^ 3

/-! ## `D_n` is the signed count of Latin squares -/

/-- The all-ones matrix `J_n`. -/
def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun _ _ => 1

lemma expOf_allOnes (n : ℕ) (w : Fin n × Fin n) : expOf (allOnes n) w = 1 := rfl

lemma expOf_allOnes_eq (n : ℕ) : expOf (allOnes n) = allOnesExp n := by
  ext w; rfl

/-- `D_n = c_n(J_n)` in the notation of `DetCoeff`. -/
lemma D_eq_detCoeff (n : ℕ) : D n = detCoeff n (allOnes n) := by
  rw [D, detCoeff, detX, expOf_allOnes_eq]

/-- The permutation matrices of an `n`-tuple sum to `J_n` iff the tuple covers every cell. -/
lemma sum_permExp_eq_J_iff {n : ℕ} (f : Fin n → Perm (Fin n)) :
    ∑ s, permExp (f s) = expOf (allOnes n) ↔ Covers f := by
  classical
  constructor
  · intro h i j
    have := DFunLike.congr_fun h (i, j)
    simp only [Finsupp.finsetSum_apply, permExp_apply, expOf_allOnes] at this
    obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (this ▸ one_ne_zero)
    by_cases h' : f s j = i
    · exact ⟨s, h'⟩
    · exact absurd (ite_eq_right h') hs
  · intro hf
    ext ⟨i, j⟩
    simp only [Finsupp.finsetSum_apply, permExp_apply, expOf_allOnes]
    have hsurj : Function.Surjective fun s => f s j := fun i => hf i j
    have hinj := Finite.injective_iff_surjective.2 hsurj
    obtain ⟨s0, hs0⟩ := hf i j
    rw [sum_eq_single s0]
    · simp [hs0]
    · intro s _ hs; rw [ite_eq_right]; intro h; exact hs (hinj (h.trans hs0.symm))
    · simp

/-- The symbol sign through the permutations column ↦ row. -/
lemma symbolSign_eq_prod_symbolPerm {n : ℕ} {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    symbolSign hL = ∏ k, sgn (symbolPerm hL k) := by
  simp only [symbolSign, symbolRowPerm, Perm.sign_symm]

/-- `D_n` is the signed count of the Latin squares of order `n` (sum of the products of the symbol signs). -/
theorem D_eq_signedLatinCount (n : ℕ) : D n = signedLatinCount n := by
  classical
  rw [D_eq_detCoeff, detCoeff_eq_sum]
  have h1 : ∀ f : Fin n → Perm (Fin n),
      (if ∑ s, permExp (f s) = expOf (allOnes n) then ∏ s, sgn (f s) else 0) =
        if Covers f then ∏ s, sgn (f s) else 0 := fun f => by
    by_cases hc : Covers f <;> simp [sum_permExp_eq_J_iff, hc]
  simp only [h1]
  rw [← sum_filter, sum_subtype (univ.filter Covers) (p := Covers) (by simp),
    signedLatinCount_eq_sum_symbolSign]
  refine (Fintype.sum_equiv (latinEquiv n).symm _ _ fun f => ?_)
  have : f = latinEquiv n ((latinEquiv n).symm f) := by simp
  conv_lhs => rw [this]
  simp only [latinEquiv, Equiv.coe_fn_mk, symbolSign_eq_prod_symbolPerm]

/-- **Janssen's identity** in the form used in the introduction: `L_n^e - L_n^o = (-1)^(n(n-1)/2) D_n`. -/
theorem alonTarsiEvenOdd_eq_D (n : ℕ) : alonTarsiEvenOdd n = (-1) ^ (n * (n - 1) / 2) * D n := by
  rw [alonTarsiEvenOdd_eq, D_eq_signedLatinCount]

/-- The Alon-Tarsi conjecture at order `n` (`L_n^e ≠ L_n^o`) is equivalent to `D_n ≠ 0`. -/
theorem alonTarsiEvenOdd_ne_zero_iff_D (n : ℕ) : alonTarsiEvenOdd n ≠ 0 ↔ D n ≠ 0 := by
  rw [alonTarsiEvenOdd_eq_D]
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h

end AlonTarsiTwoP
