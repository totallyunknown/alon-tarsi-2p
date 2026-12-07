/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Words in two matrices, sort signs and shuffle signs

Small general tools used throughout the formalisation.

* `wordEval A B w`: the product of the matrices `A` (letter `false`) and `B` (letter `true`) along a word
  `w : List Bool`. A word "in `N` and `T`" of the paper is `wordEval N T w`.
* `sortSign w`: for a word `w` of distinct letters, the sign of the permutation that sorts it, written as
  `(-1)^(number of inversions)`.
* `shuffleSign A`: for a finite set `A` in a finite linear order, the sign `sort(a_1, …, a_k, b_1, …, b_l)` of the
  word listing `A` and then its complement, both increasingly; it is `(-1)^#{(a, b) ∈ A × Aᶜ | b < a}`.
* `onesExp σ`: the exponent vector of the multilinear monomial `∏_{v ∈ σ} x_v`; `CoeffDvd n f`: `n` divides every
  coefficient of `f`.
* `KSub κ k`: the `k`-element subsets of a finite linear order `κ`, with their increasing enumeration `KSub.enum`.
-/

namespace AlonTarsiTwoP

open Finset

/-! ## Words -/

/-- The product of the matrices `A` (for the letter `false`) and `B` (for the letter `true`) along a word. -/
def wordEval {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] (A B : Matrix n n R) (w : List Bool) :
    Matrix n n R :=
  (w.map fun b => if b then B else A).prod

@[simp] lemma wordEval_nil {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] (A B : Matrix n n R) :
    wordEval A B [] = 1 := rfl

lemma wordEval_cons {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] (A B : Matrix n n R) (b : Bool)
    (w : List Bool) : wordEval A B (b :: w) = (if b then B else A) * wordEval A B w := by
  simp [wordEval]

/-! ## Sort signs -/

/-- `sort(w) ∈ {±1}`: the sign of the permutation that sorts a word `w` of distinct letters, as
`(-1)^(number of inversions)`. -/
def sortSign {α : Type*} [LinearOrder α] {k : ℕ} (w : Fin k → α) : ℤ :=
  ∏ i, ∏ j, if i < j ∧ w j < w i then -1 else 1

/-- The sign `sort(a_1, …, a_k, b_1, …, b_l)` of a set `A = {a_1 < ⋯ < a_k}` followed by its complement
`{b_1 < ⋯ < b_l}`: the inversions of this word are the pairs `(a, b) ∈ A × Aᶜ` with `b < a`. -/
def shuffleSign {κ : Type*} [Fintype κ] [LinearOrder κ] (A : Finset κ) : ℤ :=
  (-1) ^ #{x ∈ A ×ˢ Aᶜ | x.2 < x.1}

/-! ## `k`-subsets of a finite linear order -/

/-- The `k`-element subsets of `κ`. -/
abbrev KSub (κ : Type*) (k : ℕ) := {A : Finset κ // A.card = k}

/-- The increasing enumeration of a `k`-subset. -/
def KSub.enum {κ : Type*} [LinearOrder κ] {k : ℕ} (A : KSub κ k) : Fin k → κ :=
  fun i => A.1.orderEmbOfFin A.2 i

/-! ## Multilinear monomials -/

/-- The exponent vector of the product of all variables `∏_{v ∈ σ} x_v` (all exponents `1`). -/
noncomputable def onesExp (σ : Type*) [Fintype σ] : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

@[simp] lemma onesExp_apply (σ : Type*) [Fintype σ] (v : σ) : onesExp σ v = 1 := rfl

/-- Coefficientwise divisibility of a polynomial with integer coefficients: `n ∣ f` coefficientwise. -/
def CoeffDvd {σ : Type*} (n : ℤ) (f : MvPolynomial σ ℤ) : Prop := ∀ m, n ∣ f.coeff m

end AlonTarsiTwoP
