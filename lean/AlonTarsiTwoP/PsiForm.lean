/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Words

/-!
# The three-cycle form `Ψ`

Identify `c ∈ 𝔽_p^p` with `∑_d c_d P^d` in the group ring `𝔽_p[C_p]` (`AddMonoidAlgebra (ZMod p) (ZMod p)`), with
convolution powers `c^k`, and put `ω(c) = ∑_d c_d`. For a nonempty proper subset `S ⊂ 𝔽_p` with `k = |S|` and
`s = ∑_{i ∈ S} i` put `f_c(S) = ω(c)^k - [P^{-s}] c^k`, and
`Ψ(c) = ∑_{{S_1, S_2, S_3}} ∏_j (|S_j| - 1)! f_c(S_j)`, the sum over the partitions of `𝔽_p` into three nonempty
unlabelled parts.

`Ψ` is defined as a polynomial in the coordinates `c_d` (`PsiPoly`), via the generic element `cGen = ∑_d c_d P^d` of
`𝔽_p[c][C_p]`. The sum over unlabelled partitions is written as `1/6` times the sum over the ordered partitions,
i.e. over the surjections `𝔽_p → Fin 3` (`6` is a unit for `p ≥ 5`). `PsiEval c` evaluates it at `c ∈ 𝔽_p[C_p]`.

The inversion symmetry `Ψ(c) = Ψ(c⁻¹)` (**Lemma 4.7**) is proved in `AlonTarsiTwoP.Inversion`.
-/

namespace AlonTarsiTwoP

open Finset MvPolynomial
open scoped Nat

variable (p : ℕ) [Fact p.Prime]

/-- Polynomials over `𝔽_p` in the coordinates `c_d`, `d ∈ 𝔽_p`. -/
abbrev CRing := MvPolynomial (ZMod p) (ZMod p)

/-- The group ring `𝔽_p[c][C_p]`. -/
abbrev CGroupRing := AddMonoidAlgebra (CRing p) (ZMod p)

/-- The generic element `c = ∑_d c_d P^d` of `𝔽_p[c][C_p]`. -/
noncomputable def cGen : CGroupRing p := ∑ d : ZMod p, AddMonoidAlgebra.single d (X d)

/-- `ω(c) = ∑_d c_d`. -/
noncomputable def omegaPoly : CRing p := ∑ d : ZMod p, X d

/-- `f_c(S) = ω(c)^k - [P^{-s}] c^k` with `k = |S|` and `s = ∑_{i ∈ S} i`. -/
noncomputable def fS (S : Finset (ZMod p)) : CRing p :=
  omegaPoly p ^ S.card - (cGen p ^ S.card).coeff (-(∑ i ∈ S, i))

/-- The three-cycle form `Ψ(c) = ∑_{{S_1,S_2,S_3}} ∏_j (|S_j| - 1)! f_c(S_j)`, written as `1/6` times the sum over
the ordered partitions `(part⁻¹ 0, part⁻¹ 1, part⁻¹ 2)` given by the surjections `part : 𝔽_p → Fin 3`. -/
noncomputable def PsiPoly : CRing p :=
  C (6 : ZMod p)⁻¹ * ∑ part ∈ univ.filter (fun part : ZMod p → Fin 3 => Function.Surjective part),
    ∏ j : Fin 3, C (((#{x | part x = j} - 1)! : ℕ) : ZMod p) * fS p {x | part x = j}

/-- `Ψ(c)` for `c ∈ 𝔽_p[C_p]`. -/
noncomputable def PsiEval (c : AddMonoidAlgebra (ZMod p) (ZMod p)) : ZMod p :=
  eval (fun d => c.coeff d) (PsiPoly p)

end AlonTarsiTwoP
