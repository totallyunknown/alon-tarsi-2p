/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.ThreeCycleCount
import AlonTarsiTwoP.AffineDetermination
import AlonTarsiTwoP.Inversion

/-!
# The `p`-content of the source (Proposition 4.2)

* `three_cycle_form` (**Lemma 4.6**): `h(c) = (ᾱ - 4β̄) ω(c)^p + 4 Ψ(c)`; consequence `q_eq_Psi`:
  `ω^{p^2-2p} q(c) = 4 (ω^{p^2-2p} Ψ(c) - Ψ(c^{p-1}))`, i.e. `q(c) = 4 (Ψ(c) - ω(c)^{2p} Ψ(c⁻¹))`.
* `source_content` (**Proposition 4.2**): for primes `p ≥ 5`, coefficientwise `p^3 ∣ Ξ(K)` and `p^4 ∣ Ξ(circ c)`.

Lemma 4.6 is proved by comparing coefficients: at an exponent `m` with `∑ m = p` and all `m_d < p` the coefficient of
`h` is `4 b_3(M_m)`, and the rotation-invariant routings with three cycles give `b_3(M_m) ≡ [c^m] Ψ`
(`coefA_nonpure`, `coeff_PsiPoly` in `AlonTarsiTwoP.ThreeCycleCount`); at the pure exponents `c_d^p` the coefficients
of `h` and `Ψ` do not depend on `d` (`frobRoot_affine`, `threeCount_const`) and are `ᾱ` and `β̄`.

The first statement is Lemma 4.5 (`Xi_coeffDvd`). For the second, `(Ξ/p^3)(circ c) ≡ q(c)^p (mod p)`; by Lemma 4.6
and Lemma 4.7 the form `q` vanishes at every point with `ω(c) = 1` (`qForm_vanish`; in `𝔽_p[C_p]`, `c^p = ω(c)` by
Frobenius, so `c^{p-1} = c⁻¹` there), it is homogeneous of degree `p` (`frobRoot_isHomogeneous`) and invariant under
the affine substitutions (`frobRoot_affine`, from the row and column invariance of `Ξ`), and by Lemma 4.8 `q = 0`
(`qForm_eq_zero`).
-/

namespace AlonTarsiTwoP

open Finset MvPolynomial AlonTarsiOrders

variable {p : ℕ} [Fact p.Prime]

/-! ## Group ring evaluations and affine invariance -/

/-- The Frobenius roots are forms of degree `p`. -/
lemma frobRoot_isHomogeneous (F : KRing p) : (frobRoot p F).IsHomogeneous p := by
  refine IsHomogeneous.sum _ _ _ fun m hm => IsHomogeneous.C_mul (isHomogeneous_monomial _ ?_) _
  rw [Finsupp.degree_eq_sum]
  simpa using circExps_sum hm

/-- The element `∑_d x_d P^d` of `𝔽_p[C_p]`. -/
noncomputable def toGR (x : ZMod p → ZMod p) : AddMonoidAlgebra (ZMod p) (ZMod p) :=
  ∑ d, AddMonoidAlgebra.single d (x d)

lemma toGR_coeff (x : ZMod p → ZMod p) (d : ZMod p) : (toGR x).coeff d = x d := by
  rw [toGR, AddMonoidAlgebra.coeff_sum]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma map_cGen (x : ZMod p → ZMod p) :
    AddMonoidAlgebra.mapRingHom (ZMod p) (eval x) (cGen p) = toGR x := by
  rw [cGen, map_sum]
  simp [toGR]

lemma eval_coeff_cGen_pow (x : ZMod p → ZMod p) (k : ℕ) (d : ZMod p) :
    eval x ((cGen p ^ k).coeff d) = (toGR x ^ k).coeff d := by
  rw [← AddMonoidAlgebra.coeff_mapRingHom, map_pow, map_cGen]

lemma eval_PsiPoly (x : ZMod p → ZMod p) : eval x (PsiPoly p) = PsiEval p (toGR x) := by
  rw [PsiEval, show (fun d => (toGR x).coeff d) = x from funext (toGR_coeff x)]

lemma eval_substPowPred (x : ZMod p → ZMod p) (Q : CRing p) :
    eval x (substPowPred p Q) = eval (fun d => (toGR x ^ (p - 1)).coeff d) Q := by
  rw [substPowPred]
  show eval₂Hom (RingHom.id _) x (bind₁ _ Q) = _
  rw [eval₂Hom_bind₁]
  show eval₂Hom (RingHom.id _) _ Q = eval₂Hom (RingHom.id _) _ Q
  congr 2
  funext d
  exact eval_coeff_cGen_pow x (p - 1) d

/-- Frobenius in `𝔽_p[C_p]`: `c^p = ω(c)`. -/
lemma toGR_pow_p (x : ZMod p → ZMod p) : toGR x ^ p = AddMonoidAlgebra.single 0 (∑ d, x d) := by
  have hinj : Function.Injective (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod p))) := by
    intro a b h
    have := congrArg (fun f : AddMonoidAlgebra (ZMod p) (ZMod p) => f.coeff 0) h
    simpa [AddMonoidAlgebra.coe_algebraMap] using this
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod p)) p := charP_of_injective_algebraMap hinj p
  rw [toGR, sum_pow_char, show AddMonoidAlgebra.single (0 : ZMod p) (∑ d, x d) =
    AddMonoidAlgebra.singleAddHom (0 : ZMod p) (∑ d, x d) from rfl, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [AddMonoidAlgebra.singleAddHom_apply]
  rw [AddMonoidAlgebra.single_pow, ZMod.pow_card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The Frobenius root of a polynomial invariant under row and column permutations is invariant under the affine
substitutions `c_d ↦ c_{ad+b}`. -/
lemma frobRoot_affine (F : KRing p)
    (hF : ∀ σ τ : Equiv.Perm (Fin p), rename (fun ij => (σ ij.1, τ ij.2)) F = F)
    (a b : ZMod p) (ha : a ≠ 0) : rename (fun i => a * i + b) (frobRoot p F) = frobRoot p F := by
  -- the affine bijections
  let g : Equiv.Perm (ZMod p) :=
    { toFun := fun x => a * x + b, invFun := fun y => a⁻¹ * (y - b),
      left_inv := fun x => by field_simp; ring, right_inv := fun y => by field_simp; ring }
  let gm : Equiv.Perm (ZMod p) :=
    { toFun := fun x => a * x, invFun := fun y => a⁻¹ * y,
      left_inv := fun x => by field_simp, right_inv := fun y => by field_simp }
  let σ : Equiv.Perm (Fin p) := (finZ.trans gm).trans finZ.symm
  let τ : Equiv.Perm (Fin p) := (finZ.trans g).trans finZ.symm
  have hσ : ∀ i, finZ (σ i) = a * finZ i := fun i => by simp [σ, gm]
  have hτ : ∀ j, finZ (τ j) = a * finZ j + b := fun j => by simp [τ, g]
  -- coefficients are invariant
  have hcoeff : ∀ m : ZMod p → ℕ, F.coeff (expK (circExp p (m ∘ g))) = F.coeff (expK (circExp p m)) := by
    intro m
    set e : (Fin p × Fin p) ≃ (Fin p × Fin p) := Equiv.prodCongr σ τ
    have h1 : Finsupp.mapDomain e (expK (circExp p (m ∘ g))) = expK (circExp p m) := by
      ext ij
      rw [Finsupp.mapDomain_equiv_apply]
      simp only [expK, Finsupp.coe_equivFunOnFinite_symm, e, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Prod.map]
      show m (g (finZ (τ.symm ij.2) - finZ (σ.symm ij.1))) = m (finZ ij.2 - finZ ij.1)
      congr 1
      have h2 := hσ (σ.symm ij.1)
      have h3 := hτ (τ.symm ij.2)
      simp only [Equiv.apply_symm_apply] at h2 h3
      show a * ((finZ (τ.symm ij.2)) - finZ (σ.symm ij.1)) + b = finZ ij.2 - finZ ij.1
      rw [h2, h3]; ring
    rw [← h1, ← coeff_rename_mapDomain _ e.injective, show (⇑e : Fin p × Fin p → Fin p × Fin p) =
      fun ij => (σ ij.1, τ ij.2) from rfl, hF]
  rw [frobRoot, map_sum]
  simp only [map_mul, rename_C, rename_monomial]
  refine Finset.sum_nbij' (fun m => m ∘ g.symm) (fun m => m ∘ g) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_circExps_iff] at hm ⊢
    exact (Equiv.sum_comp g.symm m).trans hm
  · intro m hm
    rw [mem_circExps_iff] at hm ⊢
    exact (Equiv.sum_comp g m).trans hm
  · intro m _; funext d; simp
  · intro m _; funext d; simp
  · intro m _
    have hmd : Finsupp.mapDomain (fun i => a * i + b) (Finsupp.equivFunOnFinite.symm m) =
        Finsupp.equivFunOnFinite.symm (m ∘ g.symm) := by
      ext d
      rw [show (fun i => a * i + b) = (g : ZMod p → ZMod p) from rfl, Finsupp.mapDomain_equiv_apply]
      rfl
    rw [hmd]
    congr 3
    have := hcoeff (m ∘ g.symm)
    rw [show (m ∘ g.symm) ∘ g = m by funext d; simp] at this
    rw [this]

/-! ## Lemma 4.6 -/

lemma fvec_eq_single_iff (κ : ZMod p → ZMod p) (d : ZMod p) :
    fvec κ = Finsupp.single d p ↔ κ = fun _ => d := by
  constructor
  · intro h
    funext e
    by_contra hne
    have h1 := DFunLike.congr_fun h (κ e)
    rw [fvec_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at h1
    exact (card_ne_zero.2 ⟨e, by simp⟩) h1
  · rintro rfl
    ext d'
    rw [fvec_apply, Finsupp.single_apply]
    by_cases h : d = d'
    · subst h; simp
    · simp [h]

/-- **Lemma 4.6** (three-cycle form). `h(c) = (ᾱ - 4β̄) ω(c)^p + 4 Ψ(c)` with `ᾱ = A(I)/p^3` and `β̄ = Ψ(δ)`.
The coefficients of `h` at the non-pure exponents come from the routing count (`coefA_nonpure`), those of `Ψ` from
`coeff_PsiPoly`; at the pure exponents `c_d^p` both are constant in `d` (`frobRoot_affine`, `threeCount_const`). -/
theorem three_cycle_form (hp5 : 5 ≤ p) :
    hForm p = C (alphaBar p - 4 * betaBar p) * omegaPoly p ^ p + 4 * PsiPoly p := by
  have hp := (Fact.out : p.Prime)
  have hpd : ∀ d : ZMod p, ∑ d', (Finsupp.single d p) d' = p := fun d => by
    simp only [Finsupp.single_apply, sum_ite_eq, mem_univ, ↓reduceIte]
  -- the pure coefficients of `h` agree
  have hh_trans : ∀ d, (hForm p).coeff (Finsupp.single d p) = (hForm p).coeff (Finsupp.single 0 p) := by
    intro d
    have h := frobRoot_affine (srcA p) (fun σ τ => srcA_perm σ τ) 1 d one_ne_zero
    have hinj : Function.Injective (fun i : ZMod p => 1 * i + d) := fun a b h => by simpa using h
    have := coeff_rename_mapDomain (fun i : ZMod p => 1 * i + d) hinj (frobRoot p (srcA p)) (Finsupp.single 0 p)
    rw [h, Finsupp.mapDomain_single, mul_zero, zero_add] at this
    exact this
  -- `ᾱ` is the coefficient of `c_0^p`
  have halpha : alphaBar p = (hForm p).coeff (Finsupp.single 0 p) := by
    rw [coeff_hForm, ite_eq_left (hpd 0), alphaBar, aeval_one_srcA]
    congr 4
    funext i j
    simp only [circExp, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij]
      split_ifs with h
      · exact absurd (finZ.injective (sub_eq_zero.1 h.symm).symm) hij
      · rfl
  -- `β̄ = G(const 0)`
  have hbeta : betaBar p = (threeCount p (fun _ => 0) : ZMod p) := by
    rw [betaBar, PsiPoly_eq_sum hp5, map_sum]
    rw [sum_eq_single (fun _ => (0 : ZMod p))]
    · simp
    · intro κ _ hκ
      obtain ⟨e, he⟩ : ∃ e, κ e ≠ 0 := by
        by_contra h; push Not at h; exact hκ (funext h)
      simp only [map_mul, map_natCast, map_prod, eval_X]
      rw [prod_eq_zero (mem_univ e) (by simp [he]), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  ext n
  rw [MvPolynomial.coeff_add, coeff_C_mul, show (4 : CRing p) = C 4 from (map_ofNat C 4).symm, coeff_C_mul,
    coeff_omegaPoly_pow, coeff_PsiPoly hp5]
  by_cases hpure : ∃ d, n = Finsupp.single d p
  · obtain ⟨d, rfl⟩ := hpure
    rw [hh_trans d, ← halpha, sum_eq_single d, ite_eq_left rfl, sum_eq_single (fun _ => d)]
    · rw [ite_eq_left ((fvec_eq_single_iff _ d).2 rfl), threeCount_const, ← hbeta]
      ring
    · intro κ _ hκ
      exact ite_eq_right (fun h => hκ ((fvec_eq_single_iff κ d).1 h))
    · intro h; exact absurd (mem_univ _) h
    · intro d' _ hd'
      refine ite_eq_right fun h => hd' ?_
      have := DFunLike.congr_fun h d
      rw [Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl] at this
      by_contra hne
      rw [ite_eq_right hne] at this
      omega
    · intro h; exact absurd (mem_univ _) h
  · push Not at hpure
    have hω : ∑ d : ZMod p, (if Finsupp.single d p = n then (1 : ZMod p) else 0) = 0 :=
      sum_eq_zero fun d _ => ite_eq_right fun h => hpure d h.symm
    rw [hω, mul_zero, zero_add, coeff_hForm]
    by_cases hsum : ∑ d, n d = p
    · have hlt : ∀ d, n d < p := by
        intro d
        by_contra hge
        push Not at hge
        apply hpure d
        have hle : n d ≤ ∑ d', n d' := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
        have hnd : n d = p := by omega
        ext d'
        rw [Finsupp.single_apply]
        by_cases h : d = d'
        · subst h; simp [hnd]
        · rw [ite_eq_right h]
          have := add_sum_erase univ (fun d => n d) (mem_univ d)
          rw [hsum, hnd] at this
          have h0 : ∑ x ∈ univ.erase d, n x = 0 := by omega
          exact (sum_eq_zero_iff.1 h0) d' (by simp [Ne.symm h])
      rw [ite_eq_left hsum, coefA_nonpure hp5 _ hsum hlt, sum_filter]
      congr 1
      refine sum_congr rfl fun κ _ => ?_
      congr 1
      apply propext
      constructor
      · intro h; ext d; rw [fvec_apply]; exact h d
      · intro h d; rw [← fvec_apply]; exact DFunLike.congr_fun h d
    · rw [ite_eq_right hsum]
      have hz : ∀ κ : ZMod p → ZMod p, fvec κ ≠ n := by
        intro κ h
        apply hsum
        rw [← h]
        simp only [fvec_apply]
        rw [← card_eq_sum_card_fiberwise (fun e _ => mem_univ (κ e)), card_univ, ZMod.card]
      rw [sum_eq_zero fun κ _ => ite_eq_right (hz κ), mul_zero]

/-- The augmentation `ε(∑_d y_d P^d) = ∑_d y_d` of `𝔽_p[c][C_p]` as a ring homomorphism. -/
noncomputable def augm : CGroupRing p →ₐ[CRing p] CRing p := AddMonoidAlgebra.lift (CRing p) (CRing p) (ZMod p) 1

lemma augm_apply (y : CGroupRing p) : augm y = ∑ d, y.coeff d := by
  rw [augm, AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · simp
  · simp

lemma augm_cGen : augm (cGen p) = omegaPoly p := by
  rw [cGen, map_sum, omegaPoly]
  simp [augm]

lemma substPowPred_omega : substPowPred p (omegaPoly p) = omegaPoly p ^ (p - 1) := by
  rw [omegaPoly, map_sum]
  simp only [substPowPred, bind₁_X_right]
  rw [← augm_apply, map_pow, augm_cGen, omegaPoly]

/-- **Lemma 4.6**, consequence: `q(c) = 4 (Ψ(c) - ω(c)^{2p} Ψ(c⁻¹))`, in the form
`ω^{p^2-2p} q(c) = 4 (ω^{p^2-2p} Ψ(c) - Ψ(c^{p-1}))`. -/
theorem q_eq_Psi (hp5 : 5 ≤ p) :
    omegaPoly p ^ (p ^ 2 - 2 * p) * qForm p =
      4 * (omegaPoly p ^ (p ^ 2 - 2 * p) * PsiPoly p - substPowPred p (PsiPoly p)) := by
  have hp := (Fact.out : p.Prime)
  rw [q_eq_h hp5, three_cycle_form hp5, map_add, map_mul, map_mul, map_pow, substPowPred_omega,
    show substPowPred p (C (alphaBar p - 4 * betaBar p)) = C (alphaBar p - 4 * betaBar p) from
      (substPowPred p).commutes _, show substPowPred p (4 : CRing p) = 4 from map_ofNat _ 4, ← pow_mul]
  have hexp : (p - 1) * p = p ^ 2 - 2 * p + p := by
    have h2 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
    rw [Nat.sub_mul, one_mul, sq]
    omega
  rw [hexp, pow_add]
  ring


/-! ## The form `q` vanishes -/

/-- `q` vanishes at every point with `ω(c) = 1` (Lemmas 4.6 and 4.7). -/
lemma qForm_vanish (hp5 : 5 ≤ p) (x : ZMod p → ZMod p) (hx : ∑ i, x i = 1) : eval x (qForm p) = 0 := by
  have hp := (Fact.out : p.Prime)
  have h := congrArg (eval x) (q_eq_Psi hp5)
  have hω : eval x (omegaPoly p) = 1 := by simp [omegaPoly, hx]
  rw [map_mul, map_pow, hω, one_pow, one_mul, map_mul, map_sub, map_mul, map_pow, hω, one_pow, one_mul,
    eval_substPowPred, eval_PsiPoly] at h
  have hcd : toGR x * toGR x ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, toGR_pow_p, hx, AddMonoidAlgebra.one_def]
  have hinv := inversion hp5 (toGR x) (toGR x ^ (p - 1)) (by simpa [toGR_coeff] using hx) hcd
  rw [h, show eval (fun d => (toGR x ^ (p - 1)).coeff d) (PsiPoly p) = PsiEval p (toGR x ^ (p - 1)) from rfl,
    ← hinv, sub_self, mul_zero]

omit [Fact p.Prime] in
/-- `Ξ` is invariant under independent permutations of the rows and of the columns of `K`. -/
lemma Xi_perm (σ τ : Equiv.Perm (Fin p)) : rename (fun ij => (σ ij.1, τ ij.2)) (Xi p) = Xi p := by
  rw [Xi, map_sub, srcA_perm, srcB_perm]

/-- `q = 0` (the second part of the proof of Proposition 4.2). -/
theorem qForm_eq_zero (hp5 : 5 ≤ p) : qForm p = 0 := by
  have hp2 : p ≠ 2 := by omega
  exact affine_determination hp2 (qForm p) (frobRoot_isHomogeneous _)
    (frobRoot_affine _ Xi_perm) (qForm_vanish hp5)

/-! ## Proposition 4.2 -/

/-- **Proposition 4.2** (the `p`-content of the source). For primes `p ≥ 5`, coefficientwise `p^3 ∣ Ξ(K)` and
`p^4 ∣ Ξ(circ c)`. -/
theorem source_content (hp5 : 5 ≤ p) :
    CoeffDvd ((p : ℤ) ^ 3) (Xi p) ∧ CoeffDvd ((p : ℤ) ^ 4) (circSubst p (Xi p)) := by
  have hp := (Fact.out : p.Prime)
  refine ⟨Xi_coeffDvd hp hp5, ?_⟩
  obtain ⟨F, hF, hFq⟩ := frobenius_root_Xi hp5
  rw [qForm_eq_zero hp5, zero_pow hp.ne_zero] at hFq
  intro m
  rw [hF, coeff_C_mul, pow_succ]
  refine mul_dvd_mul_left _ ?_
  have := congrArg (fun f => f.coeff m) hFq
  simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this

end AlonTarsiTwoP
