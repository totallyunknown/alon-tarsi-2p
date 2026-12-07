/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Compression
import AlonTarsiTwoP.Compound

/-!
# An exterior algebra model (Section 2.4)

Let `ℱ = Λ^{p^2}(ℤ^p ⊗ ℤ^{2p})`. The basis `f_{ia}` (`i ∈ [p]`, `a ∈ [2p]`) of `ℤ^p ⊗ ℤ^{2p}` is ordered by `i` and
then by `a` (`FBasis p = Lex (Fin p × Fin (2p))`), and the basis of `ℱ` consists of the ordered wedges `f_A` of the
`p^2`-subsets `A` (`FIdx p`). Operators on `ℱ` are matrices indexed by `FIdx p`.

* `compound k X`: the matrix of `Λ^k(X)` in the basis of ordered wedges, i.e. the matrix of `k × k` minors.
* `rho K = Λ^{p^2}(K ⊗ I_{2p})` for a `p × p` matrix `K` over a commutative ring.
* `hodgeMat k`: the integral orthogonal Hodge star, `⋆ f_A = sgn(A, Aᶜ) f_{Aᶜ}`; `hodgeConj X = ⋆ X ⋆⁻¹` is the Hodge
  conjugation `σ`.
* `Theta p = [Z^J] ρ(Z)`: the coefficient of the monomial `∏_{i,j} z_ij` in `ρ(Z)` for the generic `p × p` matrix `Z`.
* `fEmb I = {(i, a) : a ∈ I_i}`: the basis vector `f_I = ⋀_i (f_{i,s_1} ∧ ⋯ ∧ f_{i,s_p})` of `ℱ` belonging to the
  basis vector `e_I` of `W`.

## Main statements

* `compound_mul` (Cauchy-Binet), `compound_one`, `compound_transpose`; `rho_mul`, `rho_one`, `rho_transpose`,
  `rho_map`: `ρ` is a multiplicative functor commuting with transposition and ring homomorphisms.
* `hodgeMat_mul_self`, `hodgeConj_mul`: `⋆⋆ = (-1)^(k^2)`, and `σ` is multiplicative.
* `particle_hole` (**equation (2.2)**): `σ(ρ(K)) = det(K)^{2p} ρ(K^{-T})` for invertible `K`.
* `rho_perm_mul_Theta` and companions (**equation (2.3)**): `ρ(P) Θ = Θ ρ(P) = Θ` and the same for `σ(Θ)`, for every
  permutation matrix `P`.
* `trace_rho`: `Tr_ℱ ρ(Y) = [t^{p^2}] det(I + tY)^{2p}`.
* Lemma 2.4 (`fock_model`) is proved in `FockModel.lean`.
-/

namespace AlonTarsiTwoP

open Finset Matrix
open scoped Nat


/-! ## The space `ℱ` -/

variable (p : ℕ)

/-- The basis `f_{ia}` of `ℤ^p ⊗ ℤ^{2p}`, ordered by `i` and then by `a`. -/
abbrev FBasis := Lex (Fin p × Fin (2 * p))

/-- The basis of `ℱ = Λ^{p^2}(ℤ^p ⊗ ℤ^{2p})`: the `p^2`-subsets of `FBasis p`. -/
abbrev FIdx := KSub (FBasis p) (p ^ 2)

variable {p}

/-- The matrix of `K ⊗ I_{2p}`: `(K ⊗ I) f_{ia} = ∑_j K_{ji} f_{ja}`. -/
def tensorId {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) : Matrix (FBasis p) (FBasis p) R :=
  fun x y => if (ofLex x).2 = (ofLex y).2 then K (ofLex x).1 (ofLex y).1 else 0

/-- `ρ(K) = Λ^{p^2}(K ⊗ I_{2p})`. -/
def rho {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) : Matrix (FIdx p) (FIdx p) R :=
  compound (p ^ 2) (tensorId K)

/-- The Hodge conjugation `σ` on operators on `ℱ`. -/
noncomputable abbrev sigmaF {R : Type*} [CommRing R] (X : Matrix (FIdx p) (FIdx p) R) :
    Matrix (FIdx p) (FIdx p) R :=
  hodgeConj (p ^ 2) X

variable (p)

/-- `Θ = [Z^J] ρ(Z)`: the coefficient of `∏_{i,j} z_ij` in `ρ(Z)` for the generic `p × p` matrix `Z`. -/
noncomputable def Theta : Matrix (FIdx p) (FIdx p) ℤ := fun B A =>
  (rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ) B A).coeff (allOnesExp p)

/-- The generic `p × p` matrices `X_0, …, X_{m-1}` in independent variables (entry `(x, y)` of `X_i` is the variable
`(i, x, y)`). -/
noncomputable def genMats (m : ℕ) (i : Fin m) : Matrix (Fin p) (Fin p) (MvPolynomial (Fin m × Fin p × Fin p) ℤ) :=
  fun x y => MvPolynomial.X (i, x, y)

variable {p}

/-- The set `{(i, a) : a ∈ I_i}` of the basis vector `f_I` has `p^2` elements. -/
lemma card_fEmb (I : Tup p) : #{x : FBasis p | (ofLex x).2 ∈ (I (ofLex x).1).1} = p ^ 2 := by
  rw [card_filter]
  rw [← Fintype.sum_equiv toLex (fun y : Fin p × Fin (2 * p) => if y.2 ∈ (I y.1).1 then 1 else 0) _ (fun y => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [sum_boole]
  have : ∀ i : Fin p, (#{a : Fin (2 * p) | a ∈ (I i).1} : ℕ) = p := fun i => by
    rw [filter_mem_eq_inter, univ_inter, (I i).2]
  simp only [Nat.cast_id, this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sq]

/-- The basis vector `f_I = ⋀_i (f_{i,s_1} ∧ ⋯ ∧ f_{i,s_p})` of `ℱ` belonging to `e_I`, `I_i = {s_1 < ⋯ < s_p}`. -/
def fEmb (I : Tup p) : FIdx p := ⟨univ.filter fun x : FBasis p => (ofLex x).2 ∈ (I (ofLex x).1).1, card_fEmb I⟩

/-! ## Multiplicativity of `ρ` -/

lemma card_FBasis : Fintype.card (FBasis p) = 2 * p ^ 2 := by
  simp only [FBasis, Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]; ring

/-- `(KL) ⊗ I = (K ⊗ I)(L ⊗ I)`. -/
lemma tensorId_mul {R : Type*} [CommRing R] (K L : Matrix (Fin p) (Fin p) R) :
    tensorId (K * L) = tensorId K * tensorId L := by
  ext x y
  simp only [tensorId, mul_apply]
  rw [← Fintype.sum_equiv toLex (fun z : Fin p × Fin (2 * p) =>
    (if (ofLex x).2 = z.2 then K (ofLex x).1 z.1 else 0) * if z.2 = (ofLex y).2 then L z.1 (ofLex y).1 else 0) _
    (fun z => rfl), Fintype.sum_prod_type]
  by_cases h : (ofLex x).2 = (ofLex y).2
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (ofLex x).2]
    · rw [ite_eq_left rfl, ite_eq_left h]
    · intro b _ hb; rw [ite_eq_right (Ne.symm hb), zero_mul]
    · intro h'; exact absurd (mem_univ _) h'
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (ofLex x).2 = b
    · rw [ite_eq_right (fun h' => h (hb.trans h')), mul_zero]
    · rw [ite_eq_right hb, zero_mul]

/-- `1 ⊗ I = 1`. -/
lemma tensorId_one {R : Type*} [CommRing R] : tensorId (1 : Matrix (Fin p) (Fin p) R) = 1 := by
  ext x y
  simp only [tensorId, one_apply]
  by_cases h2 : (ofLex x).2 = (ofLex y).2
  · rw [ite_eq_left h2]
    by_cases h1 : (ofLex x).1 = (ofLex y).1
    · rw [ite_eq_left h1, ite_eq_left (ofLex.injective (Prod.ext h1 h2))]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (by rw [h]))]
  · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (by rw [h]))]

/-- `K^T ⊗ I = (K ⊗ I)^T`. -/
lemma tensorId_transpose {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) :
    tensorId Kᵀ = (tensorId K)ᵀ := by
  ext x y
  simp only [tensorId, transpose_apply]
  by_cases h : (ofLex x).2 = (ofLex y).2
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- `f(K) ⊗ I = f(K ⊗ I)` for a ring homomorphism `f`. -/
lemma tensorId_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (K : Matrix (Fin p) (Fin p) R) :
    tensorId (K.map f) = (tensorId K).map f := by
  ext x y
  simp only [tensorId, map_apply]
  split_ifs <;> simp

/-- `ρ` is multiplicative. -/
theorem rho_mul {R : Type*} [CommRing R] (K L : Matrix (Fin p) (Fin p) R) : rho (K * L) = rho K * rho L := by
  rw [rho, tensorId_mul, compound_mul]; rfl

/-- `ρ(1) = 1`. -/
theorem rho_one {R : Type*} [CommRing R] : rho (1 : Matrix (Fin p) (Fin p) R) = 1 := by
  rw [rho, tensorId_one, compound_one]

/-- `ρ(K^T) = ρ(K)^T`. -/
theorem rho_transpose {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) : rho Kᵀ = (rho K)ᵀ := by
  rw [rho, tensorId_transpose, compound_transpose]; rfl

/-- `ρ` commutes with ring homomorphisms applied entrywise. -/
theorem rho_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (K : Matrix (Fin p) (Fin p) R) :
    rho (K.map f) = (rho K).map f := by
  ext B A
  rw [rho, rho, tensorId_map, map_apply, compound, compound, f.map_det]
  rfl


/-! ## Traces of compound matrices -/

/-- The trace of the compound matrix is the sum of the principal minors, the coefficient of `t^k` in
`det(I + tX)`. -/
lemma trace_compound {κ : Type*} [Fintype κ] [LinearOrder κ] {R : Type*} [CommRing R] (k : ℕ)
    (X : Matrix κ κ R) :
    trace (compound k X) = ((1 + (Polynomial.X : Polynomial R) • X.map Polynomial.C).det).coeff k := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors,
    Finset.sum_subtype (powersetCard k univ) (p := fun s : Finset κ => s.card = k) (fun s => by simp)]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [Matrix.diag, compound]
  have : X.submatrix A.enum A.enum =
      (X.submatrix (Subtype.val : A.1 → κ) Subtype.val).submatrix (A.1.orderIsoOfFin A.2).toEquiv
        (A.1.orderIsoOfFin A.2).toEquiv := by
    ext i j
    simp [KSub.enum, Finset.coe_orderIsoOfFin_apply]
  rw [this, det_submatrix_equiv_self]

/-- `det(K ⊗ I_{2p}) = det(K)^{2p}`. -/
lemma det_tensorId {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) :
    (tensorId K).det = K.det ^ (2 * p) := by
  have h : tensorId K = (blockDiagonal fun _ : Fin (2 * p) => K).submatrix ofLex ofLex := by
    refine Matrix.ext fun x y => ?_
    simp only [submatrix_apply, blockDiagonal_apply, tensorId]
  rw [h, det_submatrix_equiv_self, det_blockDiagonal, prod_const, card_univ, Fintype.card_fin]

/-- `K ⊗ I_{2p}` is block diagonal. -/
lemma det_one_add_tensorId {R : Type*} [CommRing R] (Y : Matrix (Fin p) (Fin p) R) :
    (1 + (Polynomial.X : Polynomial R) • (tensorId Y).map Polynomial.C).det =
      (1 + (Polynomial.X : Polynomial R) • Y.map Polynomial.C).det ^ (2 * p) := by
  have h : (1 + (Polynomial.X : Polynomial R) • (tensorId Y).map Polynomial.C) =
      (blockDiagonal fun _ : Fin (2 * p) => 1 + (Polynomial.X : Polynomial R) • Y.map Polynomial.C).submatrix
        ofLex ofLex := by
    refine Matrix.ext fun x y => ?_
    simp only [submatrix_apply, blockDiagonal_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, tensorId,
      one_apply]
    by_cases h2 : (ofLex x).2 = (ofLex y).2
    · rw [ite_eq_left h2, ite_eq_left h2]
      by_cases h1 : (ofLex x).1 = (ofLex y).1
      · have hxy : x = y := by
          apply ofLex.injective (Prod.ext h1 h2)
        subst hxy; simp
      · have hxy : x ≠ y := fun h => h1 (by rw [h])
        rw [ite_eq_right hxy, ite_eq_right h1]
    · have hxy : x ≠ y := fun h => h2 (by rw [h])
      rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hxy]; simp
  rw [h, det_submatrix_equiv_self, det_blockDiagonal, prod_const, card_univ, Fintype.card_fin]

variable (p) in
/-- The all-ones exponent is invariant under the transposition of the variables. -/
lemma mapDomain_swap_allOnesExp : Finsupp.mapDomain Prod.swap (allOnesExp p) = allOnesExp p := by
  ext ⟨i, j⟩
  have := Finsupp.mapDomain_apply_of_injective Prod.swap_injective (allOnesExp p) (j, i)
  simpa using this

/-! ## Equations (2.2) and (2.3) -/

/-- **Equation (2.2)** (particle-hole identity). For an invertible `p × p` matrix `K` over a commutative ring,
`σ(ρ(K)) = det(K)^{2p} ρ(K^{-T})`. -/
theorem particle_hole {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) (hK : IsUnit K.det) :
    sigmaF (rho K) = K.det ^ (2 * p) • rho (K⁻¹)ᵀ := by
  have hdet := det_tensorId K
  have hunit : IsUnit (tensorId K).det := hdet ▸ hK.pow _
  have hinv : (tensorId K)⁻¹ = tensorId K⁻¹ :=
    inv_eq_right_inv (by rw [← tensorId_mul, mul_nonsing_inv _ hK, tensorId_one])
  rw [sigmaF, rho, hodgeConj_compound (by rw [card_FBasis]; ring) _ hunit, hdet, hinv, ← tensorId_transpose]
  rfl

/-- `σ(ρ(P)) = ρ(P)` for every permutation matrix `P`. -/
theorem sigma_rho_perm {R : Type*} [CommRing R] (π : Equiv.Perm (Fin p)) :
    sigmaF (rho (π.permMatrix R)) = rho (π.permMatrix R) := by
  have hdet : (π.permMatrix R).det = ((Equiv.Perm.sign π : ℤ) : R) := by
    rw [det_permutation]
  have hunit : IsUnit (π.permMatrix R).det := by
    rw [hdet]
    exact ((Equiv.Perm.sign π).isUnit.map (Int.castRingHom R) : _)
  have hmul : π.permMatrix R * (π.permMatrix R)ᵀ = 1 := by
    rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  have hinv : (π.permMatrix R)⁻¹ = (π.permMatrix R)ᵀ := inv_eq_right_inv hmul
  rw [particle_hole _ hunit, hinv, transpose_transpose, hdet]
  have : ((Equiv.Perm.sign π : ℤ) : R) ^ (2 * p) = 1 := by
    rw [pow_mul, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]; simp
  rw [this, one_smul]

/-! ## Permutation invariance of `Θ` -/

/-- Coefficientwise extraction of the monomial `m` from a matrix of polynomials. -/
noncomputable def coeffMat {ι σ : Type*} (m : σ →₀ ℕ) (Q : Matrix ι ι (MvPolynomial σ ℤ)) : Matrix ι ι ℤ :=
  fun B A => (Q B A).coeff m

lemma coeffMat_C_mul {ι σ : Type*} [Fintype ι] (m : σ →₀ ℕ) (M : Matrix ι ι ℤ)
    (Q : Matrix ι ι (MvPolynomial σ ℤ)) : coeffMat m (M.map MvPolynomial.C * Q) = M * coeffMat m Q := by
  ext B A
  simp only [coeffMat, mul_apply, map_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]

lemma coeffMat_mul_C {ι σ : Type*} [Fintype ι] (m : σ →₀ ℕ) (M : Matrix ι ι ℤ)
    (Q : Matrix ι ι (MvPolynomial σ ℤ)) : coeffMat m (Q * M.map MvPolynomial.C) = coeffMat m Q * M := by
  ext B A
  simp only [coeffMat, mul_apply, map_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

lemma coeffMat_map_rename {ι σ : Type*} (e : σ ≃ σ) (m : σ →₀ ℕ) (hm : Finsupp.mapDomain e m = m)
    (Q : Matrix ι ι (MvPolynomial σ ℤ)) :
    coeffMat m (Q.map (MvPolynomial.rename e).toRingHom) = coeffMat m Q := by
  ext B A
  simp only [coeffMat, map_apply]
  conv_lhs => rw [← hm]
  exact MvPolynomial.coeff_rename_mapDomain _ e.injective _ _

variable (p) in
/-- The all-ones exponent is invariant under every permutation of the variables. -/
lemma mapDomain_equiv_allOnesExp (e : (Fin p × Fin p) ≃ (Fin p × Fin p)) :
    Finsupp.mapDomain e (allOnesExp p) = allOnesExp p := by
  ext x
  have := Finsupp.mapDomain_apply_of_injective e.injective (allOnesExp p) (e.symm x)
  simp

lemma Theta_eq_coeffMat : Theta p = coeffMat (allOnesExp p) (rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)) :=
  rfl

lemma permMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (π : Equiv.Perm (Fin p)) :
    (π.permMatrix R).map f = π.permMatrix S := by
  ext i j
  simp only [map_apply, PEquiv.toMatrix_apply]
  split_ifs <;> simp

/-- **Equation (2.3)**, first part: `ρ(P) Θ = Θ ρ(P) = Θ` for every permutation matrix `P`. -/
theorem rho_perm_mul_Theta (π : Equiv.Perm (Fin p)) :
    rho (π.permMatrix ℤ) * Theta p = Theta p ∧ Theta p * rho (π.permMatrix ℤ) = Theta p := by
  set Z := Matrix.mvPolynomialX (Fin p) (Fin p) ℤ
  have hmap : ∀ σ : Equiv.Perm (Fin p), (rho (σ.permMatrix ℤ)).map MvPolynomial.C =
      rho (σ.permMatrix (MvPolynomial (Fin p × Fin p) ℤ)) := fun σ => by
    rw [← rho_map, permMatrix_map]
  constructor
  · rw [Theta_eq_coeffMat, ← coeffMat_C_mul, hmap, ← rho_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul]
    have : Z.submatrix π id = Z.map (MvPolynomial.rename (Equiv.prodCongr π (Equiv.refl _))).toRingHom := by
      ext i j; simp [Z, Matrix.mvPolynomialX]
    rw [this, rho_map, coeffMat_map_rename _ _ (mapDomain_equiv_allOnesExp p _)]
  · rw [Theta_eq_coeffMat, ← coeffMat_mul_C, hmap, ← rho_mul, Equiv.Perm.permMatrix,
      PEquiv.mul_toMatrix_toPEquiv]
    have : Z.submatrix id π.symm =
        Z.map (MvPolynomial.rename (Equiv.prodCongr (Equiv.refl _) π.symm)).toRingHom := by
      ext i j; simp [Z, Matrix.mvPolynomialX]
    rw [this, rho_map, coeffMat_map_rename _ _ (mapDomain_equiv_allOnesExp p _)]

/-- **Equation (2.3)**, second part: `ρ(P) σ(Θ) = σ(Θ) ρ(P) = σ(Θ)` for every permutation matrix `P`. -/
theorem rho_perm_mul_sigma_Theta (π : Equiv.Perm (Fin p)) :
    rho (π.permMatrix ℤ) * sigmaF (Theta p) = sigmaF (Theta p) ∧
      sigmaF (Theta p) * rho (π.permMatrix ℤ) = sigmaF (Theta p) := by
  obtain ⟨h1, h2⟩ := rho_perm_mul_Theta π
  have hs := sigma_rho_perm (R := ℤ) π
  constructor
  · conv_lhs => rw [← hs]
    rw [hodgeConj_mul card_FBasis, h1]
  · conv_lhs => rw [← hs]
    rw [hodgeConj_mul card_FBasis, h2]

/-- `Θ` is symmetric, since `ρ(Z)^T = ρ(Z^T)`. -/
theorem Theta_transpose : (Theta p)ᵀ = Theta p := by
  ext B A
  simp only [transpose_apply, Theta, rho, compound]
  set Z := Matrix.mvPolynomialX (Fin p) (Fin p) ℤ
  have h : ((tensorId Z).submatrix A.enum B.enum).det =
      MvPolynomial.rename Prod.swap ((tensorId Z).submatrix B.enum A.enum).det := by
    rw [AlgHom.map_det, ← det_transpose]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [transpose_apply, submatrix_apply, AlgHom.mapMatrix_apply, map_apply, tensorId]
    by_cases h : (ofLex (A.enum j)).2 = (ofLex (B.enum i)).2
    · rw [ite_eq_left h, ite_eq_left h.symm]
      simp [Z, Matrix.mvPolynomialX]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  rw [h, ← mapDomain_swap_allOnesExp p, MvPolynomial.coeff_rename_mapDomain _ Prod.swap_injective,
    mapDomain_swap_allOnesExp]

/-- `Tr_ℱ ρ(Y) = [t^{p^2}] det(I + tY)^{2p}`. -/
theorem trace_rho {R : Type*} [CommRing R] (Y : Matrix (Fin p) (Fin p) R) :
    trace (rho Y) =
      ((1 + (Polynomial.X : Polynomial R) • Y.map Polynomial.C).det ^ (2 * p)).coeff (p ^ 2) := by
  rw [rho, trace_compound, det_one_add_tensorId]

/-! ## Coefficient extraction -/

section CoeffExtraction

open MvPolynomial

/-- The inverse of a matrix with unit determinant commutes with ring homomorphisms. -/
lemma map_nonsing_inv {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix n n R) (hM : IsUnit M.det) : (M⁻¹).map f = (M.map f)⁻¹ := by
  refine (inv_eq_left_inv ?_).symm
  rw [← Matrix.map_mul, nonsing_inv_mul _ hM, Matrix.map_one _ (map_zero _) (map_one _)]

section Homog

variable {σ R : Type*} [CommRing R]

/-- The grading map `x_i ↦ x_i t`, from `R[x]` to `R[x][t]`. -/
noncomputable def gradeMap : MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

lemma gradeMap_monomial (n : σ →₀ ℕ) (a : R) :
    gradeMap (monomial n a) = Polynomial.C (monomial n a) * Polynomial.X ^ n.degree := by
  rw [gradeMap, aeval_monomial, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [monomial_eq, Finsupp.prod, Polynomial.C_mul, mul_assoc]

/-- The coefficient of `t^d x^m` in the grading map of `q` is the coefficient of `x^m` in `q` if `|m| = d`. -/
lemma coeff_coeff_gradeMap (q : MvPolynomial σ R) (d : ℕ) (m : σ →₀ ℕ) :
    ((gradeMap q).coeff d).coeff m = if m.degree = d then q.coeff m else 0 := by
  classical
  conv_lhs => rw [q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [gradeMap_monomial, Polynomial.coeff_C_mul_X_pow, apply_ite (fun x : MvPolynomial σ R => x.coeff m),
    coeff_monomial, AddMonoidAlgebra.coeff_zero]
  by_cases hm : m.degree = d
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp [hm]
    · intro n _ hn; simp [hn]
    · intro h; simp [notMem_support_iff.1 h]
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hn : n = m
    · subst hn; simp [Ne.symm hm]
    · simp [hn]

lemma gradeMap_of_isHomogeneous_one {q : MvPolynomial σ R} (hq : q.IsHomogeneous 1) :
    gradeMap q = Polynomial.C q * Polynomial.X := by
  ext d m
  rw [coeff_coeff_gradeMap, Polynomial.coeff_C_mul_X]
  by_cases hd : d = 1
  · subst hd
    rw [ite_eq_left rfl]
    by_cases hm : m.degree = 1
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm, hq.coeff_eq_zero hm]
  · rw [ite_eq_right hd]
    by_cases hm : m.degree = d
    · rw [ite_eq_left hm, hq.coeff_eq_zero (by omega)]; simp
    · rw [ite_eq_right hm]; simp

/-- If all entries of `M` are linear forms, the coefficient of `t^{|m|}` in `det(I + tM)^e` has the coefficient of
`x^m` of `det(I + M)^e`. -/
theorem coeff_coeff_det_one_add_X_smul {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ R))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) (e : ℕ) (m : σ →₀ ℕ) :
    (((1 + (Polynomial.X : Polynomial (MvPolynomial σ R)) • M.map Polynomial.C).det ^ e).coeff m.degree).coeff m =
      ((1 + M).det ^ e).coeff m := by
  have h : gradeMap ((1 + M).det ^ e) = (1 + (Polynomial.X : Polynomial (MvPolynomial σ R)) • M.map Polynomial.C).det ^ e := by
    rw [map_pow, AlgHom.map_det, AlgHom.mapMatrix_apply]
    congr 2
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, one_apply]
    rw [gradeMap_of_isHomogeneous_one (hM i j), mul_comm]
    split_ifs <;> simp
  rw [← h, coeff_coeff_gradeMap, ite_eq_left rfl]

end Homog

section MultiBlock

variable {R : Type*} [CommRing R]

lemma onesExp_eq_add {α β : Type*} [Fintype α] [Fintype β] :
    onesExp (α ⊕ β) = Finsupp.mapDomain Sum.inl (onesExp α) + Finsupp.mapDomain Sum.inr (onesExp β) := by
  ext x
  rcases x with a | b
  · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_of_notMem_range]
  · simp [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]

lemma mapDomain_add_eq_onesExp_iff {α β : Type*} [Fintype α] [Fintype β] (a : α →₀ ℕ) (b : β →₀ ℕ) :
    Finsupp.mapDomain Sum.inl a + Finsupp.mapDomain Sum.inr b = onesExp (α ⊕ β) ↔
      a = onesExp α ∧ b = onesExp β := by
  constructor
  · intro h
    constructor
    · ext x
      have := DFunLike.congr_fun h (Sum.inl x)
      simpa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_of_notMem_range] using this
    · ext x
      have := DFunLike.congr_fun h (Sum.inr x)
      simpa [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range] using this
  · rintro ⟨rfl, rfl⟩; exact onesExp_eq_add.symm

/-- The coefficient of the product of all variables in a product of polynomials in two disjoint sets of variables. -/
theorem coeff_onesExp_rename_mul {α β : Type*} [Fintype α] [Fintype β] (f : MvPolynomial α R)
    (g : MvPolynomial β R) :
    (rename Sum.inl f * rename Sum.inr g).coeff (onesExp (α ⊕ β)) =
      f.coeff (onesExp α) * g.coeff (onesExp β) := by
  classical
  conv_lhs => rw [f.as_sum, g.as_sum]
  simp only [map_sum, rename_monomial, Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    mapDomain_add_eq_onesExp_iff]
  rw [Finset.sum_eq_single (onesExp β)]
  · rw [Finset.sum_eq_single (onesExp α)]
    · simp
    · intro a _ ha; simp [ha]
    · intro ha; simp [notMem_support_iff.1 ha]
  · intro b _ hb; exact Finset.sum_eq_zero fun a _ => by simp [hb]
  · intro hb; exact Finset.sum_eq_zero fun a _ => by simp [notMem_support_iff.1 hb]

/-- `σ ⊕ (Fin s × σ) ≃ Fin (s + 1) × σ`: the first block and the remaining blocks. -/
def blockEquiv (σ : Type*) (s : ℕ) : σ ⊕ (Fin s × σ) ≃ Fin (s + 1) × σ where
  toFun x := Sum.elim (fun v => (0, v)) (fun iv => (iv.1.succ, iv.2)) x
  invFun y := Fin.cases (motive := fun _ => σ → σ ⊕ (Fin s × σ)) (fun v => Sum.inl v)
    (fun i v => Sum.inr (i, v)) y.1 y.2
  left_inv x := by rcases x with v | ⟨i, v⟩ <;> simp
  right_inv y := by
    obtain ⟨i, v⟩ := y
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma coeff_onesExp_rename_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (F : MvPolynomial α R) :
    (rename e F).coeff (onesExp β) = F.coeff (onesExp α) := by
  have : Finsupp.mapDomain e (onesExp α) = onesExp β := by
    ext y
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  rw [← this, coeff_rename_mapDomain _ e.injective]

/-- Two blocks inside `Fin (s + 1) × σ`: the first block and the others. -/
theorem coeff_onesExp_block_mul {σ : Type*} [Fintype σ] {s : ℕ} (f : MvPolynomial σ R)
    (g : MvPolynomial (Fin s × σ) R) :
    (rename (fun v => ((0 : Fin (s + 1)), v)) f * rename (fun iv : Fin s × σ => (iv.1.succ, iv.2)) g).coeff
        (onesExp (Fin (s + 1) × σ)) = f.coeff (onesExp σ) * g.coeff (onesExp (Fin s × σ)) := by
  have h1 : rename (fun v => ((0 : Fin (s + 1)), v)) f = rename (blockEquiv σ s) (rename Sum.inl f) := by
    rw [rename_rename]; rfl
  have h2 : rename (fun iv : Fin s × σ => (iv.1.succ, iv.2)) g = rename (blockEquiv σ s) (rename Sum.inr g) := by
    rw [rename_rename]; rfl
  rw [h1, h2, ← map_mul, coeff_onesExp_rename_equiv, coeff_onesExp_rename_mul]

lemma onesExp_fin_zero (σ : Type*) [Fintype σ] : onesExp (Fin 0 × σ) = 0 := by
  ext x; exact x.1.elim0

/-- The multilinear coefficient of a product of matrices whose entries are polynomials in disjoint blocks of variables
is the product of the multilinear coefficients. -/
theorem coeffMat_prod_blocks {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] :
    ∀ (s : ℕ) (P : Fin s → Matrix ι ι (MvPolynomial σ ℤ)),
      coeffMat (onesExp (Fin s × σ)) (List.ofFn fun i => (P i).map (rename fun v => (i, v))).prod =
        (List.ofFn fun i => coeffMat (onesExp σ) (P i)).prod
  | 0, P => by
    ext B A
    simp only [List.ofFn_zero, List.prod_nil, coeffMat, onesExp_fin_zero]
    by_cases h : B = A <;> simp [Matrix.one_apply, h]
  | s + 1, P => by
    have ih := coeffMat_prod_blocks s (fun i => P i.succ)
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← ih]
    set R := (List.ofFn fun i : Fin s => (P i.succ).map (rename fun v => (i, v))).prod
    have hR : (List.ofFn fun i : Fin s => (P i.succ).map (rename fun v => (i.succ, v))).prod =
        R.map (rename fun iv : Fin s × σ => (iv.1.succ, iv.2)) := by
      rw [← AlgHom.mapMatrix_apply, map_list_prod, List.map_ofFn]
      refine congrArg _ (congrArg List.ofFn (funext fun i => ?_))
      simp only [Function.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_map]
      congr 1
      funext q
      simp only [Function.comp_apply, rename_rename]
      rfl
    rw [hR]
    ext B A
    simp only [coeffMat, Matrix.mul_apply, coeff_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun C _ => ?_
    exact coeff_onesExp_block_mul (P 0 B C) (R C A)

end MultiBlock

open Matrix in
lemma coeff_trace_C_mul {ι σ : Type*} [Fintype ι] (m : σ →₀ ℕ) (D : Matrix ι ι ℤ)
    (X : Matrix ι ι (MvPolynomial σ ℤ)) :
    (trace (D.map (algebraMap ℤ (MvPolynomial σ ℤ)) * X)).coeff m = trace (D * coeffMat m X) := by
  simp only [trace, Matrix.diag, mul_apply, map_apply, coeff_sum, coeffMat, MvPolynomial.algebraMap_eq, coeff_C_mul]

open Matrix in
lemma coeffMat_sigmaF {σ : Type*} (m : σ →₀ ℕ) (X : Matrix (FIdx p) (FIdx p) (MvPolynomial σ ℤ)) :
    coeffMat m (sigmaF X) = sigmaF (coeffMat m X) := by
  set H := (hodgeMat (κ := FBasis p) (p ^ 2)).map (Int.castRingHom ℤ)
  have hH : (hodgeMat (κ := FBasis p) (p ^ 2)).map (Int.castRingHom (MvPolynomial σ ℤ)) = H.map C := by
    ext i j; simp [H]
  have hu : IsUnit H.det := isUnit_det_hodgeMat card_FBasis
  rw [sigmaF, hodgeConj, hH, ← map_nonsing_inv C H hu, coeffMat_mul_C, coeffMat_C_mul]
  rfl

lemma genMats_eq (s : ℕ) (i : Fin s) :
    genMats p s i = (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).map (rename fun v => (i, v)).toRingHom := by
  ext x y; simp [genMats]

end CoeffExtraction

end AlonTarsiTwoP
