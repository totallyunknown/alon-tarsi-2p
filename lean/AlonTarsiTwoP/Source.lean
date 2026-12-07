/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.FockModel
import AlonTarsiTwoP.Content

/-!
# The source and the word sources (Sections 4.1 and 4.2, definitions)

Put `Δ = Θ - σ(Θ)` (`DeltaF`). For a `p × p` matrix `K` of indeterminates (polynomial ring `KRing p`) and an
independent generic matrix `Y`,

* `A(K) = [Y^J] det(I + KY)^{2p}` (`srcA`), `B(K) = [Y^J] det(K + Y)^{2p}` (`srcB`), and the source
  `Ξ(K) = A(K) - B(K)` (`Xi`);
* `Xi_eq_trace` (**equation (4.1)**): `Ξ(K) = Tr_ℱ(Δ ρ(K))`;
* `srcB_eq` (**equation (4.2)**): `B(K) = det(K)^{2p} A(K^{-1})` for invertible `K`;
* `srcA_smul`: `A(cM) = c^{p^2} A(M)` (homogeneity of degree `p^2`);
* `srcA_perm`, `srcB_perm`: `A` and `B` are invariant under independent permutations of the rows and of the columns
  of `K`;
* `circSubst`: the substitution `K = circ c`, the circulant matrix with first row `(c_0, …, c_{p-1})`, i.e.
  `K_{ij} = c_{j-i}`;
* `Lsrc s η` (`L_η`): for `s ≥ 1`, `η ∈ {0,1}^s` and independent generic matrices `Z_1, …, Z_s`,
  `L_η = Tr_ℱ(Δ ∏_i σ^{η_i}(ρ(Z_i)))`; `circSubstMany` substitutes `Z_i = circ c_i`;
* `coeff_Lsrc`: `[Z_1^J ⋯ Z_s^J] L_η = (p!)^{s+1} Tr_E((N - T) W_η(N, T))`, where `W_η` has `N` in the `i`-th place
  if `η_i = 0` and `T` if `η_i = 1` (the first step of the proof of Theorem 4.1); it rests on
  `coeffMat_prod_blocks` (the multilinear coefficient of a product of matrices in disjoint blocks of variables is the
  product of the coefficients) and Lemma 2.4.
-/

namespace AlonTarsiTwoP

open Finset Matrix MvPolynomial
open scoped Nat

variable (p : ℕ)

/-- Polynomials in the entries of a `p × p` matrix `K`. -/
abbrev KRing := MvPolynomial (Fin p × Fin p) ℤ

/-- Polynomials in the entries of a second matrix `Y`, with coefficients in `KRing p`. -/
abbrev KYRing := MvPolynomial (Fin p × Fin p) (KRing p)

/-- The generic matrix `K` inside `KYRing p`. -/
noncomputable def Kgen : Matrix (Fin p) (Fin p) (KYRing p) := fun i j => C (X (i, j))

/-- The generic matrix `Y` inside `KYRing p`. -/
noncomputable def Ygen : Matrix (Fin p) (Fin p) (KYRing p) := fun i j => X (i, j)

/-- `A(K) = [Y^J] det(I + KY)^{2p}`. -/
noncomputable def srcA : KRing p := ((1 + Kgen p * Ygen p).det ^ (2 * p)).coeff (allOnesExp p)

/-- `B(K) = [Y^J] det(K + Y)^{2p}`. -/
noncomputable def srcB : KRing p := ((Kgen p + Ygen p).det ^ (2 * p)).coeff (allOnesExp p)

/-- The source `Ξ(K) = [Y^J] (det(I + KY)^{2p} - det(K + Y)^{2p})`. -/
noncomputable def Xi : KRing p := srcA p - srcB p

/-- `Δ = Θ - σ(Θ)`. -/
noncomputable def DeltaF : Matrix (FIdx p) (FIdx p) ℤ := Theta p - sigmaF (Theta p)

/-- The substitution `K = circ c`, `K_{ij} = c_{j-i}`, into polynomials in the entries of `K`. -/
noncomputable def circSubst : KRing p →ₐ[ℤ] MvPolynomial (ZMod p) ℤ :=
  aeval fun ij => X (((ij.2 : ℕ) : ZMod p) - ((ij.1 : ℕ) : ZMod p))

/-- The word source `L_η = Tr_ℱ(Δ ∏_i σ^{η_i}(ρ(Z_i)))` for independent generic matrices `Z_1, …, Z_s`. -/
noncomputable def Lsrc (s : ℕ) (η : Fin s → Bool) : MvPolynomial (Fin s × Fin p × Fin p) ℤ :=
  trace ((DeltaF p).map (algebraMap ℤ _) *
    (List.ofFn fun i => if η i then sigmaF (rho (genMats p s i)) else rho (genMats p s i)).prod)

/-- The substitution `Z_i = circ c_i`, `(Z_i)_{ab} = (c_i)_{b-a}`. -/
noncomputable def circSubstMany (s : ℕ) :
    MvPolynomial (Fin s × Fin p × Fin p) ℤ →ₐ[ℤ] MvPolynomial (Fin s × ZMod p) ℤ :=
  aeval fun x => X (x.1, ((x.2.2 : ℕ) : ZMod p) - ((x.2.1 : ℕ) : ZMod p))

variable {p}

/-! ## Substitutions -/

/-- Substituting a matrix `K` over `R` for the generic matrix `K` in a polynomial of `KYRing p`: the result is a
polynomial in `Y` over `R`. -/
noncomputable def substK {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) :
    KYRing p →+* MvPolynomial (Fin p × Fin p) R :=
  MvPolynomial.map (aeval fun ij => K ij.1 ij.2).toRingHom

lemma substK_Kgen {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) :
    (Kgen p).map (substK K) = K.map C := by
  ext i j; simp [substK, Kgen]

lemma substK_Ygen {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) :
    (Ygen p).map (substK K) = Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin p × Fin p) R) := by
  ext i j; simp [substK, Ygen]

lemma aeval_coeff {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) (P : KYRing p) (m) :
    aeval (fun ij => K ij.1 ij.2) (P.coeff m) = (substK K P).coeff m := by
  rw [substK, coeff_map]; rfl

/-- Scaling all variables by `c` multiplies the coefficient of `x^m` by `c^|m|`. -/
lemma coeff_aeval_C_mul_X {σ S : Type*} [CommRing S] (c : S) (Q : MvPolynomial σ S) (m : σ →₀ ℕ) :
    (aeval (fun i => C c * X i) Q).coeff m = c ^ m.degree * Q.coeff m := by
  classical
  conv_lhs => rw [Q.as_sum]
  have hmon : ∀ n : σ →₀ ℕ, ∀ a : S, aeval (fun i => C c * X i) (monomial n a) = monomial n (a * c ^ n.degree) := by
    intro n a
    rw [aeval_monomial, Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Algebra.algebraMap_eq_smul_one,
      smul_eq_C_mul, mul_one]
    rw [monomial_eq, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    simp only [C_mul]; ring
  rw [map_sum, coeff_sum]
  simp only [hmon, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · rw [ite_eq_left rfl, mul_comm]
  · intro n _ hn; rw [ite_eq_right hn]
  · intro hm
    simp [notMem_support_iff.1 hm]

/-- `A(cM) = c^{p^2} A(M)`: `A` is homogeneous of degree `p^2`. -/
theorem srcA_smul {R : Type*} [CommRing R] (M : Matrix (Fin p) (Fin p) R) (c : R) :
    aeval (fun ij => (c • M) ij.1 ij.2) (srcA p) = c ^ (p ^ 2) * aeval (fun ij => M ij.1 ij.2) (srcA p) := by
  set Y : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p × Fin p) R) := Matrix.of fun i j => X (i, j)
  rw [srcA, aeval_coeff, aeval_coeff, map_pow, map_pow, RingHom.map_det, RingHom.map_det,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
    Matrix.map_mul, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
    substK_Kgen, substK_Ygen, substK_Kgen, substK_Ygen]
  set S : MvPolynomial (Fin p × Fin p) R →ₐ[R] MvPolynomial (Fin p × Fin p) R := aeval fun i => C c * X i
  have hS : S ((1 + M.map C * Y).det ^ (2 * p)) = (1 + (c • M).map C * Y).det ^ (2 * p) := by
    rw [map_pow, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_add _ (map_add _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul]
    congr 3
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, mul_apply, Matrix.smul_apply, smul_eq_mul, Y, of_apply, S, aeval_C, aeval_X,
      MvPolynomial.algebraMap_eq, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [← hS, coeff_aeval_C_mul_X]
  congr 1
  rw [Finsupp.degree_eq_sum]
  simp [allOnesExp, sq]

/-- Substituting the image of a matrix under a ring homomorphism. -/
lemma aeval_map_ringHom {R : Type*} [CommRing R] (ι : KRing p →+* R) (M : Matrix (Fin p) (Fin p) (KRing p))
    (q : KRing p) : aeval (fun ij => (M.map ι) ij.1 ij.2) q = ι (aeval (fun ij => M ij.1 ij.2) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, hf, aeval_X, map_mul, map_mul, aeval_X, Matrix.map_apply]

/-- Substituting the image of the generic matrix under a ring homomorphism. -/
lemma aeval_map_mvPolynomialX {R : Type*} [CommRing R] (ι : KRing p →+* R) (q : KRing p) :
    aeval (fun ij => ((Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).map ι) ij.1 ij.2) q = ι q := by
  rw [aeval_map_ringHom]
  congr 1
  exact aeval_X_left_apply q

/-- **Equation (4.2).** `B(K) = det(K)^{2p} A(K^{-1})` for every invertible matrix `K` over a commutative ring. -/
theorem srcB_eq {R : Type*} [CommRing R] (K : Matrix (Fin p) (Fin p) R) (hK : IsUnit K.det) :
    aeval (fun ij => K ij.1 ij.2) (srcB p) = K.det ^ (2 * p) * aeval (fun ij => K⁻¹ ij.1 ij.2) (srcA p) := by
  set Y : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p × Fin p) R) := Matrix.of fun i j => X (i, j)
  rw [srcB, srcA, aeval_coeff, aeval_coeff, map_pow, map_pow, RingHom.map_det, RingHom.map_det,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
    Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _), substK_Kgen, substK_Ygen, substK_Kgen, substK_Ygen]
  have hKK : K.map (C : R →+* MvPolynomial (Fin p × Fin p) R) * K⁻¹.map C = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv _ hK, Matrix.map_one _ (map_zero _) (map_one _)]
  have hC : (K.map (C : R →+* MvPolynomial (Fin p × Fin p) R)).det = C K.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hdet : (K.map C + Y).det = C K.det * (1 + K⁻¹.map C * Y).det := by
    rw [← hC, ← det_mul, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      hKK, Matrix.one_mul]
  rw [hdet, mul_pow, ← map_pow, coeff_C_mul]


/-! ## The traces `Tr(Θ ρ(K))` and `Tr(σ(Θ) ρ(K))` -/



lemma degree_allOnesExp (p : ℕ) : (allOnesExp p).degree = p ^ 2 := by
  rw [Finsupp.degree_eq_sum]; simp [sq]

/-- `Tr_ℱ(Θ ρ(N)) = A(N)` for every matrix `N` over a commutative ring. -/
theorem trace_Theta_rho {R : Type*} [CommRing R] (N : Matrix (Fin p) (Fin p) R) :
    trace ((Theta p).map (Int.castRingHom R) * rho N) = aeval (fun ij => N ij.1 ij.2) (srcA p) := by
  set Y : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p × Fin p) R) := Matrix.of fun i j => X (i, j) with hYdef
  have hY : Y = (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).map (MvPolynomial.map (Int.castRingHom R)) := by
    refine Matrix.ext fun i j => ?_; simp [hYdef]
  have hΘ : ∀ B A, (Theta p).map (Int.castRingHom R) B A = (rho Y B A).coeff (allOnesExp p) := by
    intro B A
    rw [hY, rho_map, map_apply, map_apply, coeff_map]
    rfl
  have hhom : ∀ i j, ((Y * N.map (C : R → MvPolynomial (Fin p × Fin p) R) :
      Matrix (Fin p) (Fin p) (MvPolynomial (Fin p × Fin p) R)) i j).IsHomogeneous 1 := by
    intro i j
    simp only [mul_apply, hYdef, of_apply, map_apply]
    exact IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X R _).mul (isHomogeneous_C _ _)
  have hL : trace ((Theta p).map (Int.castRingHom R) * rho N) =
      (trace (rho Y * (rho N).map C)).coeff (allOnesExp p) := by
    simp only [trace, Matrix.diag, mul_apply, hΘ, map_apply, coeff_sum]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
    rw [mul_comm (rho Y B A), coeff_C_mul, mul_comm]
  rw [hL, ← rho_map, ← rho_mul, trace_rho, ← degree_allOnesExp p, coeff_coeff_det_one_add_X_smul _ hhom,
    det_one_add_mul_comm, srcA, aeval_coeff, map_pow, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), substK_Kgen, substK_Ygen]

/-- `B(N^T) = B(N)`. -/
theorem srcB_transpose {R : Type*} [CommRing R] (N : Matrix (Fin p) (Fin p) R) :
    aeval (fun ij => Nᵀ ij.1 ij.2) (srcB p) = aeval (fun ij => N ij.1 ij.2) (srcB p) := by
  set Y : Matrix (Fin p) (Fin p) (MvPolynomial (Fin p × Fin p) R) := Matrix.of fun i j => X (i, j) with hYdef
  rw [srcB, aeval_coeff, aeval_coeff, map_pow, map_pow, RingHom.map_det, RingHom.map_det,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
    substK_Kgen, substK_Ygen, substK_Kgen, substK_Ygen]
  have h : (Nᵀ.map (C : R → MvPolynomial (Fin p × Fin p) R) + Y) =
      (N.map C + Y.map (rename (R := R) (Equiv.prodComm (Fin p) (Fin p))))ᵀ := by
    refine Matrix.ext fun i j => ?_
    simp [hYdef]
  have hN : (N.map (C : R → MvPolynomial (Fin p × Fin p) R)).map (rename (R := R) (Equiv.prodComm (Fin p) (Fin p))) =
      N.map C := by
    refine Matrix.ext fun i j => ?_
    simp
  have hsum : N.map (C : R → MvPolynomial (Fin p × Fin p) R) + Y.map (rename (R := R) (Equiv.prodComm (Fin p) (Fin p))) =
      (N.map C + Y).map (rename (R := R) (Equiv.prodComm (Fin p) (Fin p))) := by
    rw [Matrix.map_add _ (map_add _), hN]
  rw [h, det_transpose, hsum, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, ← map_pow]
  conv_lhs => rw [← mapDomain_equiv_allOnesExp p (Equiv.prodComm (Fin p) (Fin p))]
  exact coeff_rename_mapDomain (R := R) _ (Equiv.prodComm (Fin p) (Fin p)).injective _ _

/-- The Hodge conjugation commutes with ring homomorphisms. -/
lemma sigmaF_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q : Matrix (FIdx p) (FIdx p) R) :
    (sigmaF Q).map f = sigmaF (Q.map f) := by
  have hH : ((hodgeMat (κ := FBasis p) (p ^ 2)).map (Int.castRingHom R)).map f =
      (hodgeMat (κ := FBasis p) (p ^ 2)).map (Int.castRingHom S) := by
    rw [Matrix.map_map]; congr 1; ext x; simp
  have hc : Fintype.card (FBasis p) = 2 * p ^ 2 := card_FBasis
  rw [sigmaF, hodgeConj, Matrix.map_mul, Matrix.map_mul, hH, map_nonsing_inv _ _ (isUnit_det_hodgeMat hc), hH]
  rfl

/-- `Tr_ℱ(σ(Θ) ρ(K)) = B(K)` for the generic matrix `K`. -/
theorem trace_sigmaTheta_rho_generic :
    trace ((sigmaF (Theta p)).map (Int.castRingHom (KRing p)) * rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)) =
      srcB p := by
  have hinj : Function.Injective (algebraMap (KRing p) (FractionRing (KRing p))) := IsFractionRing.injective _ _
  apply hinj
  set ι := algebraMap (KRing p) (FractionRing (KRing p))
  set K' := (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).map ι with hK'
  have hdet' : K'.det = ι (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det := (RingHom.map_det _ _).symm
  have hunit : IsUnit K'.det := by
    rw [hdet']; exact ((map_ne_zero_iff _ hinj).2 (Matrix.det_mvPolynomialX_ne_zero _ _)).isUnit
  have hunitT : IsUnit K'ᵀ.det := by rw [det_transpose]; exact hunit
  set K'' := (K'ᵀ)⁻¹ with hK''
  have hunit'' : IsUnit K''.det := isUnit_nonsing_inv_det _ hunitT
  have hK''inv : (K''⁻¹)ᵀ = K' := by
    rw [hK'', nonsing_inv_nonsing_inv _ hunitT, transpose_transpose]
  have hdd : K''.det ^ (2 * p) * K'.det ^ (2 * p) = 1 := by
    rw [← mul_pow, ← det_transpose K', hK'', ← det_mul, nonsing_inv_mul _ hunitT, det_one, one_pow]
  have hph := particle_hole K'' hunit''
  rw [hK''inv] at hph
  -- `⋆⁻¹ ρ(K') ⋆ = det(K')^{2p} ρ(K'')`
  set H := (hodgeMat (κ := FBasis p) (p ^ 2)).map (Int.castRingHom (FractionRing (KRing p))) with hHdef
  have hHu : IsUnit H.det := isUnit_det_hodgeMat card_FBasis
  have hconj : H⁻¹ * rho K' * H = K'.det ^ (2 * p) • rho K'' := by
    have h1 : rho K' = K'.det ^ (2 * p) • (H * rho K'' * H⁻¹) := by
      rw [show H * rho K'' * H⁻¹ = sigmaF (rho K'') from rfl, hph, smul_smul, mul_comm, hdd, one_smul]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hHu, Matrix.one_mul, Matrix.mul_assoc,
      nonsing_inv_mul _ hHu, Matrix.mul_one]
  have hmapΘ : ((sigmaF (Theta p)).map (Int.castRingHom (KRing p))).map ι =
      sigmaF ((Theta p).map (Int.castRingHom (FractionRing (KRing p)))) := by
    rw [Matrix.map_map, show (⇑ι ∘ ⇑(Int.castRingHom (KRing p))) = ⇑(Int.castRingHom (FractionRing (KRing p))) by
      ext x; simp, sigmaF_map]
  have htr : ∀ M : Matrix (FIdx p) (FIdx p) (KRing p), ι (trace M) = trace (M.map ι) := fun M => by
    simp [trace, map_sum]
  rw [htr, Matrix.map_mul, hmapΘ, ← rho_map, ← hK', sigmaF, hodgeConj, ← hHdef, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hconj, Matrix.smul_mul, trace_smul, trace_mul_comm, trace_Theta_rho,
    smul_eq_mul, ← det_transpose K', hK'', ← srcB_eq _ hunitT, srcB_transpose, hK', aeval_map_mvPolynomialX]

/-- **Equation (4.1).** `Ξ(K) = Tr_ℱ(Δ ρ(K))`, as an identity of polynomials in the entries of `K`. -/
theorem Xi_eq_trace (hp : p.Prime) (hp2 : p ≠ 2) :
    Xi p = trace ((DeltaF p).map (algebraMap ℤ _) * rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)) := by
  rw [Xi, DeltaF, show algebraMap ℤ (KRing p) = Int.castRingHom (KRing p) from RingHom.ext_int _ _,
    Matrix.map_sub _ (map_sub _), Matrix.sub_mul, trace_sub,
    trace_Theta_rho, trace_sigmaTheta_rho_generic]
  congr 1
  exact (aeval_X_left_apply (srcA p)).symm

/-- Renaming the variables of `K` inside `KYRing p`. -/
lemma map_rename_Kgen (σ τ : Equiv.Perm (Fin p)) :
    (Kgen p).map (MvPolynomial.map (rename fun ij : Fin p × Fin p => (σ ij.1, τ ij.2)).toRingHom) =
      (Kgen p).submatrix σ τ := by
  ext i j; simp [Kgen]

lemma map_map_Ygen (f : KRing p →+* KRing p) : (Ygen p).map (MvPolynomial.map f) = Ygen p := by
  ext i j; simp [Ygen]

/-- Renaming the `Y`-variables: `Y.submatrix a b` is a renaming of `Y`. -/
lemma Ygen_submatrix (a b : Equiv.Perm (Fin p)) :
    (Ygen p).submatrix a b = (Ygen p).map (rename (Equiv.prodCongr a b)) := by
  ext i j; simp [Ygen]

lemma map_rename_Kgen' (e : (Fin p × Fin p) ≃ (Fin p × Fin p)) : (Kgen p).map (rename e) = Kgen p := by
  ext i j; simp [Kgen]

lemma coeff_rename_allOnes (e : (Fin p × Fin p) ≃ (Fin p × Fin p)) (Q : KYRing p) :
    (rename e Q).coeff (allOnesExp p) = Q.coeff (allOnesExp p) := by
  conv_lhs => rw [← mapDomain_equiv_allOnesExp p e]
  exact coeff_rename_mapDomain _ e.injective _ _

/-- `A` is invariant under independent permutations of the rows and of the columns of `K`. -/
theorem srcA_perm (σ τ : Equiv.Perm (Fin p)) : rename (fun ij => (σ ij.1, τ ij.2)) (srcA p) = srcA p := by
  have h0 : rename (fun ij : Fin p × Fin p => (σ ij.1, τ ij.2)) (srcA p) =
      (MvPolynomial.map (rename fun ij : Fin p × Fin p => (σ ij.1, τ ij.2)).toRingHom
        ((1 + Kgen p * Ygen p).det ^ (2 * p))).coeff (allOnesExp p) := by
    rw [coeff_map]; rfl
  rw [h0, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, map_rename_Kgen, map_map_Ygen]
  have h : (1 + (Kgen p).submatrix σ τ * Ygen p).submatrix σ.symm σ.symm =
      1 + Kgen p * (Ygen p).submatrix τ.symm σ.symm := by
    refine Matrix.ext fun i j => ?_
    simp only [submatrix_apply, Matrix.add_apply, one_apply, mul_apply, σ.symm.injective.eq_iff]
    congr 1
    exact Fintype.sum_equiv τ _ _ (fun l => by simp)
  rw [← det_submatrix_equiv_self σ.symm, h, Ygen_submatrix, ← map_rename_Kgen' (Equiv.prodCongr τ.symm σ.symm),
    ← Matrix.map_one (rename (Equiv.prodCongr τ.symm σ.symm)) (map_zero _) (map_one _), ← Matrix.map_mul,
    ← Matrix.map_add _ (map_add _), ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, ← map_pow, coeff_rename_allOnes]
  rfl

/-- `B` is invariant under independent permutations of the rows and of the columns of `K`. -/
theorem srcB_perm (σ τ : Equiv.Perm (Fin p)) : rename (fun ij => (σ ij.1, τ ij.2)) (srcB p) = srcB p := by
  have h0 : rename (fun ij : Fin p × Fin p => (σ ij.1, τ ij.2)) (srcB p) =
      (MvPolynomial.map (rename fun ij : Fin p × Fin p => (σ ij.1, τ ij.2)).toRingHom
        ((Kgen p + Ygen p).det ^ (2 * p))).coeff (allOnesExp p) := by
    rw [coeff_map]; rfl
  rw [h0, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _), map_rename_Kgen,
    map_map_Ygen]
  have h : (Kgen p).submatrix σ τ + Ygen p = (Kgen p + (Ygen p).submatrix σ.symm τ.symm).submatrix σ τ := by
    refine Matrix.ext fun i j => ?_
    simp
  have hsign : ∀ N : Matrix (Fin p) (Fin p) (KYRing p), (N.submatrix σ τ).det ^ (2 * p) = N.det ^ (2 * p) := by
    intro N
    rw [show N.submatrix σ τ = (N.submatrix σ id).submatrix id τ from rfl, det_permute', det_permute, ← mul_assoc,
      mul_pow, pow_mul]
    have : (((Equiv.Perm.sign τ : ℤˣ) : KYRing p) * ((Equiv.Perm.sign σ : ℤˣ) : KYRing p)) ^ 2 = 1 := by
      rw [mul_pow, ← Int.cast_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        Int.units_sq, Int.units_sq]
      simp
    rw [this, one_pow, one_mul]
  rw [h, hsign, Ygen_submatrix, ← map_rename_Kgen' (Equiv.prodCongr σ.symm τ.symm), ← Matrix.map_add _ (map_add _),
    ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, ← map_pow, coeff_rename_allOnes]
  rfl



/-- The first step of the proof of Theorem 4.1: `[Z_1^J ⋯ Z_s^J] L_η = (p!)^{s+1} Tr_E((N - T) W_η(N, T))`. -/
theorem coeff_Lsrc (hp : p.Prime) (hp2 : p ≠ 2) (s : ℕ) (η : Fin s → Bool) :
    (Lsrc p s η).coeff (onesExp _) =
      (p ! : ℤ) ^ (s + 1) * trace ((N p - T p) * wordEval (N p) (T p) (List.ofFn η)) := by
  set Z := Matrix.mvPolynomialX (Fin p) (Fin p) ℤ
  set P : Fin s → Matrix (FIdx p) (FIdx p) (MvPolynomial (Fin p × Fin p) ℤ) :=
    fun i => if η i then sigmaF (rho Z) else rho Z with hP
  have hfac : (List.ofFn fun i => if η i then sigmaF (rho (genMats p s i)) else rho (genMats p s i)) =
      List.ofFn fun i => (P i).map (rename fun v => (i, v)) := by
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [genMats_eq, rho_map]
    by_cases h : η i
    · simp only [h, ↓reduceIte, hP]; rw [← sigmaF_map]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, hP]; rfl
  have hcoeffP : ∀ i, coeffMat (onesExp (Fin p × Fin p)) (P i) =
      if η i then sigmaF (Theta p) else Theta p := by
    intro i
    by_cases h : η i
    · simp only [h, ↓reduceIte, hP, coeffMat_sigmaF]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, hP]; rfl
  have hW : (List.ofFn fun i => coeffMat (onesExp (Fin p × Fin p)) (P i)).prod =
      wordEval (Theta p) (sigmaF (Theta p)) (List.ofFn η) := by
    simp only [hcoeffP, wordEval, List.map_ofFn]
    rfl
  rw [Lsrc, hfac, coeff_trace_C_mul, coeffMat_prod_blocks, hW, DeltaF, Matrix.sub_mul, trace_sub]
  obtain ⟨-, -, -, h4⟩ := fock_model hp hp2
  have e1 := h4 (false :: List.ofFn η) (List.cons_ne_nil _ _)
  have e2 := h4 (true :: List.ofFn η) (List.cons_ne_nil _ _)
  simp only [wordEval_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_ofFn] at e1 e2
  rw [e1, e2, Matrix.sub_mul, trace_sub]
  ring

end AlonTarsiTwoP
