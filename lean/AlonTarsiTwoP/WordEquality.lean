/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.SourceContent
import AlonTarsiTwoP.SingleTrace

/-!
# Traces of mixed words (Section 4.2, Theorem 4.1)

* `word_source_content` (**Lemma 4.3**): coefficientwise `p^3 ∣ L_η` and `p^4 ∣ L_η(circ c_1, …, circ c_s)`.
* `orbit_count` (**Proposition 4.4**): `p^{s+4}` divides `[Z_1^J ⋯ Z_s^J] L_η`.
* `word_equality` (**Theorem 4.1**): for primes `p ≥ 5` and every word `w` in `N` and `T`,
  `Tr_E((N - T) w(N, T)) ≡ 0 (mod p^3)`; consequently every word of length `m` in `N` and `T` has the same trace as
  `N^m` modulo `p^3`, and `Tr_E(M^2) = Tr_E(TNTN) ≡ Tr_E(N^4) (mod p^3)`.
-/

namespace AlonTarsiTwoP

open Finset Matrix MvPolynomial
open scoped Nat

variable {p : ℕ}

/-! ## Lemma 4.3 -/

/-- `Tr_ℱ(Δ ρ(W)) = Ξ(W)` for every matrix `W` over a commutative ring. -/
lemma trace_Delta_rho (hp : p.Prime) (hp2 : p ≠ 2) {R : Type*} [CommRing R] (W : Matrix (Fin p) (Fin p) R) :
    trace ((DeltaF p).map (Int.castRingHom R) * rho W) = aeval (fun ij => W ij.1 ij.2) (Xi p) := by
  set ev : KRing p →ₐ[ℤ] R := aeval fun ij => W ij.1 ij.2
  rw [Xi_eq_trace hp hp2]
  have htr : ∀ M : Matrix (FIdx p) (FIdx p) (KRing p), ev (trace M) = trace (M.map ev) := fun M => by
    simp [trace, map_sum]
  have h1 : ((DeltaF p).map (algebraMap ℤ (KRing p))).map ev = (DeltaF p).map (Int.castRingHom R) := by
    ext B A; simp
  have h2 : (rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)).map ev = rho W := by
    rw [show ((rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)).map ⇑ev) =
      (rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)).map ev.toRingHom from rfl, ← rho_map]
    congr 1; ext i j; simp [ev]
  rw [htr, Matrix.map_mul, h1, h2]

/-- `ρ(cM) = c^{p^2} ρ(M)`. -/
lemma rho_smul {R : Type*} [CommRing R] (c : R) (M : Matrix (Fin p) (Fin p) R) :
    rho (c • M) = c ^ (p ^ 2) • rho M := by
  have ht : tensorId (c • M) = c • tensorId M := by
    ext x y; simp only [tensorId, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  ext B A
  rw [rho, ht, rho, Matrix.smul_apply, compound, compound]
  rw [show (c • tensorId M).submatrix B.enum A.enum = c • (tensorId M).submatrix B.enum A.enum from rfl, det_smul,
    Fintype.card_fin, smul_eq_mul]

/-- Scalars in a product of matrices. -/
lemma smul_list_prod_ofFn {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    ∀ (s : ℕ) (c d : Fin s → R) (M N : Fin s → Matrix n n R), (∀ i, c i • M i = d i • N i) →
      (∏ i, c i) • (List.ofFn M).prod = (∏ i, d i) • (List.ofFn N).prod
  | 0, _, _, _, _, _ => by simp
  | s + 1, c, d, M, N, h => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ← smul_mul_smul_comm, ← smul_mul_smul_comm, h 0,
      smul_list_prod_ofFn s (fun i => c i.succ) (fun i => d i.succ) (fun i => M i.succ) (fun i => N i.succ)
        (fun i => h i.succ)]

variable (p) in
/-- The factors of a word source with cleared denominators: `Z_i` if `η_i = 0` and `adj(Z_i)^T` if `η_i = 1`. -/
noncomputable def wsFactor (s : ℕ) (η : Fin s → Bool) (i : Fin s) :
    Matrix (Fin p) (Fin p) (MvPolynomial (Fin s × Fin p × Fin p) ℤ) :=
  if η i then (genMats p s i).adjugateᵀ else genMats p s i

variable (p) in
/-- `∏_{η_i = 1} det(Z_i)`. -/
noncomputable def wsDet (s : ℕ) (η : Fin s → Bool) : MvPolynomial (Fin s × Fin p × Fin p) ℤ :=
  ∏ i, if η i then (genMats p s i).det else 1

lemma det_genMats_ne_zero (s : ℕ) (i : Fin s) : (genMats p s i).det ≠ 0 := by
  rw [genMats_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hinj : Function.Injective (rename fun v : Fin p × Fin p => (i, v) : _ →ₐ[ℤ] MvPolynomial (Fin s × Fin p × Fin p) ℤ) :=
    rename_injective _ (fun a b h => (Prod.ext_iff.1 h).2)
  exact (map_ne_zero_iff _ hinj).2 (Matrix.det_mvPolynomialX_ne_zero _ _)

/-- Lemma 4.3, the identity behind it: `D^{p^2} L_η = D^{2p} Ξ(∏_i V_i)` with `D = ∏_{η_i = 1} det(Z_i)` and
`V_i = Z_i` or `adj(Z_i)^T`. -/
theorem Lsrc_identity (hp : p.Prime) (hp2 : p ≠ 2) (s : ℕ) (η : Fin s → Bool) :
    wsDet p s η ^ (p ^ 2) * Lsrc p s η =
      wsDet p s η ^ (2 * p) * aeval (fun kl => (List.ofFn (wsFactor p s η)).prod kl.1 kl.2) (Xi p) := by
  set Rz := MvPolynomial (Fin s × Fin p × Fin p) ℤ
  set ι := algebraMap Rz (FractionRing Rz)
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  apply hinj
  set Z' : Fin s → Matrix (Fin p) (Fin p) (FractionRing Rz) := fun i => (genMats p s i).map ι
  have hdet : ∀ i, (Z' i).det = ι (genMats p s i).det := fun i => (RingHom.map_det _ _).symm
  have hunit : ∀ i, IsUnit (Z' i).det := fun i => by
    rw [hdet]; exact ((map_ne_zero_iff _ hinj).2 (det_genMats_ne_zero s i)).isUnit
  have hpt : ∀ i, (if η i then (Z' i).det ^ (p ^ 2) else 1) • (if η i then sigmaF (rho (Z' i)) else rho (Z' i)) =
      (if η i then (Z' i).det ^ (2 * p) else 1) • rho ((wsFactor p s η i).map ι) := by
    intro i
    by_cases h : η i
    · simp only [h, ↓reduceIte, wsFactor]
      have hadj : (genMats p s i).adjugateᵀ.map ι = (Z' i).adjugateᵀ := by
        rw [transpose_map, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]; rfl
      rw [particle_hole _ (hunit i), smul_smul, Matrix.inv_def, Ring.inverse_eq_inv', transpose_smul, rho_smul,
        smul_smul, hadj]
      congr 1
      have hd : (Z' i).det ≠ 0 := (hunit i).ne_zero
      rw [mul_comm ((Z' i).det ^ p ^ 2), mul_assoc, ← mul_pow, mul_inv_cancel₀ hd, one_pow, mul_one]
    · simp [h, wsFactor, Z']
  have hD : ι (wsDet p s η) = ∏ i, if η i then (Z' i).det else 1 := by
    rw [wsDet, map_prod]; refine prod_congr rfl fun i _ => ?_; split_ifs <;> simp [hdet]
  have hDpow : ∀ k : ℕ, (∏ i, if η i then (Z' i).det else 1) ^ k = ∏ i, if η i then (Z' i).det ^ k else 1 := by
    intro k; rw [← prod_pow]; refine prod_congr rfl fun i _ => ?_; split_ifs <;> simp
  have htr : ∀ X : Matrix (FIdx p) (FIdx p) Rz, ι (trace X) = trace (X.map ι) := fun X => by
    simp [trace, map_sum]
  have hL : ι (Lsrc p s η) = trace ((DeltaF p).map (Int.castRingHom (FractionRing Rz)) *
      (List.ofFn fun i => if η i then sigmaF (rho (Z' i)) else rho (Z' i)).prod) := by
    have hP : ((List.ofFn fun i => if η i then sigmaF (rho (genMats p s i)) else rho (genMats p s i)).prod).map ι =
        (List.ofFn fun i => (if η i then sigmaF (rho (genMats p s i)) else rho (genMats p s i)).map ι).prod := by
      rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_ofFn]; rfl
    have hfun : (fun i => (if η i then sigmaF (rho (genMats p s i)) else rho (genMats p s i)).map ι) =
        fun i => if η i then sigmaF (rho (Z' i)) else rho (Z' i) := by
      funext i
      split_ifs
      · rw [sigmaF_map, rho_map]
      · rw [rho_map]
    rw [Lsrc, htr, Matrix.map_mul, hP, hfun]
    congr 2
    ext B A; simp
  have hR : ι (aeval (fun kl => (List.ofFn (wsFactor p s η)).prod kl.1 kl.2) (Xi p)) =
      aeval (fun kl => (List.ofFn fun i => (wsFactor p s η i).map ι).prod kl.1 kl.2) (Xi p) := by
    have hP2 : ((List.ofFn (wsFactor p s η)).prod).map ι = (List.ofFn fun i => (wsFactor p s η i).map ι).prod := by
      rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_ofFn]; rfl
    rw [MvPolynomial.map_aeval, show ι.comp (algebraMap ℤ Rz) = algebraMap ℤ (FractionRing Rz) from
      RingHom.ext_int _ _, ← hP2]
    rfl
  rw [map_mul, map_pow, map_mul, map_pow, hD, hL, hR, hDpow, hDpow, ← smul_eq_mul, ← trace_smul, ← Matrix.mul_smul,
    smul_list_prod_ofFn s _ _ _ _ hpt, Matrix.mul_smul, trace_smul, smul_eq_mul]
  congr 1
  rw [show (List.ofFn fun i => rho ((wsFactor p s η i).map ι)) =
    (List.ofFn fun i => (wsFactor p s η i).map ι).map rho by rw [List.map_ofFn]; rfl, ← rho_list_prod,
    trace_Delta_rho hp hp2]
  congr
  all_goals exact Subsingleton.elim _ _

/-- A polynomial taking the value `1` at an integer point has `p`-content exponent `0`. -/
lemma pContent_eq_zero_of_eval {σ : Type*} (hp : p.Prime) (f : MvPolynomial σ ℤ) (x : σ → ℤ) (h : eval x f = 1) :
    pContent p f = 0 := by
  have h' : ¬ CoeffDvd ((p : ℤ) ^ 1) f := by
    intro hd
    have := dvd_eval_of_coeffDvd hd x
    rw [h, pow_one] at this
    exact hp.one_lt.ne' (Int.natCast_dvd_natCast.1 (by simpa using this) |> Nat.dvd_one.1)
  rw [coeffDvd_iff_le_pContent hp] at h'
  push Not at h'
  exact Order.lt_one_iff.1 h'

section RotInv

variable [Fact p.Prime]

/-- Matrices invariant under the simultaneous rotation of rows and columns. -/
def RotInv {R : Type*} (M : Matrix (Fin p) (Fin p) R) : Prop := ∀ g : ZMod p, M.submatrix (rotFin g) (rotFin g) = M

lemma RotInv.mul {R : Type*} [CommRing R] {M N : Matrix (Fin p) (Fin p) R} (hM : RotInv M) (hN : RotInv N) :
    RotInv (M * N) := fun g => by
  rw [← submatrix_mul_equiv M N (rotFin g) (rotFin g) (rotFin g), hM g, hN g]

lemma rotInv_one {R : Type*} [CommRing R] : RotInv (1 : Matrix (Fin p) (Fin p) R) := fun _ =>
  submatrix_one_equiv _

lemma RotInv.transpose {R : Type*} {M : Matrix (Fin p) (Fin p) R} (hM : RotInv M) : RotInv Mᵀ := fun g => by
  rw [← transpose_submatrix, hM g]

lemma RotInv.adjugate {R : Type*} [CommRing R] {M : Matrix (Fin p) (Fin p) R} (hM : RotInv M) :
    RotInv M.adjugate := fun g => by
  rw [← adjugate_submatrix_equiv_self, hM g]

lemma rotInv_list_prod {R : Type*} [CommRing R] :
    ∀ (s : ℕ) (M : Fin s → Matrix (Fin p) (Fin p) R), (∀ i, RotInv (M i)) → RotInv (List.ofFn M).prod
  | 0, _, _ => by simpa using rotInv_one
  | s + 1, M, h => by
    rw [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (rotInv_list_prod s _ fun i => h i.succ)

lemma RotInv.eq_circ {R : Type*} {M : Matrix (Fin p) (Fin p) R} (hM : RotInv M) (a b : Fin p) :
    M a b = M (finZ.symm 0) (finZ.symm (finZ b - finZ a)) := by
  have h := congrFun (congrFun (hM (-finZ a)) a) b
  rw [submatrix_apply] at h
  rw [← h]
  congr 1
  · apply finZ.injective; simp [finZ_rotFin]
  · apply finZ.injective; simp [finZ_rotFin, sub_eq_add_neg]

end RotInv

/-- **Lemma 4.3** (word sources). Coefficientwise `p^3 ∣ L_η` and `p^4 ∣ L_η(circ c_1, …, circ c_s)`. -/
theorem word_source_content [Fact p.Prime] (hp5 : 5 ≤ p) (s : ℕ) (_hs : 1 ≤ s) (η : Fin s → Bool) :
    CoeffDvd ((p : ℤ) ^ 3) (Lsrc p s η) ∧ CoeffDvd ((p : ℤ) ^ 4) (circSubstMany p s (Lsrc p s η)) := by
  have hp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by omega
  have hid := Lsrc_identity hp hp2 s η
  -- `D` has content `1`
  set x : Fin s × Fin p × Fin p → ℤ := fun v => if v.2.1 = v.2.2 then 1 else 0 with hx
  have hDx : eval x (wsDet p s η) = 1 := by
    rw [wsDet, map_prod]
    refine prod_eq_one fun i _ => ?_
    split_ifs
    · rw [RingHom.map_det, RingHom.mapMatrix_apply]
      have : (genMats p s i).map (eval x) = 1 := by
        ext a b; simp [genMats, hx, one_apply]
      rw [this, det_one]
    · simp
  have hD0 : pContent p (wsDet p s η) = 0 := pContent_eq_zero_of_eval hp _ x hDx
  constructor
  · rw [coeffDvd_iff_le_pContent hp]
    have h1 := congrArg (pContent p) hid
    rw [pContent_mul hp, pContent_mul hp, pContent_pow hp, pContent_pow hp, hD0, mul_zero, mul_zero, zero_add,
      zero_add] at h1
    rw [h1]
    exact (coeffDvd_iff_le_pContent hp _ 3).1 (coeffDvd_aeval (Xi_coeffDvd hp hp5) _)
  · set ψc := circSubstMany p s
    have hid' := congrArg ψc hid
    rw [map_mul, map_mul, map_pow, map_pow, ← AlgHom.comp_apply, comp_aeval] at hid'
    -- `φ(D)` has content `1`
    set y : Fin s × ZMod p → ℤ := fun v => if v.2 = 0 then 1 else 0 with hy
    have hψX : ∀ v : Fin s × Fin p × Fin p, ψc (X v) = X (v.1, finZ v.2.2 - finZ v.2.1) := fun v => by
      simp [ψc, circSubstMany]; rfl
    have hcomp : (eval y).comp ψc.toRingHom = eval x := by
      refine MvPolynomial.ringHom_ext (fun a => by simp) (fun v => ?_)
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψX, eval_X,
        hy, hx, sub_eq_zero]
      by_cases h : v.2.1 = v.2.2
      · rw [h]; simp
      · rw [ite_eq_right (fun h' => h (finZ.injective h').symm), ite_eq_right h]
    have hφD : eval y (ψc (wsDet p s η)) = 1 := by
      rw [← hDx, ← hcomp]; rfl
    have hφD0 : pContent p (ψc (wsDet p s η)) = 0 := pContent_eq_zero_of_eval hp _ y hφD
    -- the circulant product
    set W' := ((List.ofFn (wsFactor p s η)).prod).map ψc with hW'
    have hrot : RotInv W' := by
      rw [hW', ← AlgHom.mapMatrix_apply, map_list_prod, List.map_ofFn]
      refine rotInv_list_prod s _ fun i => ?_
      have hG : RotInv ((genMats p s i).map ψc) := fun g => by
        refine Matrix.ext fun a b => ?_
        simp only [submatrix_apply, map_apply, genMats, hψX, finZ_rotFin]
        rw [add_sub_add_right_eq_sub]
      simp only [Function.comp_apply, AlgHom.mapMatrix_apply, wsFactor]
      split_ifs
      · rw [transpose_map, show (genMats p s i).adjugate.map ψc = ((genMats p s i).map ψc).adjugate from
          RingHom.map_adjugate ψc.toRingHom (genMats p s i)]
        exact hG.adjugate.transpose
      · exact hG
    set w : ZMod p → MvPolynomial (Fin s × ZMod p) ℤ := fun d => W' (finZ.symm 0) (finZ.symm d)
    have hW'w : (fun ij : Fin p × Fin p => ψc ((List.ofFn (wsFactor p s η)).prod ij.1 ij.2)) =
        fun ij => aeval w (X (((ij.2 : ℕ) : ZMod p) - ((ij.1 : ℕ) : ZMod p)) : MvPolynomial (ZMod p) ℤ) := by
      funext ij
      rw [aeval_X]
      exact hrot.eq_circ ij.1 ij.2
    have hcirc : aeval (fun ij : Fin p × Fin p => ψc ((List.ofFn (wsFactor p s η)).prod ij.1 ij.2)) (Xi p) =
        aeval w (circSubst p (Xi p)) := by
      rw [hW'w, circSubst, ← AlgHom.comp_apply, comp_aeval]
    rw [coeffDvd_iff_le_pContent hp]
    have h1 := congrArg (pContent p) hid'
    rw [pContent_mul hp, pContent_mul hp, pContent_pow hp, pContent_pow hp, hφD0, mul_zero, mul_zero, zero_add,
      zero_add] at h1
    rw [h1, hcirc]
    exact (coeffDvd_iff_le_pContent hp _ 4).1 (coeffDvd_aeval (source_content hp5).2 _)


/-! ## Proposition 4.4 -/

section DegreeBound

variable {σ : Type*}

/-- Entrywise total-degree bound for a matrix of polynomials. -/
def DegLe {ι : Type*} (d : ℕ) (M : Matrix ι ι (MvPolynomial σ ℤ)) : Prop := ∀ a b, (M a b).totalDegree ≤ d

lemma DegLe.mul {ι : Type*} [Fintype ι] {d e : ℕ} {M N : Matrix ι ι (MvPolynomial σ ℤ)} (hM : DegLe d M)
    (hN : DegLe e N) : DegLe (d + e) (M * N) := fun a b => by
  rw [mul_apply]
  exact totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans (add_le_add (hM a c) (hN c b))

lemma degLe_intCast {ι : Type*} (M : Matrix ι ι ℤ) : DegLe (σ := σ) 0 (M.map (Int.castRingHom _)) := fun a b => by
  simp only [map_apply, eq_intCast]
  rw [show ((M a b : ℤ) : MvPolynomial σ ℤ) = C (M a b) by simp]
  exact (totalDegree_C _).le

lemma degLe_algebraMap {ι : Type*} (M : Matrix ι ι ℤ) : DegLe (σ := σ) 0 (M.map (algebraMap ℤ _)) := fun a b => by
  simp only [map_apply, MvPolynomial.algebraMap_eq]
  exact (totalDegree_C _).le

lemma degLe_one {ι : Type*} [DecidableEq ι] : DegLe (σ := σ) 0 (1 : Matrix ι ι (MvPolynomial σ ℤ)) := fun a b => by
  rw [one_apply]; split_ifs <;> simp

lemma totalDegree_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : DegLe 1 M) : M.det.totalDegree ≤ Fintype.card n := by
  rw [det_apply]
  refine totalDegree_finsetSum_le fun π _ => (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (π i) i).totalDegree ≤ ∑ _i : n, 1 := sum_le_sum fun i _ => h _ _
    _ = Fintype.card n := by simp

lemma degLe_rho {M : Matrix (Fin p) (Fin p) (MvPolynomial σ ℤ)} (hM : DegLe 1 M) : DegLe (p ^ 2) (rho M) :=
  fun B A => by
  have := totalDegree_det_le ((tensorId M).submatrix B.enum A.enum) (fun a b => by
    simp only [submatrix_apply, tensorId]
    split_ifs
    · exact hM _ _
    · simp)
  simpa [rho, compound] using this

lemma degLe_sigmaF {d : ℕ} {X : Matrix (FIdx p) (FIdx p) (MvPolynomial σ ℤ)} (hX : DegLe d X) :
    DegLe d (sigmaF X) := by
  have hu : IsUnit (hodgeMat (κ := FBasis p) (p ^ 2)).det := isUnit_det_hodgeMat card_FBasis
  have h := ((degLe_intCast (σ := σ) (hodgeMat (κ := FBasis p) (p ^ 2))).mul hX).mul
    (degLe_intCast (σ := σ) (hodgeMat (κ := FBasis p) (p ^ 2))⁻¹)
  rw [map_nonsing_inv _ _ hu] at h
  simpa [sigmaF, hodgeConj] using h

lemma degLe_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} :
    ∀ (s : ℕ) (F : Fin s → Matrix ι ι (MvPolynomial σ ℤ)), (∀ i, DegLe d (F i)) →
      DegLe (s * d) (List.ofFn F).prod
  | 0, _, _ => by simpa using degLe_one
  | s + 1, F, h => by
    rw [List.ofFn_succ, List.prod_cons, show (s + 1) * d = d + s * d by ring]
    exact (h 0).mul (degLe_list_prod s _ fun i => h i.succ)

lemma degLe_genMats (s : ℕ) (i : Fin s) : DegLe 1 (genMats p s i) := fun a b => by
  simp [genMats, totalDegree_X]

/-- `L_η` has total degree at most `s p^2`. -/
lemma totalDegree_Lsrc (s : ℕ) (η : Fin s → Bool) : (Lsrc p s η).totalDegree ≤ s * p ^ 2 := by
  have h := (degLe_algebraMap (σ := Fin s × Fin p × Fin p) (DeltaF p)).mul (degLe_list_prod (d := p ^ 2) s
    (fun i => if η i then sigmaF (rho (genMats p s i)) else rho (genMats p s i)) fun i => by
      split_ifs
      · exact degLe_sigmaF (degLe_rho (degLe_genMats s i))
      · exact degLe_rho (degLe_genMats s i))
  rw [Lsrc, trace]
  exact totalDegree_finsetSum_le fun a _ => by simpa using h a a

end DegreeBound

section InclusionExclusion

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Inclusion-exclusion over the `0/1` points: `∑_S (-1)^{|σ| - |S|} f(1_S)` is the sum of the coefficients of the
monomials containing every variable. -/
lemma sum_eval_indicator (f : MvPolynomial σ ℤ) :
    ∑ S : Finset σ, (-1 : ℤ) ^ (Fintype.card σ - S.card) * eval (fun v => if v ∈ S then 1 else 0) f =
      ∑ m ∈ f.support, if ∀ v, m v ≠ 0 then f.coeff m else 0 := by
  have key : ∀ m : σ →₀ ℕ, ∑ S : Finset σ, (-1 : ℤ) ^ (Fintype.card σ - S.card) *
      ∏ v, (if v ∈ S then (1 : ℤ) else 0) ^ m v = if ∀ v, m v ≠ 0 then 1 else 0 := by
    intro m
    have h1 : ∏ v : σ, ((1 : ℤ) + -(0 : ℤ) ^ m v) = if ∀ v, m v ≠ 0 then 1 else 0 := by
      split_ifs with h
      · exact prod_eq_one fun v _ => by simp [zero_pow (h v)]
      · push Not at h
        obtain ⟨v, hv⟩ := h
        exact prod_eq_zero (mem_univ v) (by simp [hv])
    rw [← h1, prod_add, ← Finset.powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_const_one, one_mul, prod_neg, Finset.card_univ_sdiff]
    congr 1
    rw [← prod_sdiff (subset_univ S)]
    have e1 : ∏ v ∈ S, (if v ∈ S then (1 : ℤ) else 0) ^ m v = 1 :=
      prod_eq_one fun v hv => by simp [hv]
    have e2 : ∏ v ∈ univ \ S, (if v ∈ S then (1 : ℤ) else 0) ^ m v = ∏ v ∈ univ \ S, (0 : ℤ) ^ m v :=
      prod_congr rfl fun v hv => by simp [(by simpa using hv : v ∉ S)]
    rw [e1, e2, mul_one]
  calc ∑ S : Finset σ, (-1 : ℤ) ^ (Fintype.card σ - S.card) * eval (fun v => if v ∈ S then 1 else 0) f
      = ∑ m ∈ f.support, f.coeff m * ∑ S : Finset σ, (-1 : ℤ) ^ (Fintype.card σ - S.card) *
          ∏ v, (if v ∈ S then (1 : ℤ) else 0) ^ m v := by
        simp only [eval_eq', mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun S _ => sum_congr rfl fun m _ => by ring
    _ = _ := by
        refine sum_congr rfl fun m _ => ?_
        rw [key]; split_ifs <;> simp

end InclusionExclusion

section Telescope

lemma list_prod_telescope {A : Type*} [Monoid A] : ∀ (s : ℕ) (u v : Fin (s + 1) → A) (Y : Fin s → A),
    (∀ j, v j * u j = 1) → (∀ j, u j * v j = 1) →
    (List.ofFn fun i : Fin s => u i.castSucc * Y i * v i.succ).prod = u 0 * (List.ofFn Y).prod * v (Fin.last s)
  | 0, u, v, Y, _, h2 => by simp [h2 0]
  | s + 1, u, v, Y, h1, h2 => by
    have ih := list_prod_telescope s (fun j => u j.succ) (fun j => v j.succ) (fun i => Y i.succ)
      (fun j => h1 _) (fun j => h2 _)
    have e : (List.ofFn fun i : Fin s => u i.succ.castSucc * Y i.succ * v i.succ.succ) =
        List.ofFn fun i : Fin s => u i.castSucc.succ * Y i.succ * v i.succ.succ := by
      refine congrArg List.ofFn (funext fun i => ?_)
      rw [Fin.succ_castSucc]
    rw [List.ofFn_succ, List.prod_cons, e, ih, List.ofFn_succ, List.prod_cons]
    have h11 : v (Fin.succ 0) * u (Fin.succ 0) = 1 := h1 _
    simp only [Fin.castSucc_zero, mul_assoc] at h11 ⊢
    rw [← mul_assoc (v (Fin.succ 0)) (u (Fin.succ 0)), h11, one_mul]
    rfl

end Telescope

section Evaluation

/-- Evaluation of `L_η` at integer matrices `Z_1, …, Z_s`. -/
lemma eval_Lsrc (s : ℕ) (η : Fin s → Bool) (Z : Fin s → Matrix (Fin p) (Fin p) ℤ) :
    eval (fun v => Z v.1 v.2.1 v.2.2) (Lsrc p s η) =
      trace (DeltaF p * (List.ofFn fun i => if η i then sigmaF (rho (Z i)) else rho (Z i)).prod) := by
  set ev : MvPolynomial (Fin s × Fin p × Fin p) ℤ →+* ℤ := eval fun v => Z v.1 v.2.1 v.2.2
  have hG : ∀ i, (genMats p s i).map ev = Z i := fun i => by ext a b; simp [genMats, ev]
  have hP : ((List.ofFn fun i => if η i then sigmaF (rho (genMats p s i)) else rho (genMats p s i)).prod).map ev =
      (List.ofFn fun i => if η i then sigmaF (rho (Z i)) else rho (Z i)).prod := by
    rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    simp only [Function.comp_apply, RingHom.mapMatrix_apply]
    split_ifs
    · rw [sigmaF_map, ← rho_map, hG]
    · rw [← rho_map, hG]
  have hD : ((DeltaF p).map (algebraMap ℤ (MvPolynomial (Fin s × Fin p × Fin p) ℤ))).map ev = DeltaF p := by
    ext a b; simp
  have htr : ∀ M : Matrix (FIdx p) (FIdx p) (MvPolynomial (Fin s × Fin p × Fin p) ℤ),
      ev (trace M) = trace (M.map ev) := fun M => by simp [trace, map_sum]
  rw [Lsrc, htr, Matrix.map_mul, hP, hD]

/-- `Δ ρ(P) = Δ` and `ρ(P) Δ = Δ` for permutation matrices. -/
lemma DeltaF_rho_perm [Fact p.Prime] (π : Equiv.Perm (Fin p)) :
    rho (π.permMatrix ℤ) * DeltaF p = DeltaF p ∧ DeltaF p * rho (π.permMatrix ℤ) = DeltaF p := by
  obtain ⟨h1, h2⟩ := rho_perm_mul_Theta (p := p) π
  obtain ⟨h3, h4⟩ := rho_perm_mul_sigma_Theta (p := p) π
  exact ⟨by rw [DeltaF, Matrix.mul_sub, h1, h3], by rw [DeltaF, Matrix.sub_mul, h2, h4]⟩

lemma submatrix_eq_perm_mul {R : Type*} [CommRing R] (M : Matrix (Fin p) (Fin p) R) (σ τ : Equiv.Perm (Fin p)) :
    M.submatrix σ τ = σ.permMatrix R * M * τ⁻¹.permMatrix R := by
  rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Equiv.Perm.inv_def, Equiv.symm_symm]
  rfl

lemma rho_perm_mul_inv {R : Type*} [CommRing R] (π : Equiv.Perm (Fin p)) :
    rho (π.permMatrix R) * rho (π⁻¹.permMatrix R) = 1 ∧ rho (π⁻¹.permMatrix R) * rho (π.permMatrix R) = 1 := by
  constructor
  · rw [← rho_mul, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one, rho_one]
  · rw [← rho_mul, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, rho_one]

/-- Permutation invariance of the evaluations of `L_η`: `L_η(P_0 Z_1 P_1⁻¹, …, P_{s-1} Z_s P_s⁻¹) = L_η(Z)` for
independent permutation matrices `P_0, …, P_s`. -/
lemma eval_Lsrc_perm [Fact p.Prime] (s : ℕ) (η : Fin s → Bool) (Z : Fin s → Matrix (Fin p) (Fin p) ℤ)
    (π : Fin (s + 1) → Equiv.Perm (Fin p)) :
    eval (fun v => Z v.1 (π v.1.castSucc v.2.1) (π v.1.succ v.2.2)) (Lsrc p s η) =
      eval (fun v => Z v.1 v.2.1 v.2.2) (Lsrc p s η) := by
  set Z' : Fin s → Matrix (Fin p) (Fin p) ℤ := fun i => (Z i).submatrix (π i.castSucc) (π i.succ) with hZ'
  have e0 : (fun v : Fin s × Fin p × Fin p => Z v.1 (π v.1.castSucc v.2.1) (π v.1.succ v.2.2)) =
      fun v => Z' v.1 v.2.1 v.2.2 := rfl
  rw [e0, eval_Lsrc, eval_Lsrc]
  set u : Fin (s + 1) → Matrix (FIdx p) (FIdx p) ℤ := fun j => rho ((π j).permMatrix ℤ)
  set w : Fin (s + 1) → Matrix (FIdx p) (FIdx p) ℤ := fun j => rho ((π j)⁻¹.permMatrix ℤ)
  have hσu : ∀ j, sigmaF (u j) = u j := fun j => sigma_rho_perm _
  have hσw : ∀ j, sigmaF (w j) = w j := fun j => sigma_rho_perm _
  have hfac : ∀ i : Fin s, (if η i then sigmaF (rho (Z' i)) else rho (Z' i)) =
      u i.castSucc * (if η i then sigmaF (rho (Z i)) else rho (Z i)) * w i.succ := by
    intro i
    have hz : Z' i = (π i.castSucc).permMatrix ℤ * Z i * (π i.succ)⁻¹.permMatrix ℤ := submatrix_eq_perm_mul _ _ _
    rw [hz, rho_mul, rho_mul]
    split_ifs
    · rw [← hσu i.castSucc, ← hσw i.succ]
      simp only [sigmaF, hodgeConj_mul card_FBasis]
      rfl
    · rfl
  rw [show (List.ofFn fun i => if η i then sigmaF (rho (Z' i)) else rho (Z' i)) =
      List.ofFn fun i : Fin s => u i.castSucc * (if η i then sigmaF (rho (Z i)) else rho (Z i)) * w i.succ from
      by simp only [hfac]]
  rw [list_prod_telescope s u w _ (fun j => (rho_perm_mul_inv (π j)).2) (fun j => (rho_perm_mul_inv (π j)).1)]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (DeltaF_rho_perm (π 0)).2, trace_mul_comm, ← Matrix.mul_assoc,
    (DeltaF_rho_perm (π (Fin.last s))⁻¹).1]

end Evaluation

section OrbitCount

/-- The coefficient of the product of all variables, by inclusion-exclusion over the `0/1` points, for a polynomial
of total degree at most the number of variables. -/
lemma coeff_onesExp_eq_sum_indicator {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ ℤ)
    (hf : f.totalDegree ≤ Fintype.card σ) :
    f.coeff (onesExp σ) = ∑ S : Finset σ, (-1 : ℤ) ^ (Fintype.card σ - S.card) *
      eval (fun v => if v ∈ S then 1 else 0) f := by
  rw [sum_eval_indicator]
  have hfull : ∀ m ∈ f.support, (∀ v, m v ≠ 0) → m = onesExp σ := by
    intro m hm hv
    have h1 := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    have h2 : ∀ v, 1 ≤ m v := fun v => Nat.one_le_iff_ne_zero.2 (hv v)
    have h3 : ∑ v, m v ≤ ∑ _v : σ, 1 := by simpa using h1.trans hf
    have heq : ∑ _v : σ, (1 : ℕ) = ∑ v, m v := le_antisymm (sum_le_sum fun v _ => h2 v) h3
    ext v
    exact ((Finset.sum_eq_sum_iff_of_le (fun v _ => h2 v)).1 heq v (mem_univ v)).symm
  rw [sum_eq_single (onesExp σ)]
  · simp
  · intro m hm hne
    simp only [ite_eq_right_iff]
    exact fun hv => absurd (hfull m hm hv) hne
  · intro h
    rw [notMem_support_iff.1 h]
    simp

/-- `ρ(Z) = 0` if all rows of `Z` are equal (rank at most one): two of the `p^2 > 2p` rows of a minor of `Z ⊗ I_{2p}`
lie in the same colour and are equal. -/
lemma rho_eq_zero_of_rows {R : Type*} [CommRing R] (hp : 3 ≤ p) (Z : Matrix (Fin p) (Fin p) R)
    (h : ∀ x x' y, Z x y = Z x' y) : rho Z = 0 := by
  ext B A
  rw [rho, compound, Matrix.zero_apply]
  have hc : Fintype.card (Fin (2 * p)) < Fintype.card (Fin (p ^ 2)) := by
    simp only [Fintype.card_fin]; nlinarith
  obtain ⟨i, i', hne, hii'⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (ofLex (B.enum i)).2) hc
  refine det_zero_of_row_eq hne (funext fun k => ?_)
  show tensorId Z (B.enum i) (A.enum k) = tensorId Z (B.enum i') (A.enum k)
  unfold tensorId
  rw [hii']
  split_ifs
  · exact h _ _ _
  · rfl

/-- `ρ(Z) = 0` if all columns of `Z` are equal. -/
lemma rho_eq_zero_of_cols {R : Type*} [CommRing R] (hp : 3 ≤ p) (Z : Matrix (Fin p) (Fin p) R)
    (h : ∀ x y y', Z x y = Z x y') : rho Z = 0 := by
  ext B A
  rw [rho, compound, Matrix.zero_apply]
  have hc : Fintype.card (Fin (2 * p)) < Fintype.card (Fin (p ^ 2)) := by
    simp only [Fintype.card_fin]; nlinarith
  obtain ⟨i, i', hne, hii'⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (ofLex (A.enum i)).2) hc
  refine det_zero_of_column_eq hne (fun k => ?_)
  show tensorId Z (B.enum k) (A.enum i) = tensorId Z (B.enum k) (A.enum i')
  unfold tensorId
  rw [hii']
  split_ifs
  · exact h _ _ _
  · rfl

/-- `L_η(Z) = 0` if `ρ(Z_i) = 0` for some `i`. -/
lemma eval_Lsrc_eq_zero (s : ℕ) (η : Fin s → Bool) (Z : Fin s → Matrix (Fin p) (Fin p) ℤ) (i : Fin s)
    (hi : rho (Z i) = 0) : eval (fun v => Z v.1 v.2.1 v.2.2) (Lsrc p s η) = 0 := by
  rw [eval_Lsrc]
  have : (List.ofFn fun i => if η i then sigmaF (rho (Z i)) else rho (Z i)).prod = 0 := by
    apply List.prod_eq_zero
    rw [List.mem_ofFn]
    exact ⟨i, by simp [hi, sigmaF, hodgeConj]⟩
  rw [this, Matrix.mul_zero, trace_zero]

variable [Fact p.Prime]

lemma rotFin_zero : rotFin (0 : ZMod p) = Equiv.refl _ := by
  ext i; simp [rotFin]

lemma rotFin_add (g h : ZMod p) : rotFin (g + h) = (rotFin h).trans (rotFin g) := by
  ext i; simp [rotFin, add_assoc, add_comm h g]

variable (p) in
/-- The shift `(i, a, b) ↦ (i, a + g_i, b + g_{i+1})` of the positions of the entries of `Z_1, …, Z_s`. -/
def posShift (s : ℕ) (g : Fin (s + 1) → ZMod p) : Equiv.Perm (Fin s × Fin p × Fin p) where
  toFun v := (v.1, rotFin (g v.1.castSucc) v.2.1, rotFin (g v.1.succ) v.2.2)
  invFun v := (v.1, (rotFin (g v.1.castSucc)).symm v.2.1, (rotFin (g v.1.succ)).symm v.2.2)
  left_inv v := by simp
  right_inv v := by simp

variable (p) in
/-- The action of `𝔽_p^{s+1}` on sets of positions (supports of `0/1` matrices) by `posShift`. -/
@[instance_reducible] def shiftAction (s : ℕ) : AddAction (Fin (s + 1) → ZMod p) (Finset (Fin s × Fin p × Fin p)) where
  vadd g S := S.map (posShift p s g).toEmbedding
  zero_vadd S := by
    ext v
    show v ∈ S.map (posShift p s 0).toEmbedding ↔ v ∈ S
    rw [mem_map_equiv]
    simp [posShift, rotFin_zero]
  add_vadd g h S := by
    ext v
    show v ∈ S.map (posShift p s (g + h)).toEmbedding ↔
      v ∈ (S.map (posShift p s h).toEmbedding).map (posShift p s g).toEmbedding
    rw [mem_map_equiv, mem_map_equiv, mem_map_equiv]
    simp [posShift, rotFin_add]

/-- The `0/1` matrices of a set of positions. -/
def indMats (s : ℕ) (S : Finset (Fin s × Fin p × Fin p)) : Fin s → Matrix (Fin p) (Fin p) ℤ :=
  fun i a b => if (i, a, b) ∈ S then 1 else 0

lemma mem_vadd_iff (s : ℕ) (g : Fin (s + 1) → ZMod p) (S : Finset (Fin s × Fin p × Fin p))
    (v : Fin s × Fin p × Fin p) :
    v ∈ (shiftAction p s).vadd g S ↔ (posShift p s g).symm v ∈ S :=
  mem_map_equiv

/-- A shift fixing `S` preserves its `0/1` matrices. -/
lemma indMats_of_fixed (s : ℕ) (g : Fin (s + 1) → ZMod p) (S : Finset (Fin s × Fin p × Fin p))
    (hg : (shiftAction p s).vadd g S = S) (i : Fin s) (x y : Fin p) :
    indMats s S i (rotFin (g i.castSucc) x) (rotFin (g i.succ) y) = indMats s S i x y := by
  have h := mem_vadd_iff s g S (posShift p s g (i, x, y))
  rw [hg, Equiv.symm_apply_apply] at h
  simp only [indMats]
  have : posShift p s g (i, x, y) = (i, rotFin (g i.castSucc) x, rotFin (g i.succ) y) := rfl
  rw [this] at h
  by_cases hm : (i, x, y) ∈ S
  · simp [hm, h.2 hm]
  · have hm' : (i, rotFin (g i.castSucc) x, rotFin (g i.succ) y) ∉ S := fun h' => hm (h.1 h')
    simp [hm, hm']


omit [Fact p.Prime] in
/-- Orbit sums: if `n` divides `|orbit(x)| f(x)` for every `x`, then `n` divides `∑_x f(x)`. -/
lemma dvd_sum_of_dvd_ncard_orbit_mul {G X : Type*} [AddGroup G] [AddAction G X] [Fintype X]
    (f : X → ℤ) (hf : ∀ (g : G) x, f (g +ᵥ x) = f x) (n : ℤ)
    (h : ∀ x, n ∣ ((AddAction.orbit G x).ncard : ℤ) * f x) : n ∣ ∑ x, f x := by
  classical
  let Ω := AddAction.orbitRel.Quotient G X
  have hsum : ∑ x, f x = ∑ ω : Ω, ∑ x : {x : X // (Quotient.mk'' x : Ω) = ω}, f x.1 :=
    (Fintype.sum_equiv (Equiv.sigmaFiberEquiv (fun x : X => (Quotient.mk'' x : Ω))).symm f
      (fun s => f s.2.1) (fun _ => rfl)).trans
      (Fintype.sum_sigma (fun s : Σ ω : Ω, {x : X // (Quotient.mk'' x : Ω) = ω} => f s.2.1))
  rw [hsum]
  refine Finset.dvd_sum fun ω _ => ?_
  have hconst : ∀ x : {x : X // (Quotient.mk'' x : Ω) = ω}, f x.1 = f ω.out := by
    intro x
    have hx : x.1 ∈ AddAction.orbit G ω.out := by
      have : (Quotient.mk'' x.1 : Ω) = Quotient.mk'' ω.out := by rw [x.2, Quotient.out_eq']
      exact Quotient.exact' this
    obtain ⟨g, hg⟩ := hx
    rw [← hg, hf]
  have hfib : Fintype.card {x : X // (Quotient.mk'' x : Ω) = ω} = (AddAction.orbit G ω.out).ncard := by
    rw [← Nat.card_coe_set_eq, Fintype.card_eq_nat_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    constructor
    · intro hx
      have : (Quotient.mk'' x : Ω) = Quotient.mk'' ω.out := by rw [hx, Quotient.out_eq']
      exact Quotient.exact' this
    · intro hx
      have : (Quotient.mk'' x : Ω) = Quotient.mk'' ω.out :=
        Quotient.sound' (AddAction.orbitRel_apply.mpr hx)
      rw [this, Quotient.out_eq']
  rw [Fintype.sum_congr _ _ hconst, sum_const, card_univ, hfib, nsmul_eq_mul]
  exact h ω.out

/-- A nonzero vector with a zero coordinate has two adjacent coordinates of which exactly one is zero. -/
lemma exists_adjacent_zero {s : ℕ} (a : Fin (s + 1) → ZMod p) (h0 : a ≠ 0) (hz : ∃ j, a j = 0) :
    ∃ i : Fin s, (a i.castSucc = 0 ∧ a i.succ ≠ 0) ∨ (a i.castSucc ≠ 0 ∧ a i.succ = 0) := by
  by_contra hc
  push Not at hc
  have hall : ∀ j : Fin (s + 1), (a 0 = 0 ↔ a j = 0) := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [ih]
      exact ⟨(hc i).1, fun h => by_contra fun h' => (hc i).2 h' h⟩
  obtain ⟨j, hj⟩ := hz
  apply h0
  funext k
  exact (hall k).1 ((hall j).2 hj)

lemma finZ_rotFin_smul {s : ℕ} (a : Fin (s + 1) → ZMod p) (j : Fin (s + 1)) (t : ZMod p) (x : Fin p) :
    finZ (rotFin ((t.val • a) j) x) = finZ x + t * a j := by
  rw [finZ_rotFin, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- **Proposition 4.4** (orbit count). `p^{s+4}` divides `[Z_1^J ⋯ Z_s^J] L_η`. The coefficient is the alternating
sum of the values of `L_η` at the `0/1` matrices (inclusion-exclusion, since `L_η` has total degree `s p^2`); the
shifts `Z_i ↦ P^{a_{i-1}} Z_i P^{-a_i}` act on them, and every orbit contributes a multiple of `p^{s+4}`. -/
theorem orbit_count (hp5 : 5 ≤ p) (s : ℕ) (hs : 1 ≤ s) (η : Fin s → Bool) :
    (p : ℤ) ^ (s + 4) ∣ (Lsrc p s η).coeff (onesExp _) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨h3, h4⟩ := word_source_content hp5 s hs η
  let _ := shiftAction p s
  set L := Lsrc p s η
  have hdeg : L.totalDegree ≤ Fintype.card (Fin s × Fin p × Fin p) := by
    have := totalDegree_Lsrc (p := p) s η
    simpa [Fintype.card_prod, Fintype.card_fin, sq, mul_assoc] using this
  rw [coeff_onesExp_eq_sum_indicator _ hdeg]
  set F : Finset (Fin s × Fin p × Fin p) → ℤ := fun S =>
    (-1 : ℤ) ^ (Fintype.card (Fin s × Fin p × Fin p) - S.card) *
      eval (fun v => if v ∈ S then 1 else 0) L with hF
  have hevS : ∀ S : Finset (Fin s × Fin p × Fin p), eval (fun v => if v ∈ S then (1 : ℤ) else 0) L =
      eval (fun v => indMats s S v.1 v.2.1 v.2.2) L := fun S => rfl
  -- invariance under the shifts
  have hinv : ∀ (g : Fin (s + 1) → ZMod p) S, F (g +ᵥ S) = F S := by
    intro g S
    simp only [hF]
    congr 1
    · rw [show (g +ᵥ S).card = S.card from card_map _]
    · have := eval_Lsrc_perm (p := p) s η (indMats s S) (fun j => (rotFin (g j))⁻¹)
      rw [hevS, hevS, ← this]
      refine congrArg (fun x => eval x L) (funext fun v => ?_)
      simp only [indMats, Prod.mk.eta]
      exact if_congr ((mem_vadd_iff s g S v).trans Iff.rfl) rfl rfl
  apply dvd_sum_of_dvd_ncard_orbit_mul F hinv
  intro S
  set St := AddAction.stabilizer (Fin (s + 1) → ZMod p) S
  have hfix : ∀ g ∈ St, ∀ i x y, indMats s S i (rotFin (g i.castSucc) x) (rotFin (g i.succ) y) =
      indMats s S i x y := fun g hg => indMats_of_fixed s g S (AddAction.mem_stabilizer_iff.1 hg)
  have hcard : Nat.card St * (AddAction.orbit (Fin (s + 1) → ZMod p) S).ncard = p ^ (s + 1) := by
    rw [← AddAction.index_stabilizer, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hF3 : (p : ℤ) ^ 3 ∣ F S := Dvd.dvd.mul_left (dvd_eval_of_coeffDvd h3 _) _
  by_cases hA : ∃ a : Fin (s + 1) → ZMod p, a ∈ St ∧ a ≠ 0 ∧ ∃ j, a j = 0
  · -- a stabiliser element with a zero coordinate: some `Z_i` has rank one and the summand vanishes
    obtain ⟨a, haS, ha0, hz⟩ := hA
    obtain ⟨i, hi⟩ := exists_adjacent_zero a ha0 hz
    have hrho : rho (indMats s S i) = 0 := by
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine rho_eq_zero_of_cols (by omega) _ fun x y y' => ?_
        set t : ZMod p := (finZ y' - finZ y) / a i.succ
        have hk := hfix (t.val • a) (AddSubgroup.nsmul_mem _ haS _) i x y
        have e1 : rotFin ((t.val • a) i.castSucc) x = x :=
          finZ.injective (by rw [finZ_rotFin_smul, h1, mul_zero, add_zero])
        have e2 : rotFin ((t.val • a) i.succ) y = y' :=
          finZ.injective (by rw [finZ_rotFin_smul, div_mul_cancel₀ _ h2]; ring)
        rw [e1, e2] at hk
        exact hk.symm
      · refine rho_eq_zero_of_rows (by omega) _ fun x x' y => ?_
        set t : ZMod p := (finZ x' - finZ x) / a i.castSucc
        have hk := hfix (t.val • a) (AddSubgroup.nsmul_mem _ haS _) i x y
        have e1 : rotFin ((t.val • a) i.castSucc) x = x' :=
          finZ.injective (by rw [finZ_rotFin_smul, div_mul_cancel₀ _ h1]; ring)
        have e2 : rotFin ((t.val • a) i.succ) y = y :=
          finZ.injective (by rw [finZ_rotFin_smul, h2, mul_zero, add_zero])
        rw [e1, e2] at hk
        exact hk.symm
    have hz0 : F S = 0 := by
      simp only [hF]
      rw [hevS, eval_Lsrc_eq_zero s η _ i hrho, mul_zero]
    rw [hz0, mul_zero]
    exact dvd_zero _
  · push Not at hA
    have hinj : Function.Injective (fun g : St => (g : Fin (s + 1) → ZMod p) 0) := by
      intro g h hgh
      by_contra hne
      have hd : (g : Fin (s + 1) → ZMod p) - h ∈ St := St.sub_mem g.2 h.2
      have hd0 : (g : Fin (s + 1) → ZMod p) - h ≠ 0 := fun e => hne (Subtype.ext (sub_eq_zero.1 e))
      exact hA _ hd hd0 0 (by simpa [sub_eq_zero] using hgh)
    have hle : Nat.card St ≤ p := by
      have := Nat.card_le_card_of_injective _ hinj
      rwa [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at this
    by_cases h1 : Nat.card St = 1
    · rw [h1, one_mul] at hcard
      rw [hcard, show (p : ℤ) ^ (s + 4) = (p : ℤ) ^ (s + 1) * p ^ 3 by ring]
      push_cast
      exact mul_dvd_mul_left _ hF3
    · have hne : St ≠ ⊥ := fun h => h1 (AddSubgroup.card_eq_one.2 h)
      obtain ⟨⟨a, haS⟩, ha⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).1 hne
      have ha0 : a ≠ 0 := fun e => ha (Subtype.ext e)
      have hall : ∀ j, a j ≠ 0 := hA a haS ha0
      -- the summand is a value at circulants, divisible by `p^4`
      have hF4 : (p : ℤ) ^ 4 ∣ F S := by
        apply Dvd.dvd.mul_left
        set μ : Fin (s + 1) → Equiv.Perm (Fin p) :=
          fun j => (finZ.trans (Equiv.mulLeft₀ (a j) (hall j))).trans finZ.symm
        have hμ : ∀ j x, finZ (μ j x) = a j * finZ x := fun j x => by simp [μ]
        have hP := eval_Lsrc_perm (p := p) s η (indMats s S) μ
        rw [hevS, ← hP]
        set C : Fin s → Matrix (Fin p) (Fin p) ℤ := fun i x y => indMats s S i (μ i.castSucc x) (μ i.succ y)
          with hC
        have hrot : ∀ i, RotInv (C i) := by
          intro i g
          ext x y
          show indMats s S i (μ i.castSucc (rotFin g x)) (μ i.succ (rotFin g y)) =
            indMats s S i (μ i.castSucc x) (μ i.succ y)
          rw [← hfix (g.val • a) (AddSubgroup.nsmul_mem _ haS _) i (μ i.castSucc x) (μ i.succ y)]
          congr 1 <;> apply finZ.injective <;> rw [finZ_rotFin_smul, hμ, hμ, finZ_rotFin] <;> ring
        set c : Fin s × ZMod p → ℤ := fun v => C v.1 (finZ.symm 0) (finZ.symm v.2)
        have hcirc : (fun v : Fin s × Fin p × Fin p => indMats s S v.1 (μ v.1.castSucc v.2.1) (μ v.1.succ v.2.2)) =
            fun v => c (v.1, ((v.2.2 : ℕ) : ZMod p) - ((v.2.1 : ℕ) : ZMod p)) := by
          funext v
          exact (hrot v.1).eq_circ v.2.1 v.2.2
        rw [hcirc]
        have hcomp : (eval c).comp (circSubstMany p s).toRingHom =
            eval (fun v : Fin s × Fin p × Fin p => c (v.1, ((v.2.2 : ℕ) : ZMod p) - ((v.2.1 : ℕ) : ZMod p))) :=
          MvPolynomial.ringHom_ext (fun r => by simp) (fun v => by simp [circSubstMany])
        rw [← hcomp]
        exact dvd_eval_of_coeffDvd h4 c
      -- the orbit has at least `p^s` points
      have hpow : p ^ s ∣ (AddAction.orbit (Fin (s + 1) → ZMod p) S).ncard := by
        have hd : (AddAction.orbit (Fin (s + 1) → ZMod p) S).ncard ∣ p ^ (s + 1) := Dvd.intro_left _ hcard
        obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).1 hd
        rw [hk']
        apply pow_dvd_pow
        by_contra hlt
        push Not at hlt
        have : p ^ (s + 1) ≤ p ^ (k + 1) := by
          rw [← hcard, hk', pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ hle
        have := Nat.pow_le_pow_iff_right hp.one_lt |>.1 this
        omega
      obtain ⟨c, hc⟩ := hpow
      obtain ⟨d, hd⟩ := hF4
      rw [hc, hd]
      exact ⟨c * d, by push_cast; ring⟩

end OrbitCount

/-- `Tr_E(N - T) = 0`, since `T` is conjugate to `N`. -/
theorem trace_N_sub_T (hp : p.Prime) (hp2 : p ≠ 2) : trace (N p - T p) = 0 := by
  have h := trace_T_pow hp hp2 1
  simp only [pow_one] at h
  rw [trace_sub, h, sub_self]

/-- `w(u ++ v) = w(u) w(v)`. -/
lemma wordEval_append {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] (A B : Matrix n n R)
    (u v : List Bool) : wordEval A B (u ++ v) = wordEval A B u * wordEval A B v := by
  simp [wordEval, List.map_append, List.prod_append]

/-- If `n ∣ Tr((A - B) w(A, B))` for every word `w`, then every word of length `m` has the trace of `A^m` modulo `n`:
every letter `B` can be replaced by `A`, since `Tr(U B V) - Tr(U A V) = -Tr((A - B) V U)`. -/
lemma trace_wordEval_modEq {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℤ) (n : ℤ)
    (h : ∀ w : List Bool, n ∣ trace ((A - B) * wordEval A B w)) (w : List Bool) :
    trace (wordEval A B w) ≡ trace (A ^ w.length) [ZMOD n] := by
  suffices H : ∀ w u : List Bool,
      trace (wordEval A B u * wordEval A B w) ≡ trace (wordEval A B u * A ^ w.length) [ZMOD n] by
    simpa using H w []
  intro w
  induction w with
  | nil => intro u; simp
  | cons b w ih =>
    intro u
    have step1 : trace (wordEval A B u * wordEval A B (b :: w)) ≡
        trace (wordEval A B u * (A * wordEval A B w)) [ZMOD n] := by
      rw [wordEval_cons]
      cases b
      · rfl
      · apply Int.ModEq.symm
        rw [Int.modEq_iff_dvd]
        have hd := h (w ++ u)
        rw [wordEval_append] at hd
        have e1 : trace (wordEval A B u * B * wordEval A B w) = trace (B * (wordEval A B w * wordEval A B u)) := by
          rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
        have e2 : trace (wordEval A B u * (A * wordEval A B w)) =
            trace (A * (wordEval A B w * wordEval A B u)) := by
          rw [trace_mul_comm, Matrix.mul_assoc]
        have : trace (wordEval A B u * (if true = true then B else A) * wordEval A B w) -
            trace (wordEval A B u * (A * wordEval A B w)) =
            -trace ((A - B) * (wordEval A B w * wordEval A B u)) := by
          simp only [↓reduceIte]
          rw [e1, e2, Matrix.sub_mul, trace_sub]
          ring
        rw [Matrix.mul_assoc] at this
        rw [this]
        exact (dvd_neg).2 hd
    have step2 : trace (wordEval A B u * (A * wordEval A B w)) ≡
        trace (wordEval A B u * A ^ (b :: w).length) [ZMOD n] := by
      have := ih (u ++ [false])
      rw [wordEval_append] at this
      simp only [wordEval, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte, List.prod_cons,
        List.prod_nil, Matrix.mul_one] at this ⊢
      rw [List.length_cons, pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact this
    exact step1.trans step2

/-- **Theorem 4.1** (word equality), first statement: `Tr_E((N - T) w(N, T)) ≡ 0 (mod p^3)` for every word `w`. -/
theorem trace_ideal (hp : p.Prime) (hp5 : 5 ≤ p) (w : List Bool) :
    (p : ℤ) ^ 3 ∣ trace ((N p - T p) * wordEval (N p) (T p) w) := by
  have := Fact.mk hp
  by_cases hw : w = []
  · rw [hw, wordEval_nil, Matrix.mul_one, trace_N_sub_T hp (by omega)]
    exact dvd_zero _
  set s := w.length
  have hs : 1 ≤ s := List.length_pos_iff.2 hw
  have hofn : List.ofFn (fun i : Fin s => w.get i) = w := List.ofFn_get w
  have hc := coeff_Lsrc hp (by omega) s (fun i => w.get i)
  have ho := orbit_count hp5 s hs (fun i => w.get i)
  rw [hc, hofn] at ho
  set X := trace ((N p - T p) * wordEval (N p) (T p) w)
  have hfact : ((p ! : ℕ) : ℤ) = p * ((p - 1)! : ℕ) := by
    rw [← Nat.mul_factorial_pred hp.ne_zero]; push_cast; ring
  rw [hfact, mul_pow, mul_assoc, show s + 4 = (s + 1) + 3 by ring, pow_add] at ho
  have ho' := (mul_dvd_mul_iff_left (pow_ne_zero (s + 1) (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))).1 ho
  have hcop : IsCoprime ((p : ℤ) ^ 3) ((((p - 1)! : ℕ) : ℤ) ^ (s + 1)) := by
    apply IsCoprime.pow
    rw [Nat.isCoprime_iff_coprime]
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_
    have := hp.dvd_factorial.1 hd
    omega
  exact hcop.dvd_of_dvd_mul_left ho'

/-- **Theorem 4.1** (word equality). For primes `p ≥ 5`: `Tr_E((N - T) w(N, T)) ≡ 0 (mod p^3)` for every word `w`;
every word of length `m` in `N` and `T` has the same trace as `N^m` modulo `p^3`; in particular
`Tr_E(M^2) = Tr_E(TNTN) ≡ Tr_E(N^4) (mod p^3)`. -/
theorem word_equality (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∀ w : List Bool, (p : ℤ) ^ 3 ∣ trace ((N p - T p) * wordEval (N p) (T p) w)) ∧
      (∀ w : List Bool, trace (wordEval (N p) (T p) w) ≡ trace (N p ^ w.length) [ZMOD (p : ℤ) ^ 3]) ∧
      trace (M p * M p) ≡ trace (N p ^ 4) [ZMOD (p : ℤ) ^ 3] := by
  have h1 := trace_ideal hp hp5
  have h2 := trace_wordEval_modEq (N p) (T p) ((p : ℤ) ^ 3) h1
  refine ⟨h1, h2, ?_⟩
  have := h2 [true, false, true, false]
  simpa [wordEval, M, Matrix.mul_assoc] using this

end AlonTarsiTwoP
