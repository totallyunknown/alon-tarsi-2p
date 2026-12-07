/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Routings
import AlonTarsiTwoP.PsiForm

/-!
# Frobenius roots on circulants and the three-cycle form (Section 4.3, Lemma 4.6)

On circulants `K = circ c` the polynomials `A/p^3` and `Ξ/p^3` are `p`-th powers modulo `p`. Their `p`-th roots are
given explicitly by the exponent matrices fixed by the simultaneous cyclic rotation of rows and columns, the circulant
exponent matrices `M_{i,j} = m_{j-i}` with `∑_d m_d = p` (`circExp m`):

* `hForm = ∑_m ([K^{M_m}] A / p^3) c^m` and `qForm = ∑_m ([K^{M_m}] Ξ / p^3) c^m`, forms of degree `p` in `𝔽_p[c]`;
* `frobenius_root_A`, `frobenius_root_Xi`: `(A/p^3)(circ c) ≡ h(c)^p` and `(Ξ/p^3)(circ c) ≡ q(c)^p (mod p)`;
* `q_eq_h` (**equation (4.3)**): `q(c) = h(c) - ω(c)^{2p} h(c⁻¹)` in the localisation at `ω`, written as the
  polynomial identity `ω^{p^2-2p} q(c) = ω^{p^2-2p} h(c) - h(c^{p-1})` (in characteristic `p`, `c^p = ω^p`, so
  `c⁻¹ = c^{p-1}/ω^p`);
* Lemma 4.6 (`three_cycle_form`, `q_eq_Psi`) is proved in `AlonTarsiTwoP.SourceContent` from the routing count of
  `AlonTarsiTwoP.ThreeCycleCount`; this file defines `ᾱ = A(I)/p^3` (`alphaBar`) and `β̄ = Ψ(δ)` (`betaBar`).
-/

namespace AlonTarsiTwoP

open Finset MvPolynomial Matrix
open scoped Nat

variable (p : ℕ) [Fact p.Prime]

/-- The circulant exponent matrix `M_{i,j} = m_{j-i}`. -/
def circExp (m : ZMod p → ℕ) : Fin p → Fin p → ℕ := fun i j => m (((j : ℕ) : ZMod p) - ((i : ℕ) : ZMod p))

/-- The exponent vectors `m : 𝔽_p → ℕ` with `∑_d m_d = p` (entries bounded by `p`). -/
noncomputable def circExps : Finset (ZMod p → ℕ) :=
  (univ.filter fun m : ZMod p → Fin (p + 1) => ∑ d, (m d : ℕ) = p).image fun m d => (m d : ℕ)

/-- The `p`-th root of `(F/p^3)(circ c)` modulo `p`: `∑_m ([K^{M_m}] F / p^3) c^m`. -/
noncomputable def frobRoot (F : KRing p) : CRing p :=
  ∑ m ∈ circExps p, C ((((F.coeff (expK (circExp p m))) / (p : ℤ) ^ 3 : ℤ)) : ZMod p) *
    monomial (Finsupp.equivFunOnFinite.symm m) 1

/-- `h(c)`, the Frobenius root of `(A/p^3)(circ c)`. -/
noncomputable def hForm : CRing p := frobRoot p (srcA p)

/-- `q(c)`, the Frobenius root of `(Ξ/p^3)(circ c)`. -/
noncomputable def qForm : CRing p := frobRoot p (Xi p)

/-- The substitution `c ↦ c^{p-1}` (convolution power) in polynomials in `c`. -/
noncomputable def substPowPred : CRing p →ₐ[ZMod p] CRing p :=
  bind₁ fun d => (cGen p ^ (p - 1)).coeff d

/-- `ᾱ = A(I)/p^3 mod p`. -/
noncomputable def alphaBar : ZMod p :=
  (((aeval (fun ij : Fin p × Fin p => if ij.1 = ij.2 then (1 : ℤ) else 0) (srcA p)) / (p : ℤ) ^ 3 : ℤ) : ZMod p)

/-- `β̄ = Ψ(δ)` with `δ = P^0`. -/
noncomputable def betaBar : ZMod p := eval (fun d => if d = 0 then 1 else 0) (PsiPoly p)

variable {p}

/-! ## Circulant exponent matrices -/

/-- `Fin p ≃ ZMod p`, `i ↦ (i : ℕ)`. -/
def finZ : Fin p ≃ ZMod p where
  toFun i := ((i : ℕ) : ZMod p)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (by simp [ZMod.val_cast_of_lt i.2])
  right_inv x := ZMod.natCast_zmod_val x

lemma circExps_sum {m : ZMod p → ℕ} (hm : m ∈ circExps p) : ∑ d, m d = p := by
  obtain ⟨m', hm', rfl⟩ := mem_image.1 hm
  exact (mem_filter.1 hm').2

lemma mem_circExps_iff (m : ZMod p → ℕ) : m ∈ circExps p ↔ ∑ d, m d = p := by
  constructor
  · exact circExps_sum
  · intro h
    refine mem_image.2 ⟨fun d => ⟨m d, ?_⟩, mem_filter.2 ⟨mem_univ _, by simpa using h⟩, rfl⟩
    have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ d)
    omega

/-! ### Homogeneity of `A` and `Ξ` -/

/-- The determinant of a matrix of linear forms (or zeros) is a form of degree the size. -/
lemma isHomogeneous_det_of_linear {n σ R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n (MvPolynomial σ R)) (hM : ∀ i j, (M i j).IsHomogeneous 1) :
    M.det.IsHomogeneous (Fintype.card n) := by
  rw [det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def]
  have h : (∏ i, M (σ i) i).IsHomogeneous (∑ _i : n, 1) := IsHomogeneous.prod _ _ _ fun i _ => hM _ _
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · rw [h1]; simpa using h
  · rw [h1]; simpa using h.neg

omit [Fact p.Prime] in
lemma isHomogeneous_rho_generic (B A : FIdx p) :
    (rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ) B A).IsHomogeneous (p ^ 2) := by
  have h := isHomogeneous_det_of_linear ((tensorId (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)).submatrix B.enum A.enum)
    (fun i j => by
      simp only [submatrix_apply, tensorId]
      split_ifs
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _)
  rw [Fintype.card_fin] at h
  exact h

omit [Fact p.Prime] in
lemma isHomogeneous_trace_rho (D : Matrix (FIdx p) (FIdx p) ℤ) :
    (trace (D.map (Int.castRingHom (KRing p)) * rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ))).IsHomogeneous (p ^ 2) := by
  simp only [trace, Matrix.diag, mul_apply, map_apply]
  refine IsHomogeneous.sum _ _ _ fun B _ => IsHomogeneous.sum _ _ _ fun A _ => ?_
  have := (isHomogeneous_rho_generic A B).C_mul (D B A : ℤ)
  simpa using this

omit [Fact p.Prime] in
/-- `A` is a form of degree `p^2`. -/
lemma srcA_isHomogeneous : (srcA p).IsHomogeneous (p ^ 2) := by
  have h := trace_Theta_rho (p := p) (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)
  have hX : (fun ij : Fin p × Fin p => Matrix.mvPolynomialX (Fin p) (Fin p) ℤ ij.1 ij.2) = X := funext fun _ => rfl
  rw [hX] at h
  have h2 : (srcA p) = trace ((Theta p).map (Int.castRingHom (KRing p)) *
      rho (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ)) := by
    rw [h]; exact (aeval_X_left_apply (srcA p)).symm
  rw [h2]
  exact isHomogeneous_trace_rho _

omit [Fact p.Prime] in
/-- `Ξ` is a form of degree `p^2`. -/
lemma Xi_isHomogeneous : (Xi p).IsHomogeneous (p ^ 2) := by
  have hB := trace_sigmaTheta_rho_generic (p := p)
  have hA := srcA_isHomogeneous (p := p)
  rw [Xi]
  refine hA.sub ?_
  rw [← hB]
  exact isHomogeneous_trace_rho _


/-! ### Frobenius roots on circulants -/

section FrobRoot

/-- The rotation `i ↦ i + g` of `Fin p`. -/
def rotFin (g : ZMod p) : Equiv.Perm (Fin p) := (finZ.trans (Equiv.addRight g)).trans finZ.symm

lemma finZ_rotFin (g : ZMod p) (i : Fin p) : finZ (rotFin g i) = finZ i + g := by
  simp [rotFin]

/-- The simultaneous rotation of rows and columns. -/
def rot2 (g : ZMod p) : Equiv.Perm (Fin p × Fin p) := Equiv.prodCongr (rotFin g) (rotFin g)

lemma rot2_zero : rot2 (0 : ZMod p) = Equiv.refl _ := by
  ext ij <;> simp [rot2, rotFin]

lemma rot2_add (g h : ZMod p) : rot2 (g + h) = (rot2 h).trans (rot2 g) := by
  ext ij <;> simp [rot2, rotFin, add_assoc, add_comm h g]

/-- The monomial of the circulant substitution: `∏_{ij} c_{j-i}^{M_{ij}}`. -/
noncomputable def circMon (M : Fin p × Fin p →₀ ℕ) : CRing p :=
  ∏ ij : Fin p × Fin p, X (finZ ij.2 - finZ ij.1) ^ M ij

lemma circSubst_map_eq_sum (G : KRing p) :
    (circSubst p G).map (Int.castRingHom (ZMod p)) =
      ∑ M ∈ G.support, C ((G.coeff M : ℤ) : ZMod p) * circMon M := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, map_sum]
  refine sum_congr rfl fun M _ => ?_
  rw [circSubst, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod,
    MvPolynomial.algebraMap_eq, map_C]
  simp only [map_pow, map_X, circMon]
  rfl

lemma circMon_rot (g : ZMod p) (M : Fin p × Fin p →₀ ℕ) :
    circMon (Finsupp.equivMapDomain (rot2 g) M) = circMon M := by
  rw [circMon, circMon, ← Equiv.prod_comp (rot2 g)]
  refine prod_congr rfl fun ij _ => ?_
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  congr 2
  simp only [rot2, Equiv.prodCongr_apply, Prod.map, finZ_rotFin]
  ring

/-- The rotation action on a rotation-invariant finite set of exponent matrices. -/
@[instance_reducible] def rotAction (S : Finset (Fin p × Fin p →₀ ℕ))
    (hS : ∀ (g : ZMod p) M, M ∈ S → Finsupp.equivMapDomain (rot2 g) M ∈ S) : AddAction (ZMod p) S where
  vadd g x := ⟨Finsupp.equivMapDomain (rot2 g) x.1, hS g x.1 x.2⟩
  zero_vadd x := Subtype.ext (by
    show Finsupp.equivMapDomain (rot2 0) x.1 = x.1
    rw [rot2_zero]; exact Finsupp.equivMapDomain_refl _)
  add_vadd g h x := Subtype.ext (by
    show Finsupp.equivMapDomain (rot2 (g + h)) x.1 = Finsupp.equivMapDomain (rot2 g) (Finsupp.equivMapDomain (rot2 h) x.1)
    rw [rot2_add]; exact Finsupp.equivMapDomain_trans _ _ _)

/-- Orbit sums for the rotation (Lemma 3.2): modulo `p` only the rotation-invariant exponent matrices count. -/
lemma sum_rot_fixed (S : Finset (Fin p × Fin p →₀ ℕ))
    (hS : ∀ (g : ZMod p) M, M ∈ S → Finsupp.equivMapDomain (rot2 g) M ∈ S)
    (f : (Fin p × Fin p →₀ ℕ) → CRing p) (hf : ∀ g M, f (Finsupp.equivMapDomain (rot2 g) M) = f M) :
    ∑ M ∈ S, f M = ∑ M ∈ S.filter (fun M => ∀ g : ZMod p, Finsupp.equivMapDomain (rot2 g) M = M), f M := by
  classical
  let _ := rotAction S hS
  obtain ⟨y, hy⟩ := orbit_sums_pGroup (G := ZMod p) (X := S) (fun x => f x.1) (fun g x => hf g x.1)
    (Fact.out : p.Prime) (k := 1) (by rw [ZMod.card, pow_one])
  have hp0 : (p : CRing p) = 0 := CharP.cast_eq_zero _ p
  rw [hp0, zero_mul, sub_eq_zero] at hy
  rw [← Finset.sum_coe_sort S, hy, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort S]
  refine sum_congr rfl fun x _ => ?_
  have hiff : (∀ g : ZMod p, g +ᵥ x = x) ↔ ∀ g : ZMod p, Finsupp.equivMapDomain (rot2 g) x.1 = x.1 :=
    ⟨fun h g => congrArg Subtype.val (h g), fun h g => Subtype.ext (h g)⟩
  by_cases h : ∀ g : ZMod p, Finsupp.equivMapDomain (rot2 g) x.1 = x.1
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

lemma finZ_symm_add (g : ZMod p) (i : Fin p) : rotFin g i = finZ.symm (finZ i + g) := rfl

lemma expK_circExp_apply (m : ZMod p → ℕ) (i j : Fin p) :
    expK (circExp p m) (i, j) = m (finZ j - finZ i) := rfl

lemma finZ_rotFin_symm (g : ZMod p) (i : Fin p) : finZ ((rotFin g).symm i) = finZ i - g := by
  simp [rotFin, sub_eq_add_neg]

/-- A rotation-invariant exponent matrix is circulant. -/
lemma eq_circ_of_fixed {M : Fin p × Fin p →₀ ℕ} (hM : ∀ g : ZMod p, Finsupp.equivMapDomain (rot2 g) M = M) :
    M = expK (circExp p (fun d => M (finZ.symm 0, finZ.symm d))) := by
  ext ⟨i, j⟩
  have h := congrArg (fun N => N (rot2 (-finZ i) (i, j))) (hM (-finZ i))
  simp only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at h
  rw [h, expK_circExp_apply]
  simp [rot2, finZ_symm_add, sub_eq_add_neg]

lemma circ_fixed (m : ZMod p → ℕ) (g : ZMod p) :
    Finsupp.equivMapDomain (rot2 g) (expK (circExp p m)) = expK (circExp p m) := by
  ext ⟨i, j⟩
  rw [Finsupp.equivMapDomain_apply, expK_circExp_apply]
  show expK (circExp p m) ((rotFin g).symm i, (rotFin g).symm j) = _
  rw [expK_circExp_apply, finZ_rotFin_symm, finZ_rotFin_symm, expK_circExp_apply]
  ring_nf

/-- Summing a function of `j - i` over `j`. -/
lemma prod_sub_const {M : Type*} [CommMonoid M] (f : ZMod p → M) (i : Fin p) :
    ∏ j : Fin p, f (finZ j - finZ i) = ∏ d, f d :=
  Equiv.prod_comp ((finZ.trans (Equiv.addRight (-finZ i)))) f |>.trans rfl |> fun h => by
    rw [← h]; refine prod_congr rfl fun j _ => ?_; simp [sub_eq_add_neg]

lemma sum_sub_const {M : Type*} [AddCommMonoid M] (f : ZMod p → M) (i : Fin p) :
    ∑ j : Fin p, f (finZ j - finZ i) = ∑ d, f d := by
  rw [← Equiv.sum_comp ((finZ.trans (Equiv.addRight (-finZ i)))) f]
  refine sum_congr rfl fun j _ => ?_; simp [sub_eq_add_neg]

lemma circMon_circ (m : ZMod p → ℕ) : circMon (expK (circExp p m)) = (∏ d, X d ^ m d) ^ p := by
  rw [circMon, Fintype.prod_prod_type]
  simp only [expK_circExp_apply]
  rw [Finset.prod_congr rfl fun i _ => prod_sub_const (fun d => (X d : CRing p) ^ m d) i, prod_const, card_univ,
    Fintype.card_fin]

lemma degree_circ (m : ZMod p → ℕ) : (expK (circExp p m)).degree = p * ∑ d, m d := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
  simp only [expK_circExp_apply]
  rw [Finset.sum_congr rfl fun i _ => sum_sub_const m i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Frobenius roots on circulants.** If `p^3 ∣ F`, `F` is a form of degree `p^2` and invariant under the simultaneous
rotation of rows and columns, then `(F/p^3)(circ c) ≡ (frobRoot F)^p (mod p)`. -/
theorem frobRoot_pow (F : KRing p) (hdvd : CoeffDvd ((p : ℤ) ^ 3) F) (hhom : F.IsHomogeneous (p ^ 2))
    (hrot : ∀ g : ZMod p, rename (rot2 g) F = F) :
    ∃ F' : MvPolynomial (ZMod p) ℤ, circSubst p F = C ((p : ℤ) ^ 3) * F' ∧
      F'.map (Int.castRingHom (ZMod p)) = frobRoot p F ^ p := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨G, hG⟩ := (C_dvd_iff_dvd_coeff _ F).2 hdvd
  have hp3 : ((p : ℤ) ^ 3) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  refine ⟨circSubst p G, by rw [hG, map_mul, circSubst, aeval_C]; rfl, ?_⟩
  have hGc : ∀ M, F.coeff M / (p : ℤ) ^ 3 = G.coeff M := fun M => by
    rw [hG, coeff_C_mul, Int.mul_ediv_cancel_left _ hp3]
  have hGrot : ∀ g, rename (rot2 g) G = G := fun g => by
    have h := hrot g
    rw [hG, map_mul, rename_C] at h
    exact mul_left_cancel₀ (C_ne_zero.2 hp3) h
  have hGcoeff : ∀ g M, G.coeff (Finsupp.equivMapDomain (rot2 g) M) = G.coeff M := fun g M => by
    have := coeff_rename_mapDomain (rot2 g) (rot2 g).injective G M
    rw [hGrot g] at this
    rw [Finsupp.equivMapDomain_eq_mapDomain, this]
  have hGhom : ∀ M, G.coeff M ≠ 0 → M.degree = p ^ 2 := fun M hM => by
    by_contra h
    apply hM
    have := hhom.coeff_eq_zero h
    rw [hG, coeff_C_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hp3
  have hS : ∀ (g : ZMod p) M, M ∈ G.support → Finsupp.equivMapDomain (rot2 g) M ∈ G.support := by
    intro g M hM
    rw [mem_support_iff] at hM ⊢
    rwa [hGcoeff]
  rw [circSubst_map_eq_sum, sum_rot_fixed G.support hS _ (fun g M => by rw [hGcoeff, circMon_rot])]
  have hR : frobRoot p F ^ p = ∑ m ∈ circExps p,
      C (((G.coeff (expK (circExp p m)) : ℤ) : ZMod p)) * (∏ d, X d ^ m d) ^ p := by
    rw [frobRoot, sum_pow_char]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow, ← map_pow, ZMod.pow_card, hGc, monomial_eq, C_1, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [hR]
  refine sum_bij_ne_zero (fun M _ _ => fun d => M (finZ.symm 0, finZ.symm d)) ?_ ?_ ?_ ?_
  · intro M hM _
    rw [mem_filter, mem_support_iff] at hM
    rw [mem_circExps_iff]
    have h1 := hGhom M hM.1
    rw [eq_circ_of_fixed hM.2, degree_circ, sq] at h1
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  · intro M1 hM1 _ M2 hM2 _ h
    rw [mem_filter] at hM1 hM2
    rw [eq_circ_of_fixed hM1.2, eq_circ_of_fixed hM2.2]
    rw [h]
  · intro m hm hne
    refine ⟨expK (circExp p m), ?_, ?_, ?_⟩
    · rw [mem_filter, mem_support_iff]
      refine ⟨fun h => hne (by rw [h]; simp), fun g => circ_fixed m g⟩
    · rw [circMon_circ]; exact hne
    · funext d; rw [expK_circExp_apply]; simp
  · intro M hM _
    rw [mem_filter] at hM
    conv_lhs => rw [eq_circ_of_fixed hM.2]
    rw [circMon_circ]

/-! ### Circulant matrices over `𝔽_p[c]` -/

/-- The circulant matrix of an element of the group ring: `circ(x)_{ij} = x_{j-i}`. -/
noncomputable def circMat {R : Type*} [CommRing R] (x : AddMonoidAlgebra R (ZMod p)) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j => x.coeff (finZ j - finZ i)

lemma circMat_mul {R : Type*} [CommRing R] (x y : AddMonoidAlgebra R (ZMod p)) :
    circMat (x * y) = circMat x * circMat y := by
  ext i j
  rw [circMat, of_apply, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
    mul_apply]
  simp only [circMat, of_apply]
  rw [← sum_sub_const (fun h => x.coeff h * y.coeff (-h + (finZ j - finZ i))) i]
  refine sum_congr rfl fun k _ => ?_
  congr 2; ring

lemma circMat_single_zero {R : Type*} [CommRing R] (r : R) :
    circMat (AddMonoidAlgebra.single (0 : ZMod p) r) = r • (1 : Matrix (Fin p) (Fin p) R) := by
  ext i j
  simp only [circMat, of_apply, AddMonoidAlgebra.coeff_single, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · have : finZ j - finZ i ≠ 0 := sub_ne_zero.2 (fun h' => h (finZ.injective h'.symm))
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm this), ite_eq_right h, mul_zero]

/-- Frobenius in `𝔽_p[c][C_p]`: `c^p = ω(c)^p`. -/
lemma cGen_pow_p : cGen p ^ p = AddMonoidAlgebra.single 0 (omegaPoly p ^ p) := by
  have hinj : Function.Injective (algebraMap (CRing p) (CGroupRing p)) := by
    intro a b h
    have := congrArg (fun f : CGroupRing p => f.coeff 0) h
    simpa [AddMonoidAlgebra.coe_algebraMap] using this
  have : CharP (CGroupRing p) p := charP_of_injective_algebraMap' (CRing p) p
  rw [cGen, sum_pow_char, omegaPoly, sum_pow_char, show AddMonoidAlgebra.single (0 : ZMod p) (∑ d, X d ^ p) =
    AddMonoidAlgebra.singleAddHom (0 : ZMod p) (∑ d, (X d : CRing p) ^ p) from rfl, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [AddMonoidAlgebra.singleAddHom_apply, AddMonoidAlgebra.single_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma circMat_one {R : Type*} [CommRing R] : circMat (1 : AddMonoidAlgebra R (ZMod p)) = 1 := by
  rw [AddMonoidAlgebra.one_def, circMat_single_zero, one_smul]

lemma circMat_pow {R : Type*} [CommRing R] (x : AddMonoidAlgebra R (ZMod p)) (n : ℕ) :
    circMat (x ^ n) = circMat x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, circMat_one]
  | succ n ih => rw [pow_succ, pow_succ, circMat_mul, ih]

lemma cGen_coeff (d : ZMod p) : (cGen p).coeff d = X d := by
  rw [cGen, AddMonoidAlgebra.coeff_sum]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma omegaPoly_ne_zero : omegaPoly p ≠ 0 := by
  intro h
  have := congrArg (eval fun d : ZMod p => if d = 0 then (1 : ZMod p) else 0) h
  simp [omegaPoly] at this

/-- `det(circ c) = ω(c)^p` over `𝔽_p[c]`. -/
lemma det_circMat_cGen : (circMat (cGen p)).det = omegaPoly p ^ p := by
  have hp := (Fact.out : p.Prime)
  apply frobenius_inj (CRing p) p
  simp only [frobenius_def]
  rw [← det_pow, ← circMat_pow, cGen_pow_p, circMat_single_zero, det_smul, det_one, mul_one, Fintype.card_fin]

/-- `adj(circ c) = circ(c^{p-1})` over `𝔽_p[c]`. -/
lemma adjugate_circMat_cGen : (circMat (cGen p)).adjugate = circMat (cGen p ^ (p - 1)) := by
  have hp := (Fact.out : p.Prime)
  set Cc := circMat (cGen p)
  have h1 : circMat (cGen p ^ (p - 1)) * Cc = omegaPoly p ^ p • (1 : Matrix (Fin p) (Fin p) (CRing p)) := by
    rw [← circMat_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le, cGen_pow_p, circMat_single_zero]
  have h2 : Cc * Cc.adjugate = omegaPoly p ^ p • (1 : Matrix (Fin p) (Fin p) (CRing p)) := by
    rw [mul_adjugate, det_circMat_cGen]
  have h3 : omegaPoly p ^ p • Cc.adjugate = omegaPoly p ^ p • circMat (cGen p ^ (p - 1)) := by
    calc omegaPoly p ^ p • Cc.adjugate = (circMat (cGen p ^ (p - 1)) * Cc) * Cc.adjugate := by
          rw [h1, Matrix.smul_mul, Matrix.one_mul]
      _ = circMat (cGen p ^ (p - 1)) * (Cc * Cc.adjugate) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (pow_ne_zero _ omegaPoly_ne_zero) this

/-- Reducing a substitution modulo `p`. -/
lemma map_aeval_int {σ τ : Type*} (f : σ → MvPolynomial τ ℤ) (q : MvPolynomial σ ℤ) :
    (aeval f q).map (Int.castRingHom (ZMod p)) =
      aeval (fun i => (f i).map (Int.castRingHom (ZMod p))) (q.map (Int.castRingHom (ZMod p))) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, hf, aeval_X, map_X]

end FrobRoot

/-- `(A/p^3)(circ c) ≡ h(c)^p (mod p)`. -/
theorem frobenius_root_A (hp5 : 5 ≤ p) :
    ∃ F : MvPolynomial (ZMod p) ℤ, circSubst p (srcA p) = C ((p : ℤ) ^ 3) * F ∧
      F.map (Int.castRingHom (ZMod p)) = hForm p ^ p :=
  frobRoot_pow _ (srcA_coeffDvd Fact.out hp5) srcA_isHomogeneous (fun g => srcA_perm (rotFin g) (rotFin g))

/-- `(Ξ/p^3)(circ c) ≡ q(c)^p (mod p)`. -/
theorem frobenius_root_Xi (hp5 : 5 ≤ p) :
    ∃ F : MvPolynomial (ZMod p) ℤ, circSubst p (Xi p) = C ((p : ℤ) ^ 3) * F ∧
      F.map (Int.castRingHom (ZMod p)) = qForm p ^ p :=
  frobRoot_pow _ (Xi_coeffDvd Fact.out hp5) Xi_isHomogeneous (fun g => by
    rw [Xi, map_sub]
    exact congrArg₂ _ (srcA_perm (rotFin g) (rotFin g)) (srcB_perm (rotFin g) (rotFin g)))

/-- **Equation (4.3).** `q(c) = h(c) - ω(c)^{2p} h(c⁻¹)`, in the form
`ω^{p^2-2p} q(c) = ω^{p^2-2p} h(c) - h(c^{p-1})`. -/
theorem q_eq_h (hp5 : 5 ≤ p) :
    omegaPoly p ^ (p ^ 2 - 2 * p) * qForm p =
      omegaPoly p ^ (p ^ 2 - 2 * p) * hForm p - substPowPred p (hForm p) := by
  have hp := (Fact.out : p.Prime)
  set K := Matrix.mvPolynomialX (Fin p) (Fin p) ℤ
  set ψ := circSubst p
  set π : MvPolynomial (ZMod p) ℤ →+* CRing p := MvPolynomial.map (Int.castRingHom (ZMod p))
  have hp3 : ((p : ℤ) ^ 3) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hC3 : (C ((p : ℤ) ^ 3) : MvPolynomial (ZMod p) ℤ) ≠ 0 := C_ne_zero.2 hp3
  obtain ⟨A', hA'⟩ := (C_dvd_iff_dvd_coeff _ (srcA p)).2 (srcA_coeffDvd hp hp5)
  obtain ⟨B', hB'⟩ := (C_dvd_iff_dvd_coeff _ (srcB p)).2 (srcB_coeffDvd hp hp5)
  obtain ⟨FA, hFA, hFAh⟩ := frobenius_root_A hp5
  obtain ⟨FX, hFX, hFXq⟩ := frobenius_root_Xi hp5
  have hψC : ∀ a : ℤ, ψ (C a) = C a := fun a => by simp [ψ, circSubst]
  -- the reductions of `A'` and `B'` on circulants
  have hFA' : FA = ψ A' := by
    apply mul_left_cancel₀ hC3
    rw [← hFA, hA', map_mul, hψC]
  have hFX' : FX = ψ A' - ψ B' := by
    apply mul_left_cancel₀ hC3
    rw [← hFX, Xi, hA', hB', ← mul_sub, map_mul, hψC, map_sub]
  have hπA : π (ψ A') = hForm p ^ p := by rw [← hFA']; exact hFAh
  have hπB : π (ψ B') = hForm p ^ p - qForm p ^ p := by
    rw [← hπA, ← hFXq, hFX', map_sub, sub_sub_cancel]
  -- the circulant matrix over `ℤ[c]`
  have hKψ : K.map ψ = Matrix.of fun i j => (X (finZ j - finZ i) : MvPolynomial (ZMod p) ℤ) := by
    refine Matrix.ext fun i j => ?_
    simp [K, ψ, circSubst]; rfl
  have hCzπ : (Matrix.of fun i j => (X (finZ j - finZ i) : MvPolynomial (ZMod p) ℤ)).map π = circMat (cGen p) := by
    refine Matrix.ext fun i j => ?_
    simp [π, circMat, cGen_coeff]
  set Cz : Matrix (Fin p) (Fin p) (MvPolynomial (ZMod p) ℤ) := Matrix.of fun i j => X (finZ j - finZ i)
  -- equation (4.2) on circulants, divided by `p^3`
  have hdetψ : ψ K.det = Cz.det := by rw [AlgHom.map_det]; exact congrArg Matrix.det hKψ
  have hadjψ : ∀ ij : Fin p × Fin p, ψ (K.adjugate ij.1 ij.2) = Cz.adjugate ij.1 ij.2 := by
    intro ij
    have := congrFun (congrFun (RingHom.map_adjugate ψ.toRingHom K) ij.1) ij.2
    simp only [RingHom.mapMatrix_apply, map_apply] at this
    rw [show Cz = K.map ψ from hKψ.symm]
    exact this
  set c3 : ℤ := (p : ℤ) ^ 3 with hc3
  clear_value c3
  have E0 : K.det ^ (p ^ 2) * (C c3 * B') =
      K.det ^ (2 * p) * (C c3 * aeval (fun ij => K.adjugate ij.1 ij.2) A') := by
    have := det_pow_mul_srcB (p := p)
    rw [hA', hB', map_mul, aeval_C, MvPolynomial.algebraMap_eq] at this
    exact this
  have E1 : Cz.det ^ (p ^ 2) * (C c3 * ψ B') =
      Cz.det ^ (2 * p) * (C c3 * aeval (fun ij => Cz.adjugate ij.1 ij.2) A') := by
    have := congrArg ψ E0
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hdetψ, hψC, ← AlgHom.comp_apply, comp_aeval] at this
    simp only [hadjψ] at this
    exact this
  have E2 : Cz.det ^ (p ^ 2) * ψ B' = Cz.det ^ (2 * p) * aeval (fun ij => Cz.adjugate ij.1 ij.2) A' := by
    apply mul_left_cancel₀ hC3
    linear_combination E1
  -- reduction modulo `p`
  have hπdet : π Cz.det = omegaPoly p ^ p := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hCzπ, det_circMat_cGen]
  have hπadj : π (aeval (fun ij => Cz.adjugate ij.1 ij.2) A') = substPowPred p (hForm p ^ p) := by
    rw [← hπA]
    show MvPolynomial.map (Int.castRingHom (ZMod p)) (aeval (fun ij => Cz.adjugate ij.1 ij.2) A') =
      substPowPred p (MvPolynomial.map (Int.castRingHom (ZMod p)) (circSubst p A'))
    rw [circSubst, map_aeval_int, map_aeval_int, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f (MvPolynomial.map (Int.castRingHom (ZMod p)) A')) (funext fun ij => ?_)
    have := congrFun (congrFun (RingHom.map_adjugate π Cz) ij.1) ij.2
    simp only [RingHom.mapMatrix_apply, map_apply] at this
    show π (Cz.adjugate ij.1 ij.2) = _
    rw [this, hCzπ, adjugate_circMat_cGen]
    simp [substPowPred, circMat]
    rfl
  have E3 := congrArg π E2
  rw [map_mul, map_mul, map_pow, map_pow, hπdet, hπB, hπadj, map_pow] at E3
  have e1 : (omegaPoly p ^ p) ^ (p ^ 2) = (omegaPoly p ^ (p ^ 2)) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
  have e2 : (omegaPoly p ^ p) ^ (2 * p) = (omegaPoly p ^ (2 * p)) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [e1, e2, ← sub_pow_char, ← mul_pow, ← mul_pow] at E3
  have E4 := frobenius_inj (CRing p) p (by simpa only [frobenius_def] using E3)
  have hsplit : omegaPoly p ^ (p ^ 2) = omegaPoly p ^ (2 * p) * omegaPoly p ^ (p ^ 2 - 2 * p) := by
    rw [← pow_add]
    congr 1
    have : 2 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p hp.two_le
    omega
  rw [hsplit] at E4
  apply mul_left_cancel₀ (pow_ne_zero (2 * p) (omegaPoly_ne_zero (p := p)))
  linear_combination (-1 : CRing p) * E4


end AlonTarsiTwoP
