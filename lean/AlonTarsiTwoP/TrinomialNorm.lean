/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.GroupDeterminant
import AlonTarsiTwoP.PureRecursion
import AlonTarsiTwoP.TableSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The zero-sum partitions via the trinomial group determinant (Proposition 3.8, second part)

For block sizes `k = (k_1, k_2)` with `k_3 = p - k_1 - k_2` (all positive) let `v_k` and `u_k` be the two values of
the affine count `N_k` of Lemma 3.4 (`Ncount`), on and off the line `𝔽_p (k_1, k_2)`.

* `tri_coeff` : the coefficient of `x^{k_3} y^{k_1} z^{k_2}` in the group determinant of `x + yX + zX^g`,
  `g = -k_1/k_2`, is `p (v_k - u_k)`. The proof diagonalises the circulant matrix over `ℂ`
  (`det_circulant_eq_prod`, the Fourier matrix with the standard character `ZMod.stdAddChar`).
* `two_u_eq` : Lemma 3.6 modulo `p^3` at the monomial `x^{k_3 + p} y^{k_1} z^{k_2}` gives
  `2 u_k ≡ ∑ 1/(α! β!) (mod p)`, the sum over the pairs of exponent vectors `α + β = (k_3 + p, k_1, k_2)` with
  `|α| = |β| = p` and nonzero grade `α_1 + g α_2`.
* `two_Yz_eq_neg_tableNZ` : with Wilson's theorem, `2 ∑_k w_k u_k ≡ -∑_A W(A) [Δ(A) ≢ 0] (mod p)`, the sum over the
  `2 × 2` tables of Lemma 3.9 with entry sum `s < p` (`tableNZ`).
* `two_Yz_eq` (**Proposition 3.8**, group determinant step): `2 ∑_k w_k u_k ≡ V_p - U_p (mod p)`, with
  `V_p - U_p = -∑_A W(A) [Δ(A) ≢ 0]` (`Vsum_sub_Usum`, module `TableSum`).

The paper identifies the trinomial coefficient through `det circ(y) = ∏_k f(ζ^k)`; here this is proved with the
Fourier matrix `(ψ(i b))` of the standard additive character: `circ(y) V = V diag(f(ψ(-b)))` and `V W = p I`.
-/

namespace AlonTarsiTwoP

open Finset Matrix
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

lemma addChar_sum {A M : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M) {ι : Type*}
    (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma coeff_xyz' {R : Type*} [CommSemiring R] (i j l : ℕ) (k : Fin 3 → ℕ) :
    ((MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 2 ^ l : MvPolynomial (Fin 3) R)).coeff
        (Finsupp.equivFunOnFinite.symm k) = if i = k 0 ∧ j = k 1 ∧ l = k 2 then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul, MvPolynomial.coeff_monomial]
  congr 1
  apply propext
  constructor
  · intro h
    have e := fun t => DFunLike.congr_fun h t
    refine ⟨?_, ?_, ?_⟩
    · simpa using e 0
    · simpa using e 1
    · simpa using e 2
  · rintro ⟨h0, h1, h2⟩
    ext t
    fin_cases t <;> simp [h0, h1, h2]

open InvAux in
/-- The block product: the product over `b` of the chosen terms is a character value times a monomial. -/
lemma prod_part_eq (g : ZMod p) (part : ZMod p → Fin 3) :
    ∏ b : ZMod p, (![MvPolynomial.C (ZMod.stdAddChar (-b)) * MvPolynomial.X 1,
        MvPolynomial.C (ZMod.stdAddChar (-(g * b))) * MvPolynomial.X 2, MvPolynomial.X 0] (part b) :
          MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.C (ZMod.stdAddChar (-(ss part 0 + g * ss part 1))) *
        (MvPolynomial.X 0 ^ kk part 2 * MvPolynomial.X 1 ^ kk part 0 * MvPolynomial.X 2 ^ kk part 1) := by
  rw [← Finset.prod_fiberwise univ part, Fin.prod_univ_three]
  have h0 : ∏ b ∈ univ.filter (fun b => part b = 0), (![MvPolynomial.C (ZMod.stdAddChar (-b)) * MvPolynomial.X 1,
        MvPolynomial.C (ZMod.stdAddChar (-(g * b))) * MvPolynomial.X 2, MvPolynomial.X 0] (part b) :
          MvPolynomial (Fin 3) ℂ) = MvPolynomial.C (ZMod.stdAddChar (-ss part 0)) * MvPolynomial.X 1 ^ kk part 0 := by
    rw [prod_congr rfl (g := fun b => MvPolynomial.C (ZMod.stdAddChar (-b)) * MvPolynomial.X 1)
      (fun b hb => by rw [(mem_filter.1 hb).2]; rfl), prod_mul_distrib, prod_const, ← map_prod,
      ← addChar_sum, sum_neg_distrib]
    rfl
  have h1 : ∏ b ∈ univ.filter (fun b => part b = 1), (![MvPolynomial.C (ZMod.stdAddChar (-b)) * MvPolynomial.X 1,
        MvPolynomial.C (ZMod.stdAddChar (-(g * b))) * MvPolynomial.X 2, MvPolynomial.X 0] (part b) :
          MvPolynomial (Fin 3) ℂ) = MvPolynomial.C (ZMod.stdAddChar (-(g * ss part 1))) * MvPolynomial.X 2 ^ kk part 1 := by
    rw [prod_congr rfl (g := fun b => MvPolynomial.C (ZMod.stdAddChar (-(g * b))) * MvPolynomial.X 2)
      (fun b hb => by rw [(mem_filter.1 hb).2]; rfl), prod_mul_distrib, prod_const, ← map_prod,
      ← addChar_sum, sum_neg_distrib, ← mul_sum]
    rfl
  have h2 : ∏ b ∈ univ.filter (fun b => part b = 2), (![MvPolynomial.C (ZMod.stdAddChar (-b)) * MvPolynomial.X 1,
        MvPolynomial.C (ZMod.stdAddChar (-(g * b))) * MvPolynomial.X 2, MvPolynomial.X 0] (part b) :
          MvPolynomial (Fin 3) ℂ) = MvPolynomial.X 0 ^ kk part 2 := by
    rw [prod_congr rfl (g := fun _ => MvPolynomial.X 0) (fun b hb => by rw [(mem_filter.1 hb).2]; rfl), prod_const]
    rfl
  rw [h0, h1, h2, neg_add, AddChar.map_add_eq_mul, map_mul]
  ring


theorem det_circulant_eq_prod {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℂ R]
    (v : ZMod p → R) :
    (circulant v).det = ∏ b : ZMod p, ∑ d : ZMod p, v d * algebraMap ℂ R (ZMod.stdAddChar (-(d * b))) := by
  set ψ : ZMod p → R := fun x => algebraMap ℂ R (ZMod.stdAddChar x) with hψ
  have hψadd : ∀ x y, ψ (x + y) = ψ x * ψ y := by
    intro x y; simp only [hψ, AddChar.map_add_eq_mul, map_mul]
  set V : Matrix (ZMod p) (ZMod p) R := Matrix.of fun i b => ψ (i * b) with hV
  set W : Matrix (ZMod p) (ZMod p) R := Matrix.of fun b j => ψ (-(b * j)) with hW
  set lam : ZMod p → R := fun b => ∑ d, v d * ψ (-(d * b)) with hlam
  have h1 : circulant v * V = V * diagonal lam := by
    ext i b
    rw [mul_apply, mul_diagonal]
    simp only [circulant_apply, hV, of_apply, hlam, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft i) _ _ (fun j => ?_)
    simp only [Equiv.subLeft_apply]
    rw [mul_comm (ψ (i * b)), mul_assoc, ← hψadd]
    congr 2
    ring
  have horth : ∀ t : ZMod p, ∑ b : ZMod p, ψ (t * b) = if t = 0 then (p : R) else 0 := by
    intro t
    have hsum : ∑ b : ZMod p, ψ (t * b) = algebraMap ℂ R (∑ b : ZMod p, ZMod.stdAddChar (t * b)) := by
      rw [map_sum]
    rw [hsum]
    split_ifs with ht
    · subst ht; simp
    · have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ht)
      simp only [AddChar.mulShift_apply] at h
      rw [h, map_zero]
  have h2 : V * W = (p : R) • (1 : Matrix (ZMod p) (ZMod p) R) := by
    ext i j
    rw [mul_apply]
    simp only [hV, hW, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have : ∀ b, ψ (i * b) * ψ (-(b * j)) = ψ ((i - j) * b) := by
      intro b; rw [← hψadd]; congr 1; ring
    simp only [this, horth, sub_eq_zero]
  have hdet : (circulant v).det * ((p : R) ^ p) = (diagonal lam).det * ((p : R) ^ p) := by
    have hVW : V.det * W.det = (p : R) ^ p := by
      rw [← det_mul, h2, det_smul, det_one, mul_one, ZMod.card]
    calc (circulant v).det * (p : R) ^ p = (circulant v * V).det * W.det := by
          rw [det_mul, mul_assoc, hVW]
      _ = (V * diagonal lam).det * W.det := by rw [h1]
      _ = (diagonal lam).det * (p : R) ^ p := by rw [det_mul, mul_comm V.det, mul_assoc, hVW]
  have hp0 : ((p : R) ^ p) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← det_diagonal]
  exact mul_right_cancel₀ hp0 hdet


open InvAux in
/-- The coefficient of the trinomial group determinant, computed with the eigenvalues over `ℂ`:
`[x^{k_3} y^{k_1} z^{k_2}] det circ(x + yX + zX^g) = p (v_k - u_k)` for `g = -k_1/k_2`. -/
lemma tri_coeff_complex {k : ℕ × ℕ} (hk : k ∈ Kset p) :
    (((trinomialSubst (-(k.1 : ZMod p) / (k.2 : ZMod p)) (groupDet p)).coeff
        (Finsupp.equivFunOnFinite.symm ![p - k.1 - k.2, k.1, k.2]) : ℤ) : ℂ) =
      (p : ℂ) * ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℂ) - Ncount k ((1, 0) : ZMod p × ZMod p)) := by
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  set g : ZMod p := -(k.1 : ZMod p) / (k.2 : ZMod p) with hgdef
  have hk12 : ((k.1 + k.2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by omega) (by omega)
  have hg0 : g ≠ 0 := div_ne_zero (neg_ne_zero.2 hk1) hk2
  have hg1 : g ≠ 1 := by
    intro h
    rw [hgdef, div_eq_one_iff_eq hk2] at h
    apply hk12
    push_cast
    linear_combination -h
  have hgk : (k.1 : ZMod p) + g * (k.2 : ZMod p) = 0 := by
    rw [hgdef]; field_simp; ring
  -- the map to complex coefficients
  set F : MvPolynomial (ZMod p) ℤ →+* MvPolynomial (Fin 3) ℂ :=
    (MvPolynomial.map (Int.castRingHom ℂ)).comp (trinomialSubst (p := p) g).toRingHom with hF
  have hFX : ∀ d : ZMod p, F (MvPolynomial.X d) =
      (if d = 0 then MvPolynomial.X 0 else 0) + (if d = 1 then MvPolynomial.X 1 else 0) +
        (if d = g then MvPolynomial.X 2 else 0) := by
    intro d
    simp only [hF, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      trinomialSubst, MvPolynomial.aeval_X]
    by_cases h0 : d = 0
    · subst h0; simp [Ne.symm hg0]
    · by_cases h1 : d = 1
      · subst h1; simp [Ne.symm hg1]
      · by_cases hg : d = g
        · subst hg; simp [hg0, hg1]
        · simp [h0, h1, hg]
  have hcoeff : (((trinomialSubst g (groupDet p)).coeff
        (Finsupp.equivFunOnFinite.symm ![p - k.1 - k.2, k.1, k.2]) : ℤ) : ℂ) =
      (F (groupDet p)).coeff (Finsupp.equivFunOnFinite.symm ![p - k.1 - k.2, k.1, k.2]) := by
    rw [hF, RingHom.comp_apply, MvPolynomial.coeff_map]
    rfl
  rw [hcoeff, groupDet, RingHom.map_det, RingHom.mapMatrix_apply, map_circulant, det_circulant_eq_prod]
  -- the eigenvalues
  have heig : ∀ b : ZMod p, ∑ d : ZMod p, F (MvPolynomial.X d) *
      algebraMap ℂ (MvPolynomial (Fin 3) ℂ) (ZMod.stdAddChar (-(d * b))) =
      ∑ j : Fin 3, (![MvPolynomial.C (ZMod.stdAddChar (-b)) * MvPolynomial.X 1,
        MvPolynomial.C (ZMod.stdAddChar (-(g * b))) * MvPolynomial.X 2, MvPolynomial.X 0] j :
          MvPolynomial (Fin 3) ℂ) := by
    intro b
    simp only [hFX, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      Fin.sum_univ_three, MvPolynomial.algebraMap_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, neg_zero, AddChar.map_zero_eq_one, map_one, mul_one, one_mul]
    ring
  rw [Finset.prod_congr rfl (fun b _ => heig b), Fintype.prod_sum]
  simp only [prod_part_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_xyz']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_ite, mul_one, mul_zero]
  -- the condition on the third block is automatic
  have hcond : ∀ x : ZMod p → Fin 3, (kk x 2 = p - k.1 - k.2 ∧ kk x 0 = k.1 ∧ kk x 1 = k.2) ↔
      (kk x 0 = k.1 ∧ kk x 1 = k.2) := by
    intro x
    have := sum_kk x
    rw [Fin.sum_univ_three] at this
    constructor
    · exact fun h => h.2
    · rintro ⟨h0, h1⟩; exact ⟨by omega, h0, h1⟩
  simp only [hcond]
  rw [← sum_filter]
  -- group by the block sums
  have hfib : ∑ x ∈ univ.filter (fun x : ZMod p → Fin 3 => kk x 0 = k.1 ∧ kk x 1 = k.2),
      ZMod.stdAddChar (-(ss x 0 + g * ss x 1)) =
      ∑ s : ZMod p × ZMod p, (Ncount k s : ℂ) * ZMod.stdAddChar (-(s.1 + g * s.2)) := by
    rw [← Finset.sum_fiberwise (univ.filter (fun x : ZMod p → Fin 3 => kk x 0 = k.1 ∧ kk x 1 = k.2))
      (fun x => (ss x 0, ss x 1))]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_congr rfl (g := fun _ => ZMod.stdAddChar (-(s.1 + g * s.2))), sum_const, nsmul_eq_mul]
    · congr 2
      rw [Ncount, filter_filter]
      congr 1
      ext x
      simp only [phi, Prod.ext_iff]
    · intro x hx
      obtain ⟨-, hs⟩ := mem_filter.1 hx
      rw [← hs]
  rw [hfib]
  set v := Ncount k ((0, 0) : ZMod p × ZMod p)
  set u := Ncount k ((1, 0) : ZMod p × ZMod p)
  have hN : ∀ s : ZMod p × ZMod p, (Ncount k s : ℂ) = u + (if (∃ t : ZMod p, s = (t * k.1, t * k.2))
      then ((v : ℂ) - u) else 0) := by
    intro s
    rw [Ncount_eq hk s]
    split_ifs <;> ring
  have hψ1 : ∑ x : ZMod p, (ZMod.stdAddChar x : ℂ) = 0 := by
    have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p one_ne_zero)
    simpa [AddChar.mulShift_apply] using h
  have hplane : ∑ s : ZMod p × ZMod p, (ZMod.stdAddChar (-(s.1 + g * s.2)) : ℂ) = 0 := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_eq_zero fun s2 _ => ?_
    rw [← hψ1]
    exact Fintype.sum_equiv ((Equiv.addRight (g * s2)).trans (Equiv.neg _)) _ _ (fun x => by simp)
  have hline : ∑ s : ZMod p × ZMod p, (if (∃ t : ZMod p, s = (t * k.1, t * k.2)) then
      (ZMod.stdAddChar (-(s.1 + g * s.2)) : ℂ) else 0) = p := by
    rw [← sum_filter]
    have : univ.filter (fun s : ZMod p × ZMod p => ∃ t : ZMod p, s = (t * k.1, t * k.2)) =
        univ.image (fun t : ZMod p => (t * k.1, t * k.2)) := by
      ext s; simp [eq_comm]
    rw [this, sum_image]
    · have e : ∀ t : ZMod p, (ZMod.stdAddChar (-((t * k.1, t * k.2).1 + g * (t * k.1, t * k.2).2)) : ℂ) = 1 := by
        intro t
        have : (t * k.1, t * k.2).1 + g * (t * k.1, t * k.2).2 = t * ((k.1 : ZMod p) + g * k.2) := by
          simp only; ring
        rw [this, hgk, mul_zero, neg_zero, AddChar.map_zero_eq_one]
      simp only [e, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    · intro t1 _ t2 _ h
      have := congrArg Prod.fst h
      simp only at this
      exact mul_right_cancel₀ hk1 this
  have key : ∑ s : ZMod p × ZMod p, (Ncount k s : ℂ) * ZMod.stdAddChar (-(s.1 + g * s.2)) =
      u * ∑ s : ZMod p × ZMod p, (ZMod.stdAddChar (-(s.1 + g * s.2)) : ℂ) + ((v : ℂ) - u) *
        ∑ s : ZMod p × ZMod p, (if (∃ t : ZMod p, s = (t * k.1, t * k.2)) then
          (ZMod.stdAddChar (-(s.1 + g * s.2)) : ℂ) else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [hN s]
    split_ifs <;> ring
  rw [key, hplane, hline]
  ring

open MvPolynomial in
/-- The grading map `x ↦ x X^0`, `y ↦ y X^1`, `z ↦ z X^g` into the group ring. -/
noncomputable def gradeHom (g : ZMod p) :
    MvPolynomial (Fin 3) ℤ →ₐ[ℤ] AddMonoidAlgebra (MvPolynomial (Fin 3) ℤ) (ZMod p) :=
  aeval fun i => AddMonoidAlgebra.single (![0, 1, g] i) (X i)

/-- The grade of an exponent vector. -/
def grade (g : ZMod p) (α : Fin 3 →₀ ℕ) : ZMod p := (α 1 : ZMod p) + g * α 2

open MvPolynomial in
lemma gradeHom_monomial (g : ZMod p) (α : Fin 3 →₀ ℕ) (c : ℤ) :
    gradeHom g (monomial α c) = AddMonoidAlgebra.single (grade g α) (monomial α c) := by
  rw [gradeHom, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
  rw [show (algebraMap ℤ (AddMonoidAlgebra (MvPolynomial (Fin 3) ℤ) (ZMod p))) c =
    AddMonoidAlgebra.single 0 (C c) from rfl, AddMonoidAlgebra.single_mul_single, zero_add,
    monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]
  congr 1
  · simp only [grade, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_zero, nsmul_eq_mul, mul_one, zero_add]
    ring

open MvPolynomial in
lemma coeff_gradeHom (g : ZMod p) (P : MvPolynomial (Fin 3) ℤ) (e : ZMod p) (α : Fin 3 →₀ ℕ) :
    ((gradeHom g P).coeff e).coeff α = if grade g α = e then P.coeff α else 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [gradeHom_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_monomial]
    by_cases hu : u = α
    · subst hu; split_ifs <;> simp_all
    · split_ifs <;> simp [hu]
  | add P Q hP hQ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_add, hP, hQ, MvPolynomial.coeff_add]
    split_ifs <;> simp


section Count

open InvAux

/-- The total count of Lemma 3.4: `binom(p, k_1) binom(p - k_1, k_2) = p v_k + p (p - 1) u_k`. -/
lemma total_count {k : ℕ × ℕ} (hk : k ∈ Kset p) :
    p.choose k.1 * (p - k.1).choose k.2 =
      p * Ncount k ((0, 0) : ZMod p × ZMod p) + (p * p - p) * Ncount k ((1, 0) : ZMod p × ZMod p) := by
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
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
  have htot : ∑ s : ZMod p × ZMod p, Ncount k s =
      p * Ncount k ((0, 0) : ZMod p × ZMod p) + (p * p - p) * Ncount k ((1, 0) : ZMod p × ZMod p) := by
    rw [sum_congr rfl fun s _ => Ncount_eq hk s, sum_ite, sum_const, sum_const, hline, hcomp, smul_eq_mul,
      smul_eq_mul]
  rw [← htot, sum_Ncount]
  have h := card_maps_fin3 (α := ZMod p) k.1 k.2
  rw [ZMod.card] at h
  rw [← h]
  rfl

/-- The coefficient of the trinomial group determinant is `p (v_k - u_k)`. -/
lemma tri_coeff {k : ℕ × ℕ} (hk : k ∈ Kset p) :
    (trinomialSubst (-(k.1 : ZMod p) / (k.2 : ZMod p)) (groupDet p)).coeff
        (Finsupp.equivFunOnFinite.symm ![p - k.1 - k.2, k.1, k.2]) =
      (p : ℤ) * ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) - Ncount k ((1, 0) : ZMod p × ZMod p)) := by
  have h := tri_coeff_complex hk
  exact_mod_cast h

end Count

open MvPolynomial in
/-- The coefficients of `h_e` under the trinomial substitution: the monomials of `(x + y + z)^p` of grade `e`. -/
lemma trinomialSubst_hCoeff {g : ZMod p} (hg0 : g ≠ 0) (hg1 : g ≠ 1) (e : ZMod p) (α : Fin 3 →₀ ℕ) :
    (trinomialSubst g (hCoeff p e)).coeff α =
      if grade g α = e then ((∑ i, X i : MvPolynomial (Fin 3) ℤ) ^ p).coeff α else 0 := by
  have hF : AddMonoidAlgebra.mapRingHom (ZMod p) (trinomialSubst g).toRingHom (fGen p) =
      gradeHom g (∑ i, X i) := by
    rw [map_sum, Fin.sum_univ_three]
    simp only [gradeHom, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
    rw [AddMonoidAlgebra.coeff_mapRingHom, fGen_coeff]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, trinomialSubst, aeval_X]
    by_cases hd0 : d = 0
    · subst hd0; simp [hg0]
    · by_cases hd1 : d = 1
      · subst hd1; simp [hg1]
      · by_cases hdg : d = g
        · rw [hdg]; simp [hg0, hg1, Ne.symm hg0, Ne.symm hg1]
        · simp [hd0, hd1, hdg, Ne.symm hd0, Ne.symm hd1, Ne.symm hdg]
  rw [hCoeff, show trinomialSubst g ((fGen p ^ p).coeff e) =
      (trinomialSubst g).toRingHom ((fGen p ^ p).coeff e) from rfl, ← AddMonoidAlgebra.coeff_mapRingHom,
    map_pow, hF, ← map_pow, coeff_gradeHom]

open MvPolynomial in
/-- Multiplication by `(x + y + z)^p` modulo `p^3` on polynomials with coefficients divisible by `p^2`: at an
exponent with `y`- and `z`-degree below `p` only `x^p` contributes. -/
lemma coeff_sumX_pow_mul {D : MvPolynomial (Fin 3) ℤ} (hD : CoeffDvd ((p : ℤ) ^ 2) D) (κ : Fin 3 →₀ ℕ)
    (h1 : κ 1 < p) (h2 : κ 2 < p) :
    (p : ℤ) ^ 3 ∣ ((∑ i, X i) ^ p * D).coeff (κ + Finsupp.single 0 p) - D.coeff κ := by
  have hp := (Fact.out : p.Prime)
  -- Frobenius: `(x + y + z)^p = x^p + y^p + z^p + p E`
  obtain ⟨E, hE⟩ : C (p : ℤ) ∣ (∑ i, X i : MvPolynomial (Fin 3) ℤ) ^ p - ∑ i, X i ^ p := by
    rw [C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
      (fun r => by simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r p)]
    rw [map_sub, map_pow, map_sum, map_sum]
    simp only [map_pow, map_X]
    rw [sum_pow_char, sub_self]
  obtain ⟨D', hD'⟩ : C ((p : ℤ) ^ 2) ∣ D := (C_dvd_iff_dvd_coeff _ _).2 hD
  have hsplit : (∑ i, X i : MvPolynomial (Fin 3) ℤ) ^ p * D =
      X 0 ^ p * D + X 1 ^ p * D + X 2 ^ p * D + C ((p : ℤ) ^ 3) * (E * D') := by
    rw [sub_eq_iff_eq_add] at hE
    rw [hE, Fin.sum_univ_three, hD']
    simp only [map_pow]
    ring
  have m0 : (κ + Finsupp.single (0 : Fin 3) p : Fin 3 →₀ ℕ) 0 = κ 0 + p := by simp
  have m1 : (κ + Finsupp.single (0 : Fin 3) p : Fin 3 →₀ ℕ) 1 = κ 1 := by simp
  have m2 : (κ + Finsupp.single (0 : Fin 3) p : Fin 3 →₀ ℕ) 2 = κ 2 := by simp
  rw [hsplit, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, X_pow_eq_monomial,
    X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial_mul', coeff_monomial_mul', coeff_monomial_mul',
    ite_eq_left (by rw [Finsupp.single_le_iff, m0]; omega), ite_eq_right (by rw [Finsupp.single_le_iff, m1]; omega),
    ite_eq_right (by rw [Finsupp.single_le_iff, m2]; omega), add_tsub_cancel_right, coeff_C_mul]
  simp


open MvPolynomial in
lemma trinomialSubst_aSum {g : ZMod p} (hg0 : g ≠ 0) (hg1 : g ≠ 1) :
    trinomialSubst g (aSum p) = ∑ i, X i := by
  have h : ∀ d : ZMod p, trinomialSubst g (X d) =
      (if d = 0 then X 0 else 0) + (if d = 1 then X 1 else 0) + (if d = g then X 2 else 0) := by
    intro d
    simp only [trinomialSubst, aeval_X]
    by_cases h0 : d = 0
    · subst h0; simp [Ne.symm hg0]
    · by_cases h1 : d = 1
      · subst h1; simp [Ne.symm hg1]
      · by_cases hg : d = g
        · subst hg; simp [hg0, hg1]
        · simp [h0, h1, hg]
  rw [aSum, map_sum]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, Fin.sum_univ_three]

lemma coeffDvd_map {σ τ : Type*} (f : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial τ ℤ) {d : ℤ}
    {Q : MvPolynomial σ ℤ} (hQ : CoeffDvd d Q) : CoeffDvd d (f Q) := by
  obtain ⟨r, hr⟩ := (MvPolynomial.C_dvd_iff_dvd_coeff _ _).2 hQ
  intro m
  rw [hr, map_mul, show f (MvPolynomial.C d) = MvPolynomial.C d from f.commutes _, MvPolynomial.coeff_C_mul]
  exact dvd_mul_right _ _

/-- The coefficient `c(α)` of `x^{α_0} y^{α_1} z^{α_2}` in `(x + y + z)^p`. -/
noncomputable def cPow (p : ℕ) (α : Fin 3 →₀ ℕ) : ℤ :=
  ((∑ i, MvPolynomial.X i : MvPolynomial (Fin 3) ℤ) ^ p).coeff α

lemma cPow_mul_factorial (α : Fin 3 →₀ ℕ) (hα : α 0 + α 1 + α 2 = p) :
    cPow p α * ((α 0)! * (α 1)! * (α 2)! : ℕ) = (p ! : ℕ) := by
  rw [cPow, MvPolynomial.coeff_sum_X_pow_of_fintype, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three,
    ite_eq_left hα]
  have h := Nat.multinomial_spec (univ : Finset (Fin 3)) α
  rw [Fin.prod_univ_three, Fin.sum_univ_three, hα] at h
  rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _), ← h]
  push_cast
  ring

lemma cPow_eq_zero (α : Fin 3 →₀ ℕ) (hα : α 0 + α 1 + α 2 ≠ p) : cPow p α = 0 := by
  rw [cPow, MvPolynomial.coeff_sum_X_pow_of_fintype, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three,
    ite_eq_right hα, Nat.cast_zero]

lemma grade_add (g : ZMod p) (α β : Fin 3 →₀ ℕ) : grade g (α + β) = grade g α + grade g β := by
  simp only [grade, Finsupp.add_apply, Nat.cast_add]; ring

/-- A monomial of nonzero grade is not a pure power, so `p` divides its multinomial coefficient. -/
lemma p_dvd_cPow {g : ZMod p} {α : Fin 3 →₀ ℕ} (hα : grade g α ≠ 0) : (p : ℤ) ∣ cPow p α := by
  have hp := (Fact.out : p.Prime)
  by_cases hs : α 0 + α 1 + α 2 = p
  · have hlt : ∀ i, α i < p := by
      intro i
      by_contra hi
      apply hα
      fin_cases i
      · have h1 : α 1 = 0 := by simp at hi; omega
        have h2 : α 2 = 0 := by simp at hi; omega
        simp [grade, h1, h2]
      · have h1 : α 1 = p := by simp at hi; omega
        have h2 : α 2 = 0 := by simp at hi; omega
        simp [grade, h1, h2]
      · have h1 : α 1 = 0 := by simp at hi; omega
        have h2 : α 2 = p := by simp at hi; omega
        simp [grade, h1, h2]
    have h := cPow_mul_factorial α hs
    have hdvd : (p : ℤ) ∣ cPow p α * ((α 0)! * (α 1)! * (α 2)! : ℕ) := by
      rw [h]; exact_mod_cast Nat.dvd_factorial hp.pos le_rfl
    rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd hdvd with h' | h'
    · exact h'
    · exfalso
      have h'' : p ∣ (α 0)! * (α 1)! * (α 2)! := by exact_mod_cast h'
      rcases (Nat.Prime.dvd_mul hp).1 h'' with h3 | h3
      · rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
        · exact absurd ((hp.dvd_factorial).1 h4) (by have := hlt 0; omega)
        · exact absurd ((hp.dvd_factorial).1 h4) (by have := hlt 1; omega)
      · exact absurd ((hp.dvd_factorial).1 h3) (by have := hlt 2; omega)
  · rw [cPow_eq_zero α hs]; exact dvd_zero _


/-- The exponent vector `(k_3, k_1, k_2)`. -/
noncomputable def kvec (p : ℕ) (k : ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![p - k.1 - k.2, k.1, k.2]

/-- The slope `g = -k_1/k_2` of the trinomial `x + yX + zX^g` for the block sizes `k`. -/
def slope (p : ℕ) [Fact p.Prime] (k : ℕ × ℕ) : ZMod p := -(k.1 : ZMod p) / (k.2 : ZMod p)

section TwoU

open InvAux

lemma slope_props {k : ℕ × ℕ} (hk : k ∈ Kset p) :
    slope p k ≠ 0 ∧ slope p k ≠ 1 ∧ grade (slope p k) (kvec p k) = 0 := by
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  have hk12 : ((k.1 + k.2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero (by omega) (by omega)
  refine ⟨div_ne_zero (neg_ne_zero.2 hk1) hk2, ?_, ?_⟩
  · intro h
    rw [slope, div_eq_one_iff_eq hk2] at h
    apply hk12
    push_cast
    linear_combination -h
  · have e1 : (kvec p k) 1 = k.1 := rfl
    have e2 : (kvec p k) 2 = k.2 := rfl
    rw [grade, e1, e2, slope]
    field_simp
    ring

open MvPolynomial in
/-- Lemma 3.6 modulo `p^3` at `x^{k_3 + p} y^{k_1} z^{k_2}`: `2 u_k ≡ ∑_{α + β = T} (c(α)/p) (c(β)/p) (mod p)`,
the sum over the pairs of nonzero grade. -/
lemma two_u_dvd (hp5 : 5 ≤ p) {k : ℕ × ℕ} (hk : k ∈ Kset p) :
    (p : ℤ) ∣ 2 * (Ncount k ((1, 0) : ZMod p × ZMod p) : ℤ) -
      ∑ x ∈ antidiagonal (kvec p k + Finsupp.single 0 p),
        if grade (slope p k) x.1 = 0 then 0 else (cPow p x.1 / p) * (cPow p x.2 / p) := by
  have hp := (Fact.out : p.Prime)
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  obtain ⟨hg0, hg1, hgκ⟩ := slope_props hk
  set g := slope p k with hg
  set κ := kvec p k with hκ
  have hκ0 : κ 0 = p - k.1 - k.2 := rfl
  have hκ1 : κ 1 = k.1 := rfl
  have hκ2 : κ 2 = k.2 := rfl
  set T := κ + Finsupp.single 0 p with hT
  have hgT : grade g T = 0 := by
    rw [hT, grade_add, hgκ]; simp [grade]
  set ts := trinomialSubst (p := p) g
  obtain ⟨h1, h2⟩ := group_determinant (p := p) hp5
  set D := ts (groupDet p) - ts (hCoeff p 0) with hDdef
  have hD : CoeffDvd ((p : ℤ) ^ 2) D := by rw [hDdef, ← map_sub]; exact coeffDvd_map ts h1
  have h3 := coeffDvd_map ts h2 T
  have hexpr : ts (2 * aSum p ^ p * groupDet p - (2 * aSum p ^ p * hCoeff p 0 -
      ∑ e ∈ univ.filter (· ≠ 0), hCoeff p e * hCoeff p (-e))) =
      C (2 : ℤ) * ((∑ i, X i) ^ p * D) + ∑ e ∈ univ.filter (· ≠ (0 : ZMod p)), ts (hCoeff p e) * ts (hCoeff p (-e)) := by
    simp only [map_sub, map_mul, map_pow, map_sum, ts, trinomialSubst_aSum hg0 hg1, map_ofNat, hDdef]
    rw [show (2 : MvPolynomial (Fin 3) ℤ) = C 2 from (map_ofNat C 2).symm]
    ring
  rw [hexpr, MvPolynomial.coeff_add, coeff_C_mul, coeff_sum] at h3
  -- the coefficient of `∑_{e ≠ 0} h_e h_{-e}`
  have hsigma : ∑ e ∈ univ.filter (· ≠ (0 : ZMod p)), (ts (hCoeff p e) * ts (hCoeff p (-e))).coeff T =
      (p : ℤ) ^ 2 * ∑ x ∈ antidiagonal T,
        if grade g x.1 = 0 then 0 else (cPow p x.1 / p) * (cPow p x.2 / p) := by
    simp only [coeff_mul, ts, trinomialSubst_hCoeff hg0 hg1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hx' : x.1 + x.2 = T := mem_antidiagonal.1 hx
    have hgx : grade g x.2 = -grade g x.1 := by
      have := grade_add g x.1 x.2
      rw [hx', hgT] at this
      linear_combination -this
    have hterm : ∀ e : ZMod p, (if grade g x.1 = e then ((∑ i, X i : MvPolynomial (Fin 3) ℤ) ^ p).coeff x.1
        else 0) * (if grade g x.2 = -e then ((∑ i, X i : MvPolynomial (Fin 3) ℤ) ^ p).coeff x.2 else 0) =
        if grade g x.1 = e then cPow p x.1 * cPow p x.2 else 0 := by
      intro e
      simp only [hgx, neg_inj]
      split_ifs <;> simp [cPow]
    rw [sum_congr rfl (fun e _ => hterm e), sum_ite_eq]
    by_cases h0 : grade g x.1 = 0
    · simp [h0]
    · have hm : grade g x.1 ∈ univ.filter (· ≠ (0 : ZMod p)) := by simp [h0]
      rw [ite_eq_left hm, ite_eq_right h0]
      have hd1 := p_dvd_cPow h0
      have hd2 : (p : ℤ) ∣ cPow p x.2 := p_dvd_cPow (by rw [hgx]; exact neg_ne_zero.2 h0)
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      obtain ⟨a, ha⟩ := hd1
      obtain ⟨b, hb⟩ := hd2
      rw [ha, hb, Int.mul_ediv_cancel_left a hp0, Int.mul_ediv_cancel_left b hp0]
      ring
  rw [hsigma] at h3
  -- the shift by `x^p`
  have h4 := coeff_sumX_pow_mul hD κ (by rw [hκ1]; omega) (by rw [hκ2]; omega)
  -- the coefficient at `κ`
  have hGκ : (ts (groupDet p)).coeff κ = (p : ℤ) * ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) -
      Ncount k ((1, 0) : ZMod p × ZMod p)) := tri_coeff hk
  have hhκ : (ts (hCoeff p 0)).coeff κ = cPow p κ := by
    rw [trinomialSubst_hCoeff hg0 hg1, ite_eq_left hgκ]; rfl
  have hcκ : cPow p κ = (p * Ncount k ((0, 0) : ZMod p × ZMod p) +
      (p * p - p) * Ncount k ((1, 0) : ZMod p × ZMod p) : ℕ) := by
    rw [← total_count hk]
    have e1 := cPow_mul_factorial (p := p) κ (by rw [hκ0, hκ1, hκ2]; omega)
    have e2 : p.choose k.1 * (p - k.1).choose k.2 * ((κ 0)! * (κ 1)! * (κ 2)!) = p ! := by
      rw [hκ0, hκ1, hκ2]
      have f1 := Nat.choose_mul_factorial_mul_factorial (show k.2 ≤ p - k.1 by omega)
      have f2 := Nat.choose_mul_factorial_mul_factorial (show k.1 ≤ p by omega)
      calc p.choose k.1 * (p - k.1).choose k.2 * ((p - k.1 - k.2)! * k.1 ! * k.2 !)
          = p.choose k.1 * k.1 ! * ((p - k.1).choose k.2 * k.2 ! * (p - k.1 - k.2)!) := by ring
        _ = p ! := by rw [f1, f2]
    have hne : (((κ 0)! * (κ 1)! * (κ 2)! : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    rw [e1, ← e2]
    push_cast; ring
  have hDκ : D.coeff κ = (p : ℤ) * ((Ncount k ((0, 0) : ZMod p × ZMod p) : ℤ) -
      Ncount k ((1, 0) : ZMod p × ZMod p)) - cPow p κ := by
    rw [hDdef, MvPolynomial.coeff_sub, hGκ, hhκ]
  rw [hDκ, hcκ] at h4
  have hpp : ((p * p - p : ℕ) : ℤ) = (p : ℤ) * p - p := by
    rw [Nat.cast_sub (by nlinarith [hp.two_le])]; push_cast; ring
  push_cast at h4
  rw [hpp] at h4
  -- combine
  have h5 : (p : ℤ) ^ 3 ∣ (p : ℤ) ^ 2 * ((∑ x ∈ antidiagonal T,
      if grade g x.1 = 0 then 0 else (cPow p x.1 / p) * (cPow p x.2 / p)) -
        2 * (Ncount k ((1, 0) : ZMod p × ZMod p) : ℤ)) := by
    have := dvd_sub h3 (dvd_mul_of_dvd_right h4 2)
    convert this using 1
    ring
  rw [pow_succ', mul_comm] at h5
  have h6 := (Int.dvd_of_mul_dvd_mul_left (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) h5)
  rw [← dvd_neg]
  convert h6 using 1
  ring

end TwoU


section TwoUEq

open InvAux

omit [Fact p.Prime] in
lemma factorial3_ne_zero [Fact p.Prime] {a b c : ℕ} (ha : a < p) (hb : b < p) (hc : c < p) :
    ((a ! * b ! * c ! : ℕ) : ZMod p) ≠ 0 := by
  have h : ∀ n, n < p → ((n ! : ℕ) : ZMod p) ≠ 0 := by
    intro n hn
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd ((Fact.out : p.Prime).dvd_factorial.1 h) (by omega)
  push_cast
  exact mul_ne_zero (mul_ne_zero (h a ha) (h b hb)) (h c hc)

/-- Modulo `p`, `c(α)/p ≡ -1/α!` for an exponent vector `α` with `|α| = p` and all entries below `p`. -/
lemma cPow_div_cast (α : Fin 3 →₀ ℕ) (hα : α 0 + α 1 + α 2 = p) (hlt : ∀ i, α i < p) :
    ((cPow p α / p : ℤ) : ZMod p) = -(((α 0)! * (α 1)! * (α 2)! : ℕ) : ZMod p)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have h := cPow_mul_factorial α hα
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdvd : (p : ℤ) ∣ cPow p α := by
    have hpf : (p : ℤ) ∣ (p ! : ℕ) := by exact_mod_cast Nat.dvd_factorial hp.pos le_rfl
    rw [← h] at hpf
    rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd hpf with h' | h'
    · exact h'
    · exfalso
      have h'' : ((((α 0)! * (α 1)! * (α 2)! : ℕ) : ℤ) : ZMod p) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h'
      push_cast at h''
      have := factorial3_ne_zero (p := p) (hlt 0) (hlt 1) (hlt 2)
      push_cast at this
      exact this h''
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, Int.mul_ediv_cancel_left c hp0]
  have hfac : p ! = p * (p - 1)! := (Nat.mul_factorial_pred hp.ne_zero).symm
  rw [hc, hfac] at h
  push_cast at h
  have h2 : c * (((α 0)! * (α 1)! * (α 2)! : ℕ) : ℤ) = ((p - 1)! : ℕ) := by
    apply mul_left_cancel₀ hp0
    push_cast
    linear_combination h
  have h3 := congrArg (Int.cast : ℤ → ZMod p) h2
  push_cast at h3
  rw [ZMod.wilsons_lemma] at h3
  have hne := factorial3_ne_zero (p := p) (hlt 0) (hlt 1) (hlt 2)
  push_cast at hne ⊢
  calc ((c : ℤ) : ZMod p) = c * (((α 0)! * (α 1)! * (α 2)! : ZMod p) * ((α 0)! * (α 1)! * (α 2)! : ZMod p)⁻¹) := by
        rw [mul_inv_cancel₀ hne, mul_one]
    _ = (c * ((α 0)! * (α 1)! * (α 2)! : ZMod p)) * ((α 0)! * (α 1)! * (α 2)! : ZMod p)⁻¹ := by ring
    _ = -((α 0)! * (α 1)! * (α 2)! : ZMod p)⁻¹ := by rw [h3]; ring

/-- `2 u_k ≡ ∑_{l ≤ k_1, r ≤ k_2, l + g r ≢ 0} 1/(α! β!)` with `α = (p - l - r, l, r)`,
`β = (k_3 + l + r, k_1 - l, k_2 - r)`. -/
lemma two_u_eq (hp5 : 5 ≤ p) {k : ℕ × ℕ} (hk : k ∈ Kset p) :
    (2 : ZMod p) * (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p) =
      ∑ l ∈ range (k.1 + 1), ∑ r ∈ range (k.2 + 1),
        if (l : ZMod p) + slope p k * r = 0 then 0 else
          (((p - l - r)! * l ! * r ! : ℕ) : ZMod p)⁻¹ *
            (((p - k.1 - k.2 + l + r)! * (k.1 - l)! * (k.2 - r)! : ℕ) : ZMod p)⁻¹ := by
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  have h := two_u_dvd hp5 hk
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  rw [sub_eq_zero] at h
  rw [h]
  set T := kvec p k + Finsupp.single 0 p with hT
  have hT0 : T 0 = p - k.1 - k.2 + p := by simp [hT, kvec]
  have hT1 : T 1 = k.1 := by simp [hT, kvec]
  have hT2 : T 2 = k.2 := by simp [hT, kvec]
  -- only `|α| = p` contributes
  rw [← sum_filter_of_ne (p := fun x : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) => x.1 0 + x.1 1 + x.1 2 = p)]
  swap
  · intro x _ hx
    by_contra hs
    apply hx
    rw [cPow_eq_zero x.1 hs]
    simp
  rw [← sum_product']
  symm
  have hgκ := (slope_props hk).2.2
  have hκ1 : (kvec p k) 1 = k.1 := rfl
  have hκ2 : (kvec p k) 2 = k.2 := rfl
  rw [grade, hκ1, hκ2] at hgκ
  refine sum_nbij' (fun lr => (Finsupp.equivFunOnFinite.symm ![p - lr.1 - lr.2, lr.1, lr.2],
      Finsupp.equivFunOnFinite.symm ![p - k.1 - k.2 + lr.1 + lr.2, k.1 - lr.1, k.2 - lr.2]))
    (fun x => (x.1 1, x.1 2)) ?_ ?_ ?_ ?_ ?_
  · intro lr hlr
    simp only [mem_product, mem_range] at hlr
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal]
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;> simp [hT0, hT1, hT2] <;> omega
    · simp; omega
  · intro x hx
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
    simp only [mem_product, mem_range]
    have e1 := congrArg (· 1) hx.1
    have e2 := congrArg (· 2) hx.1
    simp only [Finsupp.add_apply, hT1, hT2] at e1 e2
    omega
  · intro lr _
    rfl
  · intro x hx
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
    have e0 := congrArg (· 0) hx.1
    have e1 := congrArg (· 1) hx.1
    have e2 := congrArg (· 2) hx.1
    simp only [Finsupp.add_apply, hT0, hT1, hT2] at e0 e1 e2
    have hs := hx.2
    ext i
    · (fin_cases i <;> simp); omega
    · fin_cases i <;> simp <;> omega
  · intro lr hlr
    simp only [mem_product, mem_range] at hlr
    have hgr : grade (slope p k) (Finsupp.equivFunOnFinite.symm ![p - lr.1 - lr.2, lr.1, lr.2]) =
        (lr.1 : ZMod p) + slope p k * lr.2 := by simp [grade]
    rw [hgr]
    split_ifs with h0
    · rfl
    · have hlr0 : 0 < lr.1 + lr.2 := by
        by_contra hc
        have e1 : lr.1 = 0 := by omega
        have e2 : lr.2 = 0 := by omega
        apply h0; rw [e1, e2]; simp
      have hlr1 : lr.1 + lr.2 < k.1 + k.2 := by
        by_contra hc
        have e1 : lr.1 = k.1 := by omega
        have e2 : lr.2 = k.2 := by omega
        apply h0; rw [e1, e2]; exact hgκ
      rw [cPow_div_cast _ (by simp; omega) (fun i => by fin_cases i <;> simp <;> omega),
        cPow_div_cast _ (by simp; omega) (fun i => by fin_cases i <;> simp <;> omega)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring

end TwoUEq


section Assembly

open InvAux

lemma inv_factorial_reflect {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ p) :
    (((p - n)! : ℕ) : ZMod p)⁻¹ = (-1) ^ n * (((n - 1)! : ℕ) : ZMod p) := by
  have h := factorial_mul_factorial_reflect (p := p) (a := n - 1) (by omega)
  rw [show p - 1 - (n - 1) = p - n by omega, show n - 1 + 1 = n by omega] at h
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_assoc, mul_comm _ ((-1 : ZMod p) ^ n), mul_assoc, mul_comm (((p - n)! : ℕ) : ZMod p), h,
    ← pow_add, ← two_mul, pow_mul]
  simp

/-- Wilson's theorem turns `w_k / (α! β!)` into `-W(A)`. -/
lemma wk_mul_inv_eq {k : ℕ × ℕ} (hk : k ∈ Kset p) {l r : ℕ} (hl : l ≤ k.1) (hr : r ≤ k.2)
    (h0 : 0 < l + r) (h1 : l + r < k.1 + k.2) :
    (PureRec.wk p k : ZMod p) * ((((p - l - r)! * l ! * r ! : ℕ) : ZMod p)⁻¹ *
      (((p - k.1 - k.2 + l + r)! * (k.1 - l)! * (k.2 - r)! : ℕ) : ZMod p)⁻¹) = -tabW p k.1 k.2 l r := by
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  set s := k.1 + k.2 with hs
  have i1 := inv_factorial_reflect (p := p) (n := l + r) h0 (by omega)
  have i2 := inv_factorial_reflect (p := p) (n := s - (l + r)) (by omega) (by omega)
  rw [show p - (s - (l + r)) = p - k.1 - k.2 + l + r by omega] at i2
  rw [show p - (l + r) = p - l - r by omega] at i1
  have hw := factorial_mul_factorial_reflect (p := p) (a := s) (by omega)
  have hsne : ((s ! : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd ((Fact.out : p.Prime).dvd_factorial.1 h) (by omega)
  have hw' : (((p - k.1 - k.2 - 1)! : ℕ) : ZMod p) = (-1) ^ (s + 1) * (((s ! : ℕ) : ZMod p))⁻¹ := by
    rw [show p - k.1 - k.2 - 1 = p - 1 - s by omega]
    field_simp
    linear_combination hw
  have hsign : ((-1 : ZMod p) ^ (s + 1)) * ((-1) ^ (l + r) * (-1) ^ (s - (l + r))) = -1 := by
    rw [← pow_add, show l + r + (s - (l + r)) = s by omega, ← pow_add, show s + 1 + s = 2 * s + 1 by ring,
      pow_succ, pow_mul]
    simp
  simp only [PureRec.wk, tabW, Nat.cast_mul, mul_inv, Int.cast_natCast, Int.cast_mul]
  rw [hw', i1, i2]
  rw [show k.1 + k.2 - l - r - 1 = s - (l + r) - 1 by omega]
  linear_combination (((k.1 - 1)! : ℕ) : ZMod p) * (((k.2 - 1)! : ℕ) : ZMod p) * (((s ! : ℕ) : ZMod p))⁻¹ *
    (((l + r - 1)! : ℕ) : ZMod p) * (((l ! : ℕ) : ZMod p))⁻¹ * (((r ! : ℕ) : ZMod p))⁻¹ *
    (((s - (l + r) - 1)! : ℕ) : ZMod p) * ((((k.1 - l)! : ℕ) : ZMod p))⁻¹ * ((((k.2 - r)! : ℕ) : ZMod p))⁻¹ * hsign

/-- **Proposition 3.8**, the zero-sum partitions: `2 ∑_k w_k u_k ≡ -∑_A W(A) [Δ(A) ≢ 0] (mod p)`. -/
theorem two_Yz_eq_neg_tableNZ (hp5 : 5 ≤ p) : 2 * PureRec.Yz p = -tableNZ p := by
  rw [PureRec.Yz, tableNZ, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' := hk
  simp only [Kset, mem_filter, mem_product, mem_range] at hk'
  obtain ⟨hk1, hk2⟩ := kk_cast_ne_zero hk
  rw [show (2 : ZMod p) * ((PureRec.wk p k : ZMod p) * (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p)) =
    (PureRec.wk p k : ZMod p) * (2 * (Ncount k ((1, 0) : ZMod p × ZMod p) : ZMod p)) by ring,
    two_u_eq hp5 hk, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun r hr => ?_
  simp only [mem_range] at hl hr
  have hiff : (l : ZMod p) + slope p k * r = 0 ↔ ((l * k.2 : ℕ) : ZMod p) = ((r * k.1 : ℕ) : ZMod p) := by
    rw [slope]
    push_cast
    constructor
    · intro h
      field_simp at h
      linear_combination h
    · intro h
      field_simp
      linear_combination h
  by_cases hΔ : ((l * k.2 : ℕ) : ZMod p) = ((r * k.1 : ℕ) : ZMod p)
  · rw [ite_eq_left (hiff.2 hΔ), ite_eq_left hΔ]; simp
  · rw [ite_eq_right (fun h => hΔ (hiff.1 h)), ite_eq_right hΔ]
    have h0 : 0 < l + r := by
      by_contra hc
      have e1 : l = 0 := by omega
      have e2 : r = 0 := by omega
      apply hΔ; rw [e1, e2]; simp
    have h1 : l + r < k.1 + k.2 := by
      by_contra hc
      have e1 : l = k.1 := by omega
      have e2 : r = k.2 := by omega
      apply hΔ; rw [e1, e2]; push_cast; ring
    exact wk_mul_inv_eq hk (by omega) (by omega) h0 h1

/-- **Proposition 3.8**, the zero-sum partitions: `2 ∑_k w_k u_k ≡ V_p - U_p (mod p)`, where `u_k` is the number of
ordered partitions of `𝔽_p` with block sizes `k` and block sums off the line `𝔽_p k` (Lemma 3.4) and
`w_k = (k_1-1)! (k_2-1)! (k_3-1)!`. -/
theorem two_Yz_eq (hp5 : 5 ≤ p) : 2 * PureRec.Yz p = Vsum p - Usum p := by
  rw [two_Yz_eq_neg_tableNZ hp5, Vsum_sub_Usum]

end Assembly

end AlonTarsiTwoP
