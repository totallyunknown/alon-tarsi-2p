/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Words
import AlonTarsiTwoP.CountingLemmas

/-!
# The group determinant congruence (Lemma 3.6)

Let `ℤ[y] = ℤ[y_d : d ∈ 𝔽_p]`, `f = ∑_d y_d X^d` in the group ring `ℤ[y][C_p]` (`fGen`), `a = ∑_d y_d` (`aSum`),
`det circ(y)` the group determinant (`groupDet`, the determinant of the circulant matrix `(y_{i-j})`), and
`f^p = ∑_e h_e X^e` (`hCoeff p e`).

* `group_determinant` (**Lemma 3.6**): for `p ≥ 5`, coefficientwise in `ℤ[y]`,
  `det circ(y) ≡ h_0 (mod p^2)` and `a^p det circ(y) ≡ a^p h_0 - (1/2) ∑_{e ≠ 0} h_e h_{-e} (mod p^3)`; the second
  congruence is stated after multiplication by the unit `2`.
* `group_determinant_trinomial` (**Lemma 3.6**, last statement): for positive `k_1 + k_2 + k_3 = p` and
  `g = -k_2/k_3`, the coefficient of `x^{k_1} y^{k_2} z^{k_3}` in `∏_b (x + y ζ^b + z ζ^{gb})`, the group determinant
  of `x + yX + zX^g`, is `≡ binom(p; k_1, k_2, k_3) (mod p^2)`.

The paper proves the lemma with a `p`-adic logarithm in `ℤ_p[ζ]`. The formalisation uses an elementary route: the
circulant matrices form a ring isomorphic to the group ring (`circG`), so `det circ(y)^p = det circ(f^p)`, and
`circ(f^p) = h_0 I + p circ(η)` with `η_e = h_e / p` for `e ≠ 0` (Frobenius modulo `p`, `redP_hCoeff`). The Leibniz
expansion of `det(h_0 I + p E)` modulo `p^4` keeps only the identity, the transpositions (`2 T_2 = -p ∑_e η_e η_{-e}`)
and the permutations moving three points, whose sum vanishes modulo `p` because the translations act on them without
fixed points (`det_smul_one_add_smul`, `suppSum_three_circulant`). Writing `det circ(y) = h_0 + p δ` and comparing
`p`-th powers (`add_pow_prime_eq`) twice gives both congruences, using that `p` is a prime element of `ℤ[y]` not
dividing `h_0 ≡ a^p`.
-/

namespace AlonTarsiTwoP

open Finset MvPolynomial Matrix
open scoped Nat

variable (p : ℕ) [Fact p.Prime]

/-- The group ring `ℤ[y][C_p]`, with `C_p = ZMod p` written additively. -/
abbrev GroupRingY := AddMonoidAlgebra (MvPolynomial (ZMod p) ℤ) (ZMod p)

/-- `f = ∑_d y_d X^d ∈ ℤ[y][C_p]`. -/
noncomputable def fGen : GroupRingY p := ∑ d : ZMod p, AddMonoidAlgebra.single d (X d)

/-- `a = ∑_d y_d`. -/
noncomputable def aSum : MvPolynomial (ZMod p) ℤ := ∑ d : ZMod p, X d

/-- `h_e`: the coefficient of `X^e` in `f^p`. -/
noncomputable def hCoeff (e : ZMod p) : MvPolynomial (ZMod p) ℤ := (fGen p ^ p).coeff e

/-- The group determinant `det circ(y) = ∏_k f(ζ^k)`: the determinant of the circulant matrix `(y_{i-j})`. -/
noncomputable def groupDet : MvPolynomial (ZMod p) ℤ :=
  (Matrix.circulant fun d : ZMod p => (X d : MvPolynomial (ZMod p) ℤ)).det

variable {p}

/-! ## Expansion of `det(c + tE)` -/

section DetExpansion

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `T_k(E) = ∑_{|supp σ| = k} sgn(σ) ∏_{i ∈ supp σ} E_{σ(i), i}`. -/
def suppSum (E : Matrix n n R) (k : ℕ) : R :=
  ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => σ.support.card = k),
    (Equiv.Perm.sign σ : R) * ∏ i ∈ σ.support, E (σ i) i

/-- The Leibniz term of `c • 1 + t • E` for a matrix `E` with zero diagonal. -/
lemma prod_smul_one_add_smul (c t : R) (E : Matrix n n R) (hE : ∀ i, E i i = 0) (σ : Equiv.Perm n) :
    ∏ i, (c • (1 : Matrix n n R) + t • E) (σ i) i =
      c ^ (Fintype.card n - σ.support.card) * t ^ σ.support.card * ∏ i ∈ σ.support, E (σ i) i := by
  have h : ∀ i, (c • (1 : Matrix n n R) + t • E) (σ i) i = if i ∈ σ.support then t * E (σ i) i else c := by
    intro i
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul, Equiv.Perm.mem_support]
    by_cases hi : σ i = i
    · simp [hi, hE]
    · simp [hi]
  have hc : (univ.filter fun x => x ∉ σ.support).card = Fintype.card n - σ.support.card := by
    rw [← card_compl]; congr 1; ext x; simp
  rw [Fintype.prod_congr _ _ h, prod_ite, filter_mem_eq_inter, univ_inter, prod_mul_distrib, prod_const,
    prod_const, hc]
  ring

/-- `det(c • 1 + t • E) = c^n + t^2 c^{n-2} T_2 + t^3 c^{n-3} T_3 + t^4 z` for a matrix `E` with zero diagonal. -/
lemma det_smul_one_add_smul (c t : R) (E : Matrix n n R) (hE : ∀ i, E i i = 0) :
    ∃ z : R, (c • (1 : Matrix n n R) + t • E).det = c ^ Fintype.card n +
      t ^ 2 * c ^ (Fintype.card n - 2) * suppSum E 2 + t ^ 3 * c ^ (Fintype.card n - 3) * suppSum E 3 +
        t ^ 4 * z := by
  set g : Equiv.Perm n → R := fun σ => c ^ (Fintype.card n - σ.support.card) * t ^ σ.support.card *
    ((Equiv.Perm.sign σ : R) * ∏ i ∈ σ.support, E (σ i) i) with hg
  have hdet : (c • (1 : Matrix n n R) + t • E).det = ∑ σ, g σ := by
    rw [det_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [prod_smul_one_add_smul c t E hE, Units.smul_def, zsmul_eq_mul, hg]
    ring
  have hbig : t ^ 4 ∣ ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => ¬ σ.support.card ≤ 3), g σ := by
    refine dvd_sum fun σ hσ => ?_
    have h4 : 4 ≤ σ.support.card := by simp at hσ; omega
    rw [hg]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow t h4) _) _
  obtain ⟨z, hz⟩ := hbig
  refine ⟨z, ?_⟩
  rw [hdet, ← sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm n => σ.support.card ≤ 3), hz]
  congr 1
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun σ : Equiv.Perm n => σ.support.card ≤ 3))
    (t := range 4) (g := fun σ => σ.support.card) (fun σ hσ => by simp at hσ ⊢; omega)]
  simp only [sum_range_succ, sum_range_zero, zero_add, filter_filter]
  have e0 : univ.filter (fun σ : Equiv.Perm n => σ.support.card ≤ 3 ∧ σ.support.card = 0) = {1} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Equiv.Perm.card_support_eq_zero]
    constructor
    · exact fun h => h.2
    · rintro rfl; simp
  have e1 : univ.filter (fun σ : Equiv.Perm n => σ.support.card ≤ 3 ∧ σ.support.card = 1) = ∅ := by
    ext σ; simp [Equiv.Perm.card_support_ne_one]
  have e2 : univ.filter (fun σ : Equiv.Perm n => σ.support.card ≤ 3 ∧ σ.support.card = 2) =
      univ.filter (fun σ : Equiv.Perm n => σ.support.card = 2) := by
    ext σ; simp only [mem_filter, mem_univ, true_and]; omega
  have e3 : univ.filter (fun σ : Equiv.Perm n => σ.support.card ≤ 3 ∧ σ.support.card = 3) =
      univ.filter (fun σ : Equiv.Perm n => σ.support.card = 3) := by
    ext σ; simp only [mem_filter, mem_univ, true_and]; omega
  rw [e0, e1, e2, e3, sum_singleton, sum_empty, suppSum, suppSum, mul_sum, mul_sum]
  have s2 : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => σ.support.card = 2), g σ =
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => σ.support.card = 2),
        t ^ 2 * c ^ (Fintype.card n - 2) * ((Equiv.Perm.sign σ : R) * ∏ i ∈ σ.support, E (σ i) i) := by
    refine sum_congr rfl fun σ hσ => ?_
    simp only [hg, (mem_filter.1 hσ).2]; ring
  have s3 : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => σ.support.card = 3), g σ =
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => σ.support.card = 3),
        t ^ 3 * c ^ (Fintype.card n - 3) * ((Equiv.Perm.sign σ : R) * ∏ i ∈ σ.support, E (σ i) i) := by
    refine sum_congr rfl fun σ hσ => ?_
    simp only [hg, (mem_filter.1 hσ).2]; ring
  rw [s2, s3, hg]
  simp

/-- The sum over the transpositions is half the sum over the ordered pairs of distinct points. -/
lemma two_mul_sum_card_support_two (F : Equiv.Perm n → R) :
    2 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => σ.support.card = 2), F σ =
      ∑ x ∈ (univ : Finset n).offDiag, F (Equiv.swap x.1 x.2) := by
  rw [sum_comp (s := (univ : Finset n).offDiag) F (fun x : n × n => Equiv.swap x.1 x.2)]
  have himg : (univ : Finset n).offDiag.image (fun x => Equiv.swap x.1 x.2) =
      univ.filter (fun σ : Equiv.Perm n => σ.support.card = 2) := by
    ext σ
    simp only [mem_image, mem_offDiag, mem_univ, true_and, mem_filter, Equiv.Perm.card_support_eq_two]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, x.2, hx, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩; exact ⟨(a, b), hab, rfl⟩
  rw [himg, mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  obtain ⟨a, b, hab, rfl⟩ := Equiv.Perm.card_support_eq_two.1 (mem_filter.1 hσ).2
  have hfib : (univ : Finset n).offDiag.filter (fun x => Equiv.swap x.1 x.2 = Equiv.swap a b) = {(a, b), (b, a)} := by
    ext x
    simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, he⟩
      have h1 : x.1 ∈ (Equiv.swap a b).support := by
        rw [← he, Equiv.Perm.mem_support, Equiv.swap_apply_left]; exact Ne.symm hx
      have h2 : x.2 = Equiv.swap a b x.1 := by rw [← he, Equiv.swap_apply_left]
      rw [Equiv.Perm.support_swap hab, mem_insert, mem_singleton] at h1
      rcases h1 with h | h
      · left; ext
        · exact h
        · rw [h2, h, Equiv.swap_apply_left]
      · right; ext
        · exact h
        · rw [h2, h, Equiv.swap_apply_right]
    · rintro (rfl | rfl)
      · exact ⟨hab, rfl⟩
      · exact ⟨Ne.symm hab, Equiv.swap_comm _ _⟩
  rw [hfib, card_pair (fun h => hab (Prod.ext_iff.1 h).1), nsmul_eq_mul]
  push_cast; ring

end DetExpansion

/-! ## Binomial expansion modulo `p` -/

/-- `(c + u)^p = c^p + p c^{p-1} u + p u^2 w + u^p` for a prime `p`. -/
lemma add_pow_prime_eq {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (c u : R) :
    ∃ w : R, (c + u) ^ p = c ^ p + p * c ^ (p - 1) * u + p * u ^ 2 * w + u ^ p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  refine ⟨∑ k ∈ Finset.Ico 2 (n + 2), ((n + 2).choose k / (n + 2) : ℕ) * u ^ (k - 2) * c ^ (n + 2 - k), ?_⟩
  rw [add_comm c u, add_pow]
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ n + 2 + 1),
    ← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ n + 2) (by omega : n + 2 ≤ n + 2 + 1)]
  simp only [Nat.Ico_succ_singleton, sum_singleton, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
    pow_zero]
  rw [show Finset.Ico 0 2 = {0, 1} from rfl, sum_pair (by norm_num)]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one, Nat.choose_one_right,
    Nat.sub_zero, show n + 2 - 1 = n + 1 by omega]
  have hmid : ∀ k ∈ Finset.Ico 2 (n + 2), u ^ k * c ^ (n + 2 - k) * ((n + 2).choose k : R) =
      (n + 2 : ℕ) * u ^ 2 * (((n + 2).choose k / (n + 2) : ℕ) * u ^ (k - 2) * c ^ (n + 2 - k)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    have hd : (n + 2) ∣ (n + 2).choose k := hp.dvd_choose_self (by omega) (by omega)
    have e : ((n + 2).choose k : R) = ((n + 2 : ℕ) : R) * (((n + 2).choose k / (n + 2) : ℕ) : R) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
    rw [e, show u ^ k = u ^ 2 * u ^ (k - 2) by rw [← pow_add]; congr 1; omega]
    ring
  rw [sum_congr rfl hmid, ← mul_sum]
  push_cast
  ring

/-! ## The group determinant -/

section GroupDet


/-- The circulant matrix `circ(x)_{ij} = x_{i-j}` of an element of the group ring. -/
noncomputable def circG {R : Type*} [CommRing R] (x : AddMonoidAlgebra R (ZMod p)) :
    Matrix (ZMod p) (ZMod p) R :=
  Matrix.circulant fun e => x.coeff e

lemma circG_mul {R : Type*} [CommRing R] (x y : AddMonoidAlgebra R (ZMod p)) :
    circG (x * y) = circG x * circG y := by
  ext i j
  rw [circG, circulant_apply, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
    mul_apply]
  simp only [circG, circulant_apply]
  refine (Fintype.sum_equiv (Equiv.subLeft i) _ _ (fun k => ?_)).symm
  simp only [Equiv.subLeft_apply]
  congr 2; ring

lemma circG_one {R : Type*} [CommRing R] : circG (1 : AddMonoidAlgebra R (ZMod p)) = 1 := by
  ext i j
  simp only [circG, circulant_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, one_apply,
    Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : i - j ≠ 0 := sub_ne_zero.2 h
    simp [h, Ne.symm h']

lemma circG_pow {R : Type*} [CommRing R] (x : AddMonoidAlgebra R (ZMod p)) (k : ℕ) :
    circG (x ^ k) = circG x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, circG_one]
  | succ k ih => rw [pow_succ, pow_succ, circG_mul, ih]

lemma fGen_coeff (d : ZMod p) : (fGen p).coeff d = X d := by
  rw [fGen, AddMonoidAlgebra.coeff_sum]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma circG_fGen : circG (fGen p) = Matrix.circulant fun d : ZMod p => (X d : MvPolynomial (ZMod p) ℤ) := by
  ext i j; simp [circG, fGen_coeff]

/-- Reduction modulo `p` of `ℤ[y]`. -/
noncomputable abbrev redP : MvPolynomial (ZMod p) ℤ →+* MvPolynomial (ZMod p) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p))

/-- Frobenius: modulo `p`, `f^p = (∑_d y_d)^p`, so `h_e ≡ 0` for `e ≠ 0` and `h_0 ≡ a^p`. -/
lemma redP_hCoeff (e : ZMod p) : redP (hCoeff p e) = if e = 0 then (∑ d, X d) ^ p else 0 := by
  have hp := (Fact.out : p.Prime)
  set A := AddMonoidAlgebra (MvPolynomial (ZMod p) (ZMod p)) (ZMod p)
  have : CharP A p := charP_of_injective_algebraMap' (MvPolynomial (ZMod p) (ZMod p)) p
  have hf : AddMonoidAlgebra.mapRingHom (ZMod p) redP (fGen p) =
      ∑ d : ZMod p, AddMonoidAlgebra.single d (X d) := by
    rw [fGen, map_sum]; simp
  have hfp : (∑ d : ZMod p, AddMonoidAlgebra.single d (X d : MvPolynomial (ZMod p) (ZMod p))) ^ p =
      AddMonoidAlgebra.single 0 ((∑ d, X d) ^ p) := by
    rw [sum_pow_char, sum_pow_char, show AddMonoidAlgebra.single (0 : ZMod p) (∑ d, (X d : MvPolynomial (ZMod p) (ZMod p)) ^ p) =
      AddMonoidAlgebra.singleAddHom (0 : ZMod p) (∑ d, (X d : MvPolynomial (ZMod p) (ZMod p)) ^ p) from rfl, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [AddMonoidAlgebra.singleAddHom_apply, AddMonoidAlgebra.single_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul]
  rw [hCoeff, ← AddMonoidAlgebra.coeff_mapRingHom, map_pow, hf, hfp, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases he : e = 0
  · subst he; simp
  · simp [he, Ne.symm he]


/-- Conjugation of a permutation of `𝔽_p` by the translation `x ↦ x + g`. -/
def conjT (g : ZMod p) (σ : Equiv.Perm (ZMod p)) : Equiv.Perm (ZMod p) :=
  Equiv.addRight g * σ * (Equiv.addRight g)⁻¹

lemma conjT_apply (g : ZMod p) (σ : Equiv.Perm (ZMod p)) (x : ZMod p) : conjT g σ x = σ (x - g) + g := by
  simp [conjT, sub_eq_add_neg]

/-- The translations act by conjugation on the permutations of `𝔽_p` moving exactly three points. -/
@[instance_reducible] def conjAction : AddAction (ZMod p) {σ : Equiv.Perm (ZMod p) // σ.support.card = 3} where
  vadd g σ := ⟨conjT g σ.1, by rw [conjT, Equiv.Perm.support_conj, card_map]; exact σ.2⟩
  zero_vadd σ := Subtype.ext (Equiv.ext fun x => by
    show conjT 0 σ.1 x = σ.1 x
    rw [conjT_apply, sub_zero, add_zero])
  add_vadd g h σ := Subtype.ext (Equiv.ext fun x => by
    show conjT (g + h) σ.1 x = conjT g (conjT h σ.1) x
    rw [conjT_apply, conjT_apply, conjT_apply, show x - g - h = x - (g + h) by ring]
    ring)

/-- For a circulant `E` with zero diagonal, `T_3(E) ≡ 0 (mod p)`: the translations act on the permutations moving three
points without fixed points. -/
lemma suppSum_three_circulant {R : Type*} [CommRing R] (hp5 : 5 ≤ p) (η : ZMod p → R) :
    ∃ y : R, suppSum (Matrix.circulant η) 3 = (p : R) * y := by
  have hp := (Fact.out : p.Prime)
  let _ := conjAction (p := p)
  set F : {σ : Equiv.Perm (ZMod p) // σ.support.card = 3} → R := fun σ =>
    (Equiv.Perm.sign σ.1 : R) * ∏ i ∈ σ.1.support, Matrix.circulant η (σ.1 i) i with hF
  have hsum : suppSum (Matrix.circulant η) 3 = ∑ σ, F σ := by
    rw [suppSum]
    exact Finset.sum_subtype _ (fun σ => by simp) (fun σ : Equiv.Perm (ZMod p) =>
      (Equiv.Perm.sign σ : R) * ∏ i ∈ σ.support, Matrix.circulant η (σ i) i)
  have hinv : ∀ (g : ZMod p) σ, F (g +ᵥ σ) = F σ := by
    intro g σ
    show (Equiv.Perm.sign (conjT g σ.1) : R) * ∏ i ∈ (conjT g σ.1).support, Matrix.circulant η (conjT g σ.1 i) i =
      (Equiv.Perm.sign σ.1 : R) * ∏ i ∈ σ.1.support, Matrix.circulant η (σ.1 i) i
    congr 1
    · rw [conjT, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_comm (Equiv.Perm.sign _),
        mul_assoc, Int.units_mul_self, mul_one]
    · rw [conjT, Equiv.Perm.support_conj, prod_map]
      refine prod_congr rfl fun i _ => ?_
      rw [← conjT]
      simp only [Equiv.coe_toEmbedding, conjT_apply, circulant_apply, Equiv.coe_addRight, add_sub_cancel_right]
      congr 1; ring
  obtain ⟨y, hy⟩ := orbit_sums_pGroup F hinv (p := p) (k := 1) hp (by simp)
  refine ⟨y, ?_⟩
  rw [hsum, ← hy]
  have hnofix : (univ.filter fun σ : {σ : Equiv.Perm (ZMod p) // σ.support.card = 3} =>
      ∀ g : ZMod p, g +ᵥ σ = σ) = ∅ := by
    refine filter_false_of_mem fun σ _ hfix => ?_
    have h1 : ∀ x, conjT 1 σ.1 x = σ.1 x := fun x => congrArg (fun τ : {σ : Equiv.Perm (ZMod p) // σ.support.card = 3} => τ.1 x) (hfix 1)
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [σ.2]; norm_num : 0 < σ.1.support.card)
    have hall : ∀ k : ℕ, x + k ∈ σ.1.support := by
      intro k
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        rw [Equiv.Perm.mem_support] at ih ⊢
        intro h
        apply ih
        have := h1 (x + (k + 1 : ℕ))
        rw [conjT_apply, h] at this
        push_cast at this
        rw [show x + ((k : ZMod p) + 1) - 1 = x + k by ring] at this
        linear_combination this
    have huniv : σ.1.support = univ := eq_univ_of_forall fun y => by
      have := hall (y - x).val
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
    have := σ.2
    rw [huniv, card_univ, ZMod.card] at this
    omega
  rw [hnofix, sum_empty, sub_zero]

/-- For a circulant `E` with zero diagonal, `2 T_2(E) = -p ∑_e η_e η_{-e}`. -/
lemma two_mul_suppSum_two_circulant {R : Type*} [CommRing R] (η : ZMod p → R) (h0 : η 0 = 0) :
    2 * suppSum (Matrix.circulant η) 2 = -((p : R) * ∑ e, η e * η (-e)) := by
  rw [suppSum, two_mul_sum_card_support_two]
  have hterm : ∀ x ∈ (univ : Finset (ZMod p)).offDiag,
      (Equiv.Perm.sign (Equiv.swap x.1 x.2) : R) * ∏ i ∈ (Equiv.swap x.1 x.2).support,
        Matrix.circulant η (Equiv.swap x.1 x.2 i) i = -(η (x.2 - x.1) * η (x.1 - x.2)) := by
    intro x hx
    have hne : x.1 ≠ x.2 := (mem_offDiag.1 hx).2.2
    rw [Equiv.Perm.sign_swap hne, Equiv.Perm.support_swap hne, prod_pair hne]
    simp [circulant_apply]
  rw [sum_congr rfl hterm, sum_neg_distrib, neg_inj]
  have hsub : ∑ x ∈ (univ : Finset (ZMod p)).offDiag, η (x.2 - x.1) * η (x.1 - x.2) =
      ∑ x ∈ (univ : Finset (ZMod p × ZMod p)), η (x.2 - x.1) * η (x.1 - x.2) := by
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    have : x.1 = x.2 := by by_contra h; exact hx (mem_offDiag.2 ⟨mem_univ _, mem_univ _, h⟩)
    simp [this, h0]
  rw [hsub, ← univ_product_univ, sum_product]
  have hin : ∀ i : ZMod p, ∑ j, η (j - i) * η (i - j) = ∑ e, η e * η (-e) := fun i =>
    Fintype.sum_equiv (Equiv.subRight i) _ _ (fun j => by simp [neg_sub])
  rw [sum_congr rfl fun i _ => hin i, sum_const, card_univ, ZMod.card, nsmul_eq_mul]


end GroupDet

/-- **Lemma 3.6** (group determinant congruence). For a prime `p ≥ 5`, coefficientwise in `ℤ[y]`:
`det circ(y) ≡ h_0 (mod p^2)` and `2 a^p det circ(y) ≡ 2 a^p h_0 - ∑_{e ≠ 0} h_e h_{-e} (mod p^3)`. -/
theorem group_determinant (hp5 : 5 ≤ p) :
    CoeffDvd ((p : ℤ) ^ 2) (groupDet p - hCoeff p 0) ∧
      CoeffDvd ((p : ℤ) ^ 3) (2 * aSum p ^ p * groupDet p -
        (2 * aSum p ^ p * hCoeff p 0 - ∑ e ∈ univ.filter (· ≠ 0), hCoeff p e * hCoeff p (-e))) := by
  have hp := (Fact.out : p.Prime)
  set q : MvPolynomial (ZMod p) ℤ := C (p : ℤ) with hq
  have hqprime : Prime q := (MvPolynomial.prime_C_iff (ZMod p)).2 (Nat.prime_iff_prime_int.1 hp)
  have hq0 : q ≠ 0 := hqprime.ne_zero
  have hker : ∀ g, q ∣ g ↔ redP g = 0 := fun g =>
    C_dvd_iff_map_hom_eq_zero _ _ (fun r => ZMod.intCast_zmod_eq_zero_iff_dvd r p) g
  have hpq : ((p : ℕ) : MvPolynomial (ZMod p) ℤ) = q := (map_natCast C p).symm
  have hcoeffDvd : ∀ (k : ℕ) g, CoeffDvd ((p : ℤ) ^ k) g ↔ q ^ k ∣ g := fun k g => by
    rw [hq, ← map_pow, C_dvd_iff_dvd_coeff]; rfl
  set c := hCoeff p 0 with hc
  set G := groupDet p with hG
  set a := aSum p with ha
  have hη : ∀ e : ZMod p, ∃ v, e ≠ 0 → hCoeff p e = q * v := by
    intro e
    by_cases he : e = 0
    · exact ⟨0, fun h => absurd he h⟩
    · obtain ⟨v, hv⟩ := (hker _).2 (by rw [redP_hCoeff, ite_eq_right he])
      exact ⟨v, fun _ => hv⟩
  choose u hu using hη
  set η : ZMod p → MvPolynomial (ZMod p) ℤ := fun e => if e = 0 then 0 else u e with hηdef
  have hη0 : η 0 = 0 := by simp [η]
  have hh : ∀ e, hCoeff p e = if e = 0 then c else q * η e := by
    intro e
    by_cases he : e = 0
    · subst he; simp [c]
    · simp [he, η, hu e he]
  -- `G^p` as a determinant
  have hH : circG (fGen p ^ p) = c • (1 : Matrix (ZMod p) (ZMod p) _) + q • Matrix.circulant η := by
    ext i j
    simp only [circG, circulant_apply, Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    rw [← hCoeff, hh]
    by_cases hij : i = j
    · subst hij; simp [hη0]
    · have : i - j ≠ 0 := sub_ne_zero.2 hij
      simp [this, hij]
  have hGp : G ^ p = (c • (1 : Matrix (ZMod p) (ZMod p) _) + q • Matrix.circulant η).det := by
    rw [← hH, circG_pow, det_pow, circG_fGen]
    rfl
  obtain ⟨z, hz⟩ := det_smul_one_add_smul c q (Matrix.circulant η) (fun i => by simp [hη0])
  rw [ZMod.card] at hz
  set S' := ∑ e, η e * η (-e) with hS'
  have hT2 := two_mul_suppSum_two_circulant η hη0
  obtain ⟨y3, hy3⟩ := suppSum_three_circulant (R := MvPolynomial (ZMod p) ℤ) hp5 η
  rw [hpq] at hT2 hy3
  have hkey : 2 * G ^ p = 2 * c ^ p - q ^ 3 * c ^ (p - 2) * S' +
      q ^ 4 * (2 * c ^ (p - 3) * y3 + 2 * z) := by
    rw [hGp, hz, hy3]
    linear_combination (q ^ 2 * c ^ (p - 2)) * hT2
  -- reduction modulo `p`
  have hred_c : redP c = (redP a) ^ p := by
    rw [hc, redP_hCoeff, ite_eq_left rfl, ha, aSum, map_sum]
    simp
  have hca : q ∣ c - a ^ p := by rw [hker, map_sub, map_pow, hred_c, sub_self]
  have hredA : redP a ≠ 0 := by
    intro h
    rw [ha, aSum, map_sum] at h
    have := congrArg (eval fun d : ZMod p => if d = 0 then (1 : ZMod p) else 0) h
    simp at this
  have hc_ndvd : ¬ q ∣ c := by rw [hker, hred_c]; exact pow_ne_zero _ hredA
  have h2red : redP (2 : MvPolynomial (ZMod p) ℤ) ≠ 0 := by
    rw [map_ofNat, show (2 : MvPolynomial (ZMod p) (ZMod p)) = C 2 from (map_ofNat C 2).symm, Ne, C_eq_zero]
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h2_ndvd : ¬ q ∣ (2 : MvPolynomial (ZMod p) ℤ) := by rw [hker]; exact h2red
  -- `G ≡ c (mod p)`
  have hG1 : q ∣ G - c := by
    rw [hker, map_sub, sub_eq_zero]
    have h := congrArg redP hkey
    have hq0' : redP q = 0 := (hker q).1 dvd_rfl
    simp only [map_mul, map_sub, map_add, map_pow, hq0', zero_pow (by norm_num : (3 : ℕ) ≠ 0),
      zero_pow (by norm_num : (4 : ℕ) ≠ 0), zero_mul, sub_zero, add_zero] at h
    have := mul_left_cancel₀ h2red h
    exact frobenius_inj (MvPolynomial (ZMod p) (ZMod p)) p (by simpa [frobenius_def] using this)
  -- `G ≡ c (mod p^2)`
  obtain ⟨δ, hδ⟩ := hG1
  have hGδ : G = c + q * δ := by rw [← hδ]; ring
  obtain ⟨w, hw⟩ := add_pow_prime_eq hp c (q * δ)
  rw [hpq] at hw
  have hp3 : (q * δ) ^ p = q ^ 3 * q ^ (p - 3) * δ ^ p := by
    rw [mul_pow, ← pow_add, show 3 + (p - 3) = p by omega]
  have hstep : q ^ 2 * (2 * c ^ (p - 1) * δ) = q ^ 2 * (q * (-(c ^ (p - 2) * S') +
      q * (2 * c ^ (p - 3) * y3 + 2 * z) - 2 * δ ^ 2 * w - 2 * q ^ (p - 3) * δ ^ p)) := by
    have e := hkey
    rw [hGδ, hw] at e
    linear_combination e - 2 * hp3
  have h1 := mul_left_cancel₀ (pow_ne_zero 2 hq0) hstep
  have hqδ : q ∣ δ := by
    have hd : q ∣ 2 * c ^ (p - 1) * δ := ⟨_, h1⟩
    rcases hqprime.dvd_or_dvd hd with h | h
    · rcases hqprime.dvd_or_dvd h with h' | h'
      · exact absurd h' h2_ndvd
      · exact absurd (hqprime.dvd_of_dvd_pow h') hc_ndvd
    · exact h
  obtain ⟨δ', hδ'⟩ := hqδ
  have hGδ' : G = c + q ^ 2 * δ' := by rw [hGδ, hδ']; ring
  -- the second congruence
  obtain ⟨w', hw'⟩ := add_pow_prime_eq hp c (q ^ 2 * δ')
  rw [hpq] at hw'
  have hp2 : (q ^ 2 * δ') ^ p = q ^ 4 * (q ^ (2 * p - 4) * δ' ^ p) := by
    have e : q ^ (2 * p) = q ^ 4 * q ^ (2 * p - 4) := by rw [← pow_add]; congr 1; omega
    rw [mul_pow, ← pow_mul, e]; ring
  have hstep2 : q ^ 3 * (2 * c ^ (p - 1) * δ' + c ^ (p - 2) * S') = q ^ 3 * (q * ((2 * c ^ (p - 3) * y3 + 2 * z) -
      2 * q * δ' ^ 2 * w' - 2 * q ^ (2 * p - 4) * δ' ^ p)) := by
    have e := hkey
    rw [hGδ', hw'] at e
    linear_combination e - 2 * hp2
  have h3 := mul_left_cancel₀ (pow_ne_zero 3 hq0) hstep2
  have h3' : c ^ (p - 2) * (2 * c * δ' + S') = q * ((2 * c ^ (p - 3) * y3 + 2 * z) -
      2 * q * δ' ^ 2 * w' - 2 * q ^ (2 * p - 4) * δ' ^ p) := by
    rw [show c ^ (p - 1) = c ^ (p - 2) * c by rw [← pow_succ]; congr 1; omega] at h3
    linear_combination h3
  have hkey3 : q ∣ 2 * c * δ' + S' := by
    rcases hqprime.dvd_or_dvd ⟨_, h3'⟩ with h | h
    · exact absurd (hqprime.dvd_of_dvd_pow h) hc_ndvd
    · exact h
  constructor
  · rw [hcoeffDvd]; exact ⟨δ', by rw [hGδ']; ring⟩
  · rw [hcoeffDvd]
    have hsum : ∑ e ∈ univ.filter (· ≠ 0), hCoeff p e * hCoeff p (-e) = q ^ 2 * S' := by
      have hS'' : S' = ∑ e ∈ univ.filter (· ≠ (0 : ZMod p)), η e * η (-e) := by
        rw [hS', sum_filter]
        refine sum_congr rfl fun e _ => ?_
        by_cases he : e = 0 <;> simp [he, hη0]
      rw [hS'', mul_sum]
      refine sum_congr rfl fun e he => ?_
      have he' : e ≠ 0 := (mem_filter.1 he).2
      rw [hh, hh, ite_eq_right he', ite_eq_right (neg_ne_zero.2 he')]
      ring
    obtain ⟨t1, ht1⟩ := hca
    obtain ⟨t2, ht2⟩ := hkey3
    refine ⟨t2 - 2 * t1 * δ', ?_⟩
    rw [hsum, hGδ']
    linear_combination q ^ 2 * ht2 - 2 * q ^ 2 * δ' * ht1

/-- The specialisation `y_0 = x`, `y_1 = y`, `y_g = z`, `y_d = 0` otherwise (variables `x, y, z` = `X 0, X 1, X 2`). -/
noncomputable def trinomialSubst (g : ZMod p) : MvPolynomial (ZMod p) ℤ →ₐ[ℤ] MvPolynomial (Fin 3) ℤ :=
  aeval fun d => if d = 0 then X 0 else if d = 1 then X 1 else if d = g then X 2 else 0

/-- The coefficient of `x^a y^b z^c` in `x^i y^j z^l`. -/
lemma coeff_xyz (i j l : ℕ) (k : Fin 3 → ℕ) :
    ((X 0 ^ i * X 1 ^ j * X 2 ^ l : MvPolynomial (Fin 3) ℤ)).coeff (Finsupp.equivFunOnFinite.symm k) =
      if i = k 0 ∧ j = k 1 ∧ l = k 2 then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
    coeff_monomial]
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

/-- **Lemma 3.6**, last statement. For positive `k_1 + k_2 + k_3 = p` and `g = -k_2/k_3`, the coefficient of
`x^{k_1} y^{k_2} z^{k_3}` in the group determinant of `x + yX + zX^g` is `≡ p!/(k_1! k_2! k_3!) (mod p^2)`. -/
theorem group_determinant_trinomial (hp5 : 5 ≤ p) (k : Fin 3 → ℕ) (hk : ∀ i, 0 < k i) (hsum : ∑ i, k i = p) :
    ((trinomialSubst (-(k 1 : ZMod p) / (k 2 : ZMod p)) (groupDet p)).coeff
        (Finsupp.equivFunOnFinite.symm k) : ℤ) ≡
      (p ! / ((k 0)! * (k 1)! * (k 2)!) : ℕ) [ZMOD (p : ℤ) ^ 2] := by
  have hp := (Fact.out : p.Prime)
  rw [Fin.sum_univ_three] at hsum
  set g : ZMod p := -(k 1 : ZMod p) / (k 2 : ZMod p) with hgdef
  have hk1 : (k 1 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (hk 1) h; have := hk 0; have := hk 2; omega
  have hk2 : (k 2 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (hk 2) h; have := hk 0; have := hk 1; omega
  have hk12 : ((k 1 + k 2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by have := hk 1; omega) h
    have := hk 0; omega
  have hg0 : g ≠ 0 := div_ne_zero (neg_ne_zero.2 hk1) hk2
  have hg1 : g ≠ 1 := by
    intro h
    rw [hgdef, div_eq_one_iff_eq hk2] at h
    apply hk12
    push_cast
    linear_combination -h
  have hgk : (k 1 : ZMod p) + (k 2 : ZMod p) * g = 0 := by
    rw [hgdef]; field_simp; ring
  set ts := trinomialSubst (p := p) g
  obtain ⟨h1, -⟩ := group_determinant (p := p) hp5
  have hd : (p : ℤ) ^ 2 ∣ (ts (groupDet p) - ts (hCoeff p 0)).coeff (Finsupp.equivFunOnFinite.symm k) := by
    rw [← map_sub]
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff _ _).2 h1
    rw [hr, map_mul, show ts (C ((p : ℤ) ^ 2)) = C ((p : ℤ) ^ 2) from ts.commutes _, coeff_C_mul]
    exact dvd_mul_right _ _
  -- the coefficient of `h_0`
  set x : MvPolynomial (Fin 3) ℤ := X 0
  set y : MvPolynomial (Fin 3) ℤ := X 1
  set z : MvPolynomial (Fin 3) ℤ := X 2
  have hF : AddMonoidAlgebra.mapRingHom (ZMod p) ts.toRingHom (fGen p) =
      AddMonoidAlgebra.single 0 x + (AddMonoidAlgebra.single 1 y + AddMonoidAlgebra.single g z) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
    rw [AddMonoidAlgebra.coeff_mapRingHom, fGen_coeff]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ts, trinomialSubst, aeval_X]
    by_cases he0 : e = 0
    · subst he0; simp [hg0, x]
    · by_cases he1 : e = 1
      · subst he1; simp [hg1, y]
      · by_cases heg : e = g
        · rw [heg]; simp [hg0, hg1, Ne.symm hg0, Ne.symm hg1, z]
        · simp [he0, he1, heg, Ne.symm he0, Ne.symm he1, Ne.symm heg]
  have hexp : (AddMonoidAlgebra.single (0 : ZMod p) x + (AddMonoidAlgebra.single 1 y + AddMonoidAlgebra.single g z)) ^ p =
      ∑ m ∈ range (p + 1), ∑ l ∈ range (p - m + 1), AddMonoidAlgebra.single ((l : ZMod p) + ((p - m - l : ℕ) : ZMod p) * g)
        (((p.choose m * (p - m).choose l : ℕ) : MvPolynomial (Fin 3) ℤ) * (x ^ m * y ^ l * z ^ (p - m - l))) := by
    rw [add_pow]
    refine sum_congr rfl fun m _ => ?_
    rw [add_pow, mul_sum, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    simp only [← nsmul_eq_mul', AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.smul_single, mul_smul_comm]
    congr 1
    · simp only [nsmul_eq_mul, mul_zero, zero_add, mul_one]
    · simp only [nsmul_eq_mul]; push_cast; ring
  have hcoeff : (ts (hCoeff p 0)).coeff (Finsupp.equivFunOnFinite.symm k) =
      ((p ! / ((k 0)! * (k 1)! * (k 2)!) : ℕ) : ℤ) := by
    rw [hCoeff, show ts ((fGen p ^ p).coeff 0) = ts.toRingHom ((fGen p ^ p).coeff 0) from rfl,
      ← AddMonoidAlgebra.coeff_mapRingHom, map_pow, hF, hexp]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rw [sum_eq_single (k 0)]
    · rw [sum_eq_single (k 1)]
      · have hkk : p - k 0 - k 1 = k 2 := by omega
        rw [hkk, ite_eq_left (by rw [← hgk]), ← map_natCast (C : ℤ →+* MvPolynomial (Fin 3) ℤ), coeff_C_mul, coeff_xyz,
          ite_eq_left ⟨rfl, rfl, rfl⟩, mul_one]
        have e1 : p.choose (k 0) * (p - k 0).choose (k 1) * ((k 0)! * (k 1)! * (k 2)!) = p ! := by
          rw [show p - k 0 = k 1 + k 2 by omega, show p = k 0 + (k 1 + k 2) by omega]
          have h1 := Nat.choose_mul_factorial_mul_factorial (show k 0 ≤ k 0 + (k 1 + k 2) by omega)
          have h2 := Nat.choose_mul_factorial_mul_factorial (show k 1 ≤ k 1 + k 2 by omega)
          rw [Nat.add_sub_cancel_left] at h1
          rw [Nat.add_sub_cancel_left] at h2
          calc (k 0 + (k 1 + k 2)).choose (k 0) * (k 1 + k 2).choose (k 1) * ((k 0)! * (k 1)! * (k 2)!)
              = (k 0 + (k 1 + k 2)).choose (k 0) * (k 0)! * ((k 1 + k 2).choose (k 1) * (k 1)! * (k 2)!) := by ring
            _ = (k 0 + (k 1 + k 2))! := by rw [h2, h1]
        rw [← e1, Nat.mul_div_cancel _ (by positivity)]
      · intro l _ hl
        rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 3) ℤ)]
        split_ifs
        · rw [coeff_C_mul, coeff_xyz, ite_eq_right (fun h => hl h.2.1)]; simp
        · simp
      · intro h; exact absurd (mem_range.2 (by omega)) h
    · intro m _ hm
      refine sum_eq_zero fun l _ => ?_
      rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 3) ℤ)]
      split_ifs
      · rw [coeff_C_mul, coeff_xyz, ite_eq_right (fun h => hm h.1)]; simp
      · simp
    · intro h; exact absurd (mem_range.2 (by omega)) h
  rw [Int.modEq_iff_dvd, ← hcoeff, ← dvd_neg, neg_sub, ← coeff_sub]
  exact hd

end AlonTarsiTwoP
