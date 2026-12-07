/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Source
import AlonTarsiTwoP.CountingLemmas
import AlonTarsiOrders.BEST
import AlonTarsiTwoP.CycleExpansion

/-!
# Routings of the two-block graph (Lemma 4.5)

For an exponent matrix `M` (a `p × p` matrix of natural numbers) let `G_M` (`routingGraph M`) be the directed graph
on two blocks of vertices `u_1, …, u_p` and `v_1, …, v_p` with `M_{ij}` marked parallel arcs `u_i → v_j` and one arc
`v_j → u_k` for all `j, k`. A routing is a transition system of the copied library `AlonTarsiOrders` (a bijection
from incoming to outgoing arcs at every vertex); `a_k(M)` (`aRout M k`) is the number of routings with exactly `k`
cycles, `M! = ∏ M_{ij}!` (`factM M`) and `b_k(M) = a_k(M) / M!`.

* `routings` (**Lemma 4.5**): `M! ∣ a_k(M)`, `v_p(b_1(M)) ≥ p - 2`, and `[K^M] A ≡ 4 p^3 b_3(M) (mod p^4)` for primes
  `p ≥ 5`.
* `circuitPoly_routingGraph_eval`: the cycle expansion for `G_M`,
  `j(G_M; -a) = (-1)^{p^2} M! [K^M Y^J] det(I + KY)^a` (from `cycle_expansion`, the two-block determinant and the
  merging of parallel variables `coeff_onesExp_merge`); for `a = 2p` the right side is `-M! [K^M] A`.
* `coeff_det_one_add_pow_p`: `[Y^J] det(I + KY)^p = 0` (top degree and `D_p = 0` for odd `p`, `D_eq_zero_of_odd`), so
  `j(G_M; -p) = 0`.
* `aRout_one`: `a_1(M) = p^{2p-2} ((p-1)!)^{2p}` for balanced `M` (BEST theorem, and `τ = p^{2p-2}` arborescences by
  the matrix-tree theorem, `numArborescences_routing`), `0` otherwise.
* `factM_dvd_aRout`: `M! ∣ a_k(M)` (the relabellings of the parallel arcs act freely on the routings, Burnside).
* `det_pow_mul_srcB`: equation (4.2) with cleared denominators, `det(K)^{p^2} B(K) = det(K)^{2p} A(adj K)`.
* `srcA_coeffDvd`, `srcB_coeffDvd`, `Xi_coeffDvd`: consequently `p^3 ∣ A`, `p^3 ∣ B` and `p^3 ∣ Ξ` coefficientwise
  (the first statement of Proposition 4.2).
-/

namespace AlonTarsiTwoP

open Finset AlonTarsiOrders MvPolynomial
open scoped Nat

variable {p : ℕ}

/-- The two-block graph `G_M`: vertices `inl i = u_i` and `inr j = v_j`; the arcs `inl ⟨(i, j), _⟩` are the `M_{ij}`
marked parallel arcs `u_i → v_j`, the arcs `inr (j, k)` run from `v_j` to `u_k`. -/
def routingGraph (M : Fin p → Fin p → ℕ) :
    Multidigraph (Fin p ⊕ Fin p) ((Σ ij : Fin p × Fin p, Fin (M ij.1 ij.2)) ⊕ (Fin p × Fin p)) where
  tail e := match e with
    | Sum.inl x => Sum.inl x.1.1
    | Sum.inr x => Sum.inr x.1
  head e := match e with
    | Sum.inl x => Sum.inr x.1.2
    | Sum.inr x => Sum.inl x.2

/-- `a_k(M)`: the number of routings of `G_M` with exactly `k` cycles. -/
noncomputable def aRout (M : Fin p → Fin p → ℕ) (k : ℕ) : ℤ := (routingGraph M).circuitPoly.coeff k

/-- `M! = ∏_{i,j} M_{ij}!`. -/
def factM (M : Fin p → Fin p → ℕ) : ℕ := ∏ i, ∏ j, (M i j)!

/-- The exponent vector of the monomial `K^M = ∏ K_{ij}^{M_{ij}}`. -/
noncomputable def expK (M : Fin p → Fin p → ℕ) : Fin p × Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ij => M ij.1 ij.2

/-! ## The cycle expansion for the two-block graphs -/

section Merge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)

/-- A sum of unit monomials is the all-ones exponent iff the indexing map is a bijection. -/
lemma sum_single_eq_onesExp_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (v : α → β) :
    ∑ k, Finsupp.single (v k) 1 = onesExp β ↔ Function.Bijective v := by
  classical
  rw [Function.bijective_iff_existsUnique, Finsupp.ext_iff]
  refine forall_congr' fun w => ?_
  rw [onesExp_apply, Finsupp.finsetSum_apply, ← card_filter_eq_one_iff]
  simp only [Finsupp.single_apply, sum_boole, Nat.cast_id]

/-- The power of a sum of variables as a sum over words. -/
lemma sum_X_pow {κ σ : Type*} [Fintype κ] (f : κ → σ) (n : ℕ) :
    (∑ c, (X (f c) : MvPolynomial σ ℤ)) ^ n = ∑ w : Fin n → κ, ∏ k, X (f (w k)) := by
  rw [← Fin.prod_const, Fintype.prod_sum]

/-- The number of bijections of `Fin k` is `k!`. -/
lemma card_bijective_fin (k : ℕ) : #{g : Fin k → Fin k | Function.Bijective g} = k ! := by
  have e : {g : Fin k → Fin k // Function.Bijective g} ≃ Equiv.Perm (Fin k) :=
    { toFun := fun g => Equiv.ofBijective g.1 g.2
      invFun := fun σ => ⟨σ, σ.bijective⟩
      left_inv := fun g => rfl
      right_inv := fun σ => Equiv.ext fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

lemma card_fiber_sigma (n : ι → ℕ) (i : ι) : #{x : (Σ i, Fin (n i)) | x.1 = i} = n i := by
  have : (univ.filter fun x : (Σ i, Fin (n i)) => x.1 = i) = (univ : Finset (Fin (n i))).map
      ⟨Sigma.mk i, sigma_mk_injective⟩ := by
    ext ⟨j, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨k, rfl⟩
    · rintro ⟨k', h⟩; exact (congrArg Sigma.fst h).symm
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- **Merging parallel variables.** Substituting `K_i ↦ ∑_{c < m_i} x_{i,c}` multiplies the coefficient of `K^m` by
`∏_i m_i!` when passing to the multilinear coefficient. -/
theorem coeff_onesExp_merge (f : MvPolynomial ι ℤ) :
    (aeval (fun i => ∑ c : Fin (m i), (X (⟨i, c⟩ : Σ i, Fin (m i)) : MvPolynomial (Σ i, Fin (m i)) ℤ)) f).coeff
        (onesExp _) = (∏ i, ((m i)! : ℤ)) * f.coeff (Finsupp.equivFunOnFinite.symm m) := by
  classical
  have key : ∀ n : ι → ℕ, (∏ i, (∑ c : Fin (m i), (X (⟨i, c⟩ : Σ i, Fin (m i)) : MvPolynomial _ ℤ)) ^ n i).coeff
      (onesExp _) = if n = m then ∏ i, ((m i)! : ℤ) else 0 := by
    intro n
    have hX : ∀ i, (∑ c : Fin (m i), (X (⟨i, c⟩ : Σ i, Fin (m i)) : MvPolynomial _ ℤ)) ^ n i =
        ∑ w : Fin (n i) → Fin (m i), ∏ k, X ⟨i, w k⟩ := fun i => sum_X_pow (fun c => (⟨i, c⟩ : Σ i, Fin (m i))) _
    simp_rw [hX]
    rw [Fintype.prod_sum, coeff_sum]
    have hterm : ∀ w : ∀ i, Fin (n i) → Fin (m i), (∏ i, ∏ k, (X (⟨i, w i k⟩ : Σ i, Fin (m i)) :
        MvPolynomial _ ℤ)).coeff (onesExp _) =
        if Function.Bijective (fun x : (Σ i, Fin (n i)) => (⟨x.1, w x.1 x.2⟩ : Σ i, Fin (m i))) then 1 else 0 := by
      intro w
      rw [← Fintype.prod_sigma (fun x : (Σ i, Fin (n i)) => (X (⟨x.1, w x.1 x.2⟩ : Σ i, Fin (m i)) :
          MvPolynomial _ ℤ))]
      have hmon : (∏ x : (Σ i, Fin (n i)), (X (⟨x.1, w x.1 x.2⟩ : Σ i, Fin (m i)) : MvPolynomial _ ℤ)) =
          monomial (∑ x : (Σ i, Fin (n i)), Finsupp.single (⟨x.1, w x.1 x.2⟩ : Σ i, Fin (m i)) 1) 1 := by
        rw [monomial_sum_one]; rfl
      rw [hmon, coeff_monomial]
      simp only [sum_single_eq_onesExp_iff]
    simp_rw [hterm]
    split_ifs with hnm
    · subst hnm
      have hbij : ∀ w : ∀ i, Fin (n i) → Fin (n i),
          Function.Bijective (fun x : (Σ i, Fin (n i)) => (⟨x.1, w x.1 x.2⟩ : Σ i, Fin (n i))) ↔
            ∀ i, Function.Bijective (w i) := by
        intro w
        constructor
        · intro hb i
          constructor
          · intro a b hab
            have := hb.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨i, b⟩) (by simp only [hab])
            exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
          · intro c
            obtain ⟨⟨j, b⟩, hx⟩ := hb.2 ⟨i, c⟩
            obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
            exact ⟨b, eq_of_heq h⟩
        · intro hw
          constructor
          · rintro ⟨i, a⟩ ⟨j, b⟩ hab
            obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hab
            have h' := eq_of_heq h
            simp only at h' ⊢
            rw [(hw i).1 h']
          · rintro ⟨i, c⟩
            obtain ⟨b, hb⟩ := (hw i).2 c
            exact ⟨⟨i, b⟩, show (⟨i, w i b⟩ : Σ i, Fin (n i)) = ⟨i, c⟩ by rw [hb]⟩
      have hsum : ∀ w : ∀ i, Fin (n i) → Fin (n i),
          (if Function.Bijective (fun x : (Σ i, Fin (n i)) => (⟨x.1, w x.1 x.2⟩ : Σ i, Fin (n i))) then (1 : ℤ)
            else 0) = ∏ i, if Function.Bijective (w i) then (1 : ℤ) else 0 := fun w => by
        by_cases h : Function.Bijective (fun x : (Σ i, Fin (n i)) => (⟨x.1, w x.1 x.2⟩ : Σ i, Fin (n i)))
        · rw [ite_eq_left h]
          exact (prod_eq_one fun i _ => ite_eq_left ((hbij w).1 h i)).symm
        · rw [ite_eq_right h]
          obtain ⟨i, hi⟩ : ∃ i, ¬ Function.Bijective (w i) := by
            by_contra hc; push Not at hc; exact h ((hbij w).2 hc)
          exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
      rw [Finset.sum_congr rfl fun w _ => hsum w,
        ← Fintype.prod_sum (fun i (g : Fin (n i) → Fin (n i)) => if Function.Bijective g then (1 : ℤ) else 0)]
      refine prod_congr rfl fun i _ => ?_
      rw [sum_boole, card_bijective_fin]
    · refine sum_eq_zero fun w _ => ite_eq_right_iff.2 fun hb => absurd ?_ hnm
      funext i
      rw [← card_fiber_sigma n i, ← card_fiber_sigma m i,
        ← card_filter_comp_bijective hb (fun y : Σ i, Fin (m i) => y.1 = i)]
  conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  simp only [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), MvPolynomial.algebraMap_eq,
    coeff_C_mul, key, mul_ite, mul_zero]
  simp only [show ∀ n : ι →₀ ℕ, (⇑n = m) ↔ n = Finsupp.equivFunOnFinite.symm m from fun n => by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp]
  rw [sum_ite_eq']
  split_ifs with h
  · ring
  · rw [notMem_support_iff.1 h, mul_zero]

end Merge

section RoutingIdentity

open Matrix

/-- The parallel arcs of `G_M`. -/
abbrev ParArc (M : Fin p → Fin p → ℕ) := Σ ij : Fin p × Fin p, Fin (M ij.1 ij.2)

/-- The block `U_{ij} = ∑_c x_{ij,c}` of the arc matrix of `G_M`. -/
noncomputable def routU (M : Fin p → Fin p → ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (ParArc M ⊕ (Fin p × Fin p)) ℤ) :=
  Matrix.of fun i j => ∑ c : Fin (M i j), X (Sum.inl ⟨(i, j), c⟩)

/-- The block `Z_{jk} = z_{jk}` of the arc matrix of `G_M`. -/
noncomputable def routZ (M : Fin p → Fin p → ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (ParArc M ⊕ (Fin p × Fin p)) ℤ) :=
  Matrix.of fun j k => X (Sum.inr (j, k))

lemma arcMat_routingGraph (M : Fin p → Fin p → ℕ) :
    arcMat (routingGraph M) = fromBlocks 0 (routU M) (routZ M) 0 := by
  refine Matrix.ext fun v w => ?_
  rcases v with i | j <;> rcases w with j' | k
  · rw [arcMat, fromBlocks_apply₁₁, Matrix.zero_apply]
    refine sum_eq_zero ?_
    rintro (e | e) he
    · exact absurd (Finset.mem_filter.1 he).2.2 (by intro h; cases h)
    · exact absurd (Finset.mem_filter.1 he).2.1 (by intro h; cases h)
  · rw [arcMat, fromBlocks_apply₁₂, routU, of_apply]
    have hS : (univ.filter fun e : ParArc M ⊕ (Fin p × Fin p) =>
        (routingGraph M).tail e = Sum.inl i ∧ (routingGraph M).head e = Sum.inr k) =
        (univ : Finset (Fin (M i k))).map ⟨fun c => Sum.inl ⟨(i, k), c⟩, fun c c' h => by
          simpa using h⟩ := by
      ext e
      rcases e with ⟨⟨i0, j0⟩, c⟩ | ⟨j0, k0⟩
      · constructor
        · intro h
          have h' : (Sum.inl i0 : Fin p ⊕ Fin p) = Sum.inl i ∧ (Sum.inr j0 : Fin p ⊕ Fin p) = Sum.inr k :=
            (mem_filter.1 h).2
          obtain ⟨rfl, rfl⟩ : i0 = i ∧ j0 = k := ⟨Sum.inl_injective h'.1, Sum.inr_injective h'.2⟩
          exact mem_map_of_mem _ (mem_univ c)
        · intro h
          obtain ⟨c', -, hc'⟩ := mem_map.1 h
          have h1 := congrArg (fun e => Sum.elim (fun x : ParArc M => x.1) (fun _ => (i, k)) e) hc'
          simp only [Sum.elim_inl] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact mem_filter.2 ⟨mem_univ _, rfl, rfl⟩
      · constructor
        · intro h
          exact absurd (mem_filter.1 h).2.1 (by intro h'; cases h')
        · intro h
          obtain ⟨c', -, hc'⟩ := mem_map.1 h
          cases hc'
    rw [hS, sum_map]
    rfl
  · rw [arcMat, fromBlocks_apply₂₁, routZ, of_apply, sum_eq_single (Sum.inr (j, j'))]
    · rintro (e | ⟨j0, k0⟩) he hne
      · exact absurd (Finset.mem_filter.1 he).2.1 (by intro h; cases h)
      · have h' : (Sum.inr j0 : Fin p ⊕ Fin p) = Sum.inr j ∧ (Sum.inl k0 : Fin p ⊕ Fin p) = Sum.inl j' :=
          (mem_filter.1 he).2
        obtain ⟨rfl, rfl⟩ : j0 = j ∧ k0 = j' := ⟨Sum.inr_injective h'.1, Sum.inl_injective h'.2⟩
        exact absurd rfl hne
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ _, rfl, rfl⟩) h
  · rw [arcMat, fromBlocks_apply₂₂, Matrix.zero_apply]
    refine sum_eq_zero ?_
    rintro (e | e) he
    · exact absurd (Finset.mem_filter.1 he).2.1 (by intro h; cases h)
    · exact absurd (Finset.mem_filter.1 he).2.2 (by intro h; cases h)

/-- The merging map `K_{ij} ↦ ∑_c x_{ij,c}`. -/
noncomputable def mergeK (M : Fin p → Fin p → ℕ) : KRing p →ₐ[ℤ] MvPolynomial (ParArc M) ℤ :=
  aeval fun ij => ∑ c : Fin (M ij.1 ij.2), X (⟨ij, c⟩ : ParArc M)

/-- The substitution `K ↦ U`, `Y ↦ -Z` from `ℤ[K][Y]` to the polynomials in the arc variables of `G_M`. -/
noncomputable def routSubst (M : Fin p → Fin p → ℕ) : KYRing p →+* MvPolynomial (ParArc M ⊕ (Fin p × Fin p)) ℤ :=
  eval₂Hom ((rename Sum.inl).toRingHom.comp (mergeK M).toRingHom) fun jk => -X (Sum.inr jk)

lemma coeff_routSubst (M : Fin p → Fin p → ℕ) (Q : KYRing p) :
    (routSubst M Q).coeff (onesExp _) =
      (-1) ^ (p ^ 2) * (mergeK M (Q.coeff (allOnesExp p))).coeff (onesExp _) := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  have hmon : ∀ N : Fin p × Fin p →₀ ℕ, routSubst M (monomial N (Q.coeff N)) =
      rename Sum.inl (mergeK M (Q.coeff N)) * rename Sum.inr ((-1) ^ N.degree * monomial N 1) := by
    intro N
    rw [routSubst, eval₂Hom_monomial]
    congr 1
    rw [map_mul, map_pow, map_neg, map_one, rename_monomial, monomial_eq, C_1, one_mul,
      Finsupp.prod_mapDomain_index_inj Sum.inr_injective, Finsupp.prod, Finsupp.prod, Finsupp.degree]
    have hneg : ∀ (y : Fin p × Fin p) (e : ℕ), (-X (Sum.inr y) : MvPolynomial (ParArc M ⊕ (Fin p × Fin p)) ℤ) ^ e =
        (-1) ^ e * X (Sum.inr y) ^ e := fun y e => by rw [neg_pow]
    simp only [hneg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  simp only [hmon, coeff_onesExp_rename_mul]
  have h3 : ∀ N : Fin p × Fin p →₀ ℕ, ((-1 : MvPolynomial (Fin p × Fin p) ℤ) ^ N.degree * monomial N 1).coeff
      (onesExp _) = if N = onesExp _ then (-1) ^ N.degree else 0 := by
    intro N
    rw [show (-1 : MvPolynomial (Fin p × Fin p) ℤ) ^ N.degree = C ((-1) ^ N.degree) by simp, coeff_C_mul,
      coeff_monomial]
    split_ifs <;> simp
  simp only [h3, mul_ite, mul_zero]
  rw [sum_ite_eq']
  have hdeg : (onesExp (Fin p × Fin p)).degree = p ^ 2 := by
    rw [Finsupp.degree_eq_sum]; simp [sq]
  split_ifs with h
  · rw [hdeg, mul_comm]; rfl
  · rw [show Q.coeff (allOnesExp p) = 0 from notMem_support_iff.1 h, map_zero]; simp

/-- **The cycle expansion for `G_M`**: `j(G_M; -a) = (-1)^{p^2} M! [K^M Y^J] det(I + KY)^a`. -/
theorem circuitPoly_routingGraph_eval (M : Fin p → Fin p → ℕ) (a : ℕ) :
    (routingGraph M).circuitPoly.eval (-(a : ℤ)) =
      (-1) ^ (p ^ 2) * (factM M : ℤ) * (((1 + Kgen p * Ygen p).det ^ a).coeff (allOnesExp p)).coeff (expK M) := by
  rw [← cycle_expansion, arcMat_routingGraph]
  have hblk : (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (MvPolynomial (ParArc M ⊕ (Fin p × Fin p)) ℤ)) -
      fromBlocks 0 (routU M) (routZ M) 0 = fromBlocks 1 (-routU M) (-routZ M) 1 := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [one_apply]
  have hK : (Kgen p).map (routSubst M) = routU M := by
    refine Matrix.ext fun i j => ?_
    simp [routSubst, Kgen, routU, mergeK]
  have hY : (Ygen p).map (routSubst M) = -routZ M := by
    refine Matrix.ext fun i j => ?_
    simp [routSubst, Ygen, routZ]
  have hψ : (1 + Kgen p * Ygen p).map (routSubst M) = 1 - routU M * routZ M := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, hK, hY,
      Matrix.mul_neg, sub_eq_add_neg]
  rw [hblk, det_fromBlocks_one₂₂, neg_mul_neg, ← hψ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_pow,
    coeff_routSubst, mergeK, coeff_onesExp_merge (fun ij : Fin p × Fin p => M ij.1 ij.2)]
  rw [factM, Fintype.prod_prod_type]
  push_cast
  ring_nf
  rfl

end RoutingIdentity


/-! ## Vanishing at `-p` and the free relabelling action -/

section RoutingCounts

open Matrix

/-- `D_n = 0` for odd `n ≥ 3`: exchanging two rows negates `det(X)^n` and fixes the monomial `∏ x_{ij}`. -/
theorem D_eq_zero_of_odd {n : ℕ} (hn : Odd n) (h3 : 2 ≤ n) : D n = 0 := by
  set τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hτ : τ ≠ 1 := by
    intro h; have := congrArg (fun σ : Equiv.Perm (Fin n) => σ ⟨0, by omega⟩) h
    simp [τ, Equiv.swap_apply_left, Fin.ext_iff] at this
  set Xm := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
  have hdet : rename (fun ij : Fin n × Fin n => (τ ij.1, ij.2)) Xm.det = -Xm.det := by
    rw [AlgHom.map_det]
    have : (rename (R := ℤ) fun ij : Fin n × Fin n => (τ ij.1, ij.2)).mapMatrix Xm = Xm.submatrix τ id := by
      ext i j; simp [Xm]
    rw [this, det_permute, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
  have hrn : (rename (fun ij : Fin n × Fin n => (τ ij.1, ij.2)) (Xm.det ^ n)).coeff (allOnesExp n) =
      ((-Xm.det) ^ n).coeff (allOnesExp n) := by rw [map_pow, hdet]
  rw [hn.neg_pow] at hrn
  have he : Finsupp.mapDomain (fun ij : Fin n × Fin n => (τ ij.1, ij.2)) (allOnesExp n) = allOnesExp n :=
    mapDomain_equiv_allOnesExp n (Equiv.prodCongr τ (Equiv.refl _))
  conv_lhs at hrn => rw [← he]
  have hinj : Function.Injective (fun ij : Fin n × Fin n => (τ ij.1, ij.2)) :=
    (Equiv.prodCongr τ (Equiv.refl (Fin n))).injective
  rw [coeff_rename_mapDomain _ hinj, coeff_neg] at hrn
  rw [D]
  linarith

/-- `[Y^J] det(I + KY)^p = 0` for odd primes: only the top-degree part `det(K)^p det(Y)^p` reaches `Y^J`, and
`D_p = 0`. -/
theorem coeff_det_one_add_pow_p (hp : p.Prime) (hp2 : p ≠ 2) :
    ((1 + Kgen p * Ygen p).det ^ p).coeff (allOnesExp p) = 0 := by
  set A := Kgen p * Ygen p
  have hJ : (allOnesExp p).degree = p * p := by rw [Finsupp.degree_eq_sum]; simp
  -- the coefficient of `t^{p^2}` in `det(I + tA)^p`
  have hgrade : gradeMap ((1 + A).det ^ p) =
      ((Polynomial.X : Polynomial (KYRing p)) • A.map Polynomial.C + (1 : Matrix (Fin p) (Fin p) (KYRing p)).map
        Polynomial.C).det ^ p := by
    rw [map_pow, AlgHom.map_det, AlgHom.mapMatrix_apply]
    congr 2
    refine Matrix.ext fun i j => ?_
    have hA : (A i j).IsHomogeneous 1 := by
      simp only [A, mul_apply, Kgen, Ygen]
      exact IsHomogeneous.sum _ _ _ fun l _ => by
        simpa using (isHomogeneous_C (Fin p × Fin p) (X (i, l) : KRing p)).mul (isHomogeneous_X (KRing p) (l, j))
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
    rw [gradeMap_of_isHomogeneous_one hA, mul_comm, add_comm]
    congr 1
    by_cases h : i = j
    · subst h; simp
    · simp [one_apply_ne h]
  have h1 := coeff_coeff_gradeMap ((1 + A).det ^ p) (p * p) (allOnesExp p)
  rw [ite_eq_left hJ, hgrade, show p * p = p * Fintype.card (Fin p) by simp,
    Polynomial.coeff_pow_of_natDegree_le (Polynomial.natDegree_det_X_add_C_le _ _),
    Polynomial.coeff_det_X_add_C_card] at h1
  rw [← h1, det_mul, mul_pow]
  have hK : (Kgen p).det = C (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det := by
    rw [show Kgen p = (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).map C from by ext i j; simp [Kgen],
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hY : (Ygen p).det = MvPolynomial.map (Int.castRingHom (KRing p))
      (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det := by
    rw [RingHom.map_det]; congr 1; ext i j; simp [Ygen]
  rw [hK, hY, ← map_pow, ← map_pow, coeff_C_mul, coeff_map]
  rw [show ((Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det ^ p).coeff (allOnesExp p) = D p from rfl,
    D_eq_zero_of_odd (hp.odd_of_ne_two hp2) hp.two_le, map_zero, mul_zero]

section FreeAction

/-- The relabellings of the parallel arcs of `G_M`. -/
abbrev ParGroup (M : Fin p → Fin p → ℕ) := ∀ ij : Fin p × Fin p, Equiv.Perm (Fin (M ij.1 ij.2))

/-- The permutation of the arcs of `G_M` belonging to a relabelling. -/
def arcPerm (M : Fin p → Fin p → ℕ) (g : ParGroup M) : Equiv.Perm (ParArc M ⊕ (Fin p × Fin p)) :=
  Equiv.sumCongr (Equiv.sigmaCongrRight g) (Equiv.refl _)

lemma arcPerm_mul (M : Fin p → Fin p → ℕ) (g h : ParGroup M) : arcPerm M (g * h) = arcPerm M g * arcPerm M h := by
  ext (⟨ij, c⟩ | x) <;> rfl

lemma arcPerm_one (M : Fin p → Fin p → ℕ) : arcPerm M 1 = 1 := by
  ext (⟨ij, c⟩ | x) <;> rfl

lemma tail_arcPerm (M : Fin p → Fin p → ℕ) (g : ParGroup M) (e : ParArc M ⊕ (Fin p × Fin p)) :
    (routingGraph M).tail (arcPerm M g e) = (routingGraph M).tail e := by
  rcases e with ⟨ij, c⟩ | x <;> rfl

lemma head_arcPerm (M : Fin p → Fin p → ℕ) (g : ParGroup M) (e : ParArc M ⊕ (Fin p × Fin p)) :
    (routingGraph M).head (arcPerm M g e) = (routingGraph M).head e := by
  rcases e with ⟨ij, c⟩ | x <;> rfl

/-- The routings with `k` cycles. -/
noncomputable def routSet (M : Fin p → Fin p → ℕ) (k : ℕ) : Finset (Equiv.Perm (ParArc M ⊕ (Fin p × Fin p))) :=
  (routingGraph M).transitionSystems.filter fun T => numCycles T = k

lemma conj_mem_routSet (M : Fin p → Fin p → ℕ) (k : ℕ) (g : ParGroup M) {T} (hT : T ∈ routSet M k) :
    arcPerm M g * T * (arcPerm M g)⁻¹ ∈ routSet M k := by
  rw [routSet, mem_filter, Multidigraph.mem_transitionSystems] at hT ⊢
  refine ⟨fun e => ?_, by rw [numCycles_conj, hT.2]⟩
  simp only [Equiv.Perm.mul_apply, tail_arcPerm, hT.1]
  rw [← head_arcPerm M g ((arcPerm M g)⁻¹ e)]
  congr 1
  exact (arcPerm M g).apply_symm_apply e

/-- The relabelling action on the routings with `k` cycles. -/
@[instance_reducible] def routAction (M : Fin p → Fin p → ℕ) (k : ℕ) : MulAction (ParGroup M) (routSet M k) where
  smul g T := ⟨arcPerm M g * T.1 * (arcPerm M g)⁻¹, conj_mem_routSet M k g T.2⟩
  one_smul T := Subtype.ext (by
    show arcPerm M 1 * T.1 * (arcPerm M 1)⁻¹ = T.1
    rw [arcPerm_one]; simp)
  mul_smul g h T := Subtype.ext (by
    show arcPerm M (g * h) * T.1 * (arcPerm M (g * h))⁻¹ =
      arcPerm M g * (arcPerm M h * T.1 * (arcPerm M h)⁻¹) * (arcPerm M g)⁻¹
    rw [arcPerm_mul, _root_.mul_inv_rev]; simp only [mul_assoc])

/-- The relabelling action is free: a routing maps every arc `u_i → v_j` to an arc `v_j → u_k`, and those are
fixed. -/
lemma routAction_free (M : Fin p → Fin p → ℕ) (k : ℕ) (g : ParGroup M) {T} (hT : T ∈ routSet M k)
    (h : arcPerm M g * T * (arcPerm M g)⁻¹ = T) : g = 1 := by
  rw [routSet, mem_filter, Multidigraph.mem_transitionSystems] at hT
  have hcomm : ∀ e, arcPerm M g (T e) = T (arcPerm M g e) := fun e => by
    have := congrArg (fun σ : Equiv.Perm _ => σ (arcPerm M g e)) h
    simpa [Equiv.Perm.mul_apply] using this
  funext ij
  ext c
  have hTe : ∃ y, T (Sum.inl ⟨ij, c⟩) = Sum.inr y := by
    have := hT.1 (Sum.inl ⟨ij, c⟩)
    rcases hx : T (Sum.inl ⟨ij, c⟩) with x | y
    · rw [hx] at this; cases this
    · exact ⟨y, rfl⟩
  obtain ⟨y, hy⟩ := hTe
  have h1 := hcomm (Sum.inl ⟨ij, c⟩)
  rw [hy, show arcPerm M g (Sum.inr y) = Sum.inr y from rfl, ← hy] at h1
  have h2 := T.injective h1
  have h3 : (arcPerm M g (Sum.inl ⟨ij, c⟩)) = Sum.inl ⟨ij, g ij c⟩ := rfl
  rw [h3] at h2
  have := Sum.inl_injective h2
  have h4 := eq_of_heq (Sigma.mk.inj_iff.1 this).2
  exact congrArg Fin.val h4.symm

lemma card_parGroup (M : Fin p → Fin p → ℕ) : Fintype.card (ParGroup M) = factM M := by
  rw [Fintype.card_pi, factM, Fintype.prod_prod_type]
  simp [Fintype.card_perm]

/-- `M! ∣ a_k(M)`: the relabellings of the parallel arcs act freely on the routings with `k` cycles. -/
theorem factM_dvd_aRout (M : Fin p → Fin p → ℕ) (k : ℕ) : (factM M : ℤ) ∣ aRout M k := by
  classical
  let _ := routAction M k
  have hfix : ∀ g : ParGroup M, Fintype.card (MulAction.fixedBy (routSet M k) g) =
      if g = 1 then (routSet M k).card else 0 := by
    intro g
    split_ifs with hg
    · subst hg
      rw [Fintype.card_subtype]
      simp only [MulAction.mem_fixedBy, one_smul]
      rw [Finset.filter_true_of_mem (fun _ _ => trivial), card_univ, Fintype.card_coe]
    · rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨T, hT⟩ => hg (routAction_free M k g T.2 ?_)⟩
      exact congrArg Subtype.val hT
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (ParGroup M) (routSet M k)
  rw [Finset.sum_congr rfl fun g _ => hfix g, sum_ite_eq', ite_eq_left (mem_univ _), card_parGroup] at hB
  rw [aRout, Multidigraph.coeff_circuitPoly]
  show ((factM M : ℕ) : ℤ) ∣ ((routSet M k).card : ℤ)
  exact Int.natCast_dvd_natCast.2 ⟨_, hB.trans (mul_comm _ _)⟩

end FreeAction

end RoutingCounts

/-! ## Eulerian circuits of the two-block graphs (BEST and matrix-tree theorems) -/

section RoutingBEST

open Matrix

/-- The number of arcs `v → w` of `G_M` is the value of the arc matrix at `x = 1`. -/
lemma card_arcs_routingGraph (M : Fin p → Fin p → ℕ) (v w : Fin p ⊕ Fin p) :
    (#(univ.filter fun e => (routingGraph M).tail e = v ∧ (routingGraph M).head e = w) : ℤ) =
      eval (fun _ => 1) (arcMat (routingGraph M) v w) := by
  rw [arcMat, map_sum]; simp

/-- The arc counts of `G_M`: `M_{ij}` arcs `u_i → v_j`, one arc `v_j → u_k`, no others. -/
lemma card_arcs_routingGraph' (M : Fin p → Fin p → ℕ) (v w : Fin p ⊕ Fin p) :
    (#(univ.filter fun e => (routingGraph M).tail e = v ∧ (routingGraph M).head e = w) : ℤ) =
      fromBlocks (0 : Matrix (Fin p) (Fin p) ℤ) (Matrix.of fun i j => (M i j : ℤ)) (Matrix.of fun _ _ => 1) 0 v w := by
  rw [card_arcs_routingGraph, arcMat_routingGraph]
  rcases v with i | j <;> rcases w with i' | j' <;> simp [routU, routZ]

lemma card_outArc_filter {V E : Type*} [Fintype E] [DecidableEq V] (G : Multidigraph V E) (v w : V) :
    #(univ.filter fun a : {e // G.tail e = v} => G.head a.1 = w) =
      #(univ.filter fun e => G.tail e = v ∧ G.head e = w) := by
  refine card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ⟨a.2, ha⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro e he; simp only [mem_filter, mem_univ, true_and] at he
    exact ⟨⟨e, he.1⟩, by simp [he.2], rfl⟩

lemma card_tail_eq_sum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Multidigraph V E) (v : V) :
    #(univ.filter fun e => G.tail e = v) = ∑ w, #(univ.filter fun e => G.tail e = v ∧ G.head e = w) := by
  rw [card_eq_sum_card_fiberwise (f := G.head) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun w _ => ?_
  congr 1; ext e; simp

lemma card_head_eq_sum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Multidigraph V E) (w : V) :
    #(univ.filter fun e => G.head e = w) = ∑ v, #(univ.filter fun e => G.tail e = v ∧ G.head e = w) := by
  rw [card_eq_sum_card_fiberwise (f := G.tail) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun v _ => ?_
  congr 1; ext e; simp [and_comm]

section Balanced

variable (M : Fin p → Fin p → ℕ) (hrow : ∀ i, ∑ j, M i j = p) (hcol : ∀ j, ∑ i, M i j = p)
include hrow hcol

omit hrow hcol in
lemma cnt_routing (v w : Fin p ⊕ Fin p) :
    (#(univ.filter fun e => (routingGraph M).tail e = v ∧ (routingGraph M).head e = w) : ℚ) =
      fromBlocks (0 : Matrix (Fin p) (Fin p) ℚ) (Matrix.of fun i j => (M i j : ℚ)) (Matrix.of fun _ _ => 1) 0 v w := by
  have := card_arcs_routingGraph' M v w
  have h2 := congrArg (Int.cast : ℤ → ℚ) this
  push_cast at h2
  rw [h2]
  rcases v with i | j <;> rcases w with i' | j' <;> simp

lemma outDeg_routing (v : Fin p ⊕ Fin p) :
    (#(univ.filter fun e => (routingGraph M).tail e = v) : ℚ) = p := by
  rw [card_tail_eq_sum, Nat.cast_sum]
  simp_rw [cnt_routing M]
  rcases v with i | j
  · simp [Fintype.sum_sum_type]; exact_mod_cast hrow i
  · simp [Fintype.sum_sum_type]

lemma inDeg_routing (w : Fin p ⊕ Fin p) :
    (#(univ.filter fun e => (routingGraph M).head e = w) : ℚ) = p := by
  rw [card_head_eq_sum, Nat.cast_sum]
  simp_rw [cnt_routing M]
  rcases w with i | j
  · simp [Fintype.sum_sum_type]
  · simp [Fintype.sum_sum_type]; exact_mod_cast hcol j

/-- `det(p I + J) = 2 p^p` for the all-ones `p × p` matrix `J`. -/
lemma det_smul_one_add_ones (hp : 0 < p) :
    ((p : ℚ) • (1 : Matrix (Fin p) (Fin p) ℚ) + Matrix.of fun _ _ => 1).det = 2 * (p : ℚ) ^ p := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have h : (p : ℚ) • (1 : Matrix (Fin p) (Fin p) ℚ) + (Matrix.of fun _ _ => 1) =
      (p : ℚ) • (1 + replicateCol Unit (fun _ : Fin p => (p : ℚ)⁻¹) * replicateRow Unit (fun _ : Fin p => (1 : ℚ))) := by
    ext i j
    simp [Matrix.mul_apply, replicateCol, replicateRow]
    rw [mul_add, mul_inv_cancel₀ hp']
  rw [h, det_smul, det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  simp [dotProduct, hp']
  ring

/-- The number of spanning arborescences of `G_M` towards any vertex is `p^{2p-2}` for balanced `M`. -/
theorem numArborescences_routing (hp : 0 < p) (r : Fin p ⊕ Fin p) :
    (routingGraph M).numArborescences r = p ^ (2 * p - 2) := by
  classical
  set G := routingGraph M
  have hloop : ∀ v (a : G.OutArc v), G.outHead v a ≠ v := by
    rintro v ⟨e, he⟩ h
    simp only [Multidigraph.outHead] at h
    rw [← he] at h
    rcases e with e | e <;> cases h
  have hcard : ∀ v, (Fintype.card (G.OutArc v) : ℚ) = p := fun v => by
    rw [Fintype.card_subtype]; exact outDeg_routing M hrow hcol v
  have hadj : ∀ v w, (#(univ.filter fun a : G.OutArc v => G.outHead v a = w) : ℚ) =
      fromBlocks (0 : Matrix (Fin p) (Fin p) ℚ) (Matrix.of fun i j => (M i j : ℚ)) (Matrix.of fun _ _ => 1) 0 v w :=
    fun v w => by rw [show G.outHead v = fun a => G.head a.1 from rfl, card_outArc_filter]; exact cnt_routing M v w
  have hbal : IsBalanced G.outHead := by
    intro w
    have h1 := hcard w
    have h2 : (∑ v, #(univ.filter fun a : G.OutArc v => G.outHead v a = w) : ℚ) = p := by
      rw [← inDeg_routing M hrow hcol w, card_head_eq_sum, Nat.cast_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [show G.outHead v = fun a => G.head a.1 from rfl, card_outArc_filter]
    exact_mod_cast h1.trans h2.symm
  set L := outLaplacian ℚ G.outHead
  have h1 : L *ᵥ 1 = 0 := outLaplacian_mulVec_one _
  have h2 : 1 ᵥ* L = 0 := one_vecMul_outLaplacian hbal
  have hτ : ∀ j, adjugate L j r = (G.numArborescences r : ℚ) := fun j =>
    (adjugate_apply_eq_of_rowSum_colSum h1 h2 j r r r).trans (adjugate_outLaplacian_apply_self _ r hloop)
  have hdet := det_add_ones_of_one_vecMul_eq_zero h2 r
  rw [Finset.sum_congr rfl fun j _ => hτ j, sum_const, card_univ, nsmul_eq_mul] at hdet
  have hblocks : L + (Matrix.of fun _ _ => (1 : ℚ)) = fromBlocks
      ((p : ℚ) • (1 : Matrix (Fin p) (Fin p) ℚ) + Matrix.of fun _ _ => 1)
      ((Matrix.of fun _ _ => (1 : ℚ)) - Matrix.of fun i j => (M i j : ℚ)) 0
      ((p : ℚ) • (1 : Matrix (Fin p) (Fin p) ℚ) + Matrix.of fun _ _ => 1) := by
    refine Matrix.ext fun v w => ?_
    rw [Matrix.add_apply]
    simp only [L, outLaplacian, adjMatrix, Matrix.sub_apply, diagonal_apply, of_apply, hcard, hadj]
    rcases v with i | j <;> rcases w with i' | j' <;> simp [one_apply]
    all_goals ring
  rw [hblocks, det_fromBlocks_zero₂₁, det_smul_one_add_ones M hrow hcol hp, Fintype.card_sum, Fintype.card_fin] at hdet
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have key : ((G.numArborescences r : ℕ) : ℚ) = ((p ^ (2 * p - 2) : ℕ) : ℚ) := by
    have e : (p : ℚ) ^ (2 * p) = (p : ℚ) ^ (2 * p - 2) * p ^ 2 := by
      rw [← pow_add]; congr 1; omega
    push_cast at hdet ⊢
    have : ((p : ℚ) + p) * (((p : ℚ) + p) * G.numArborescences r) = 4 * p ^ 2 * p ^ (2 * p - 2) := by
      rw [← hdet]; rw [show 2 * (p : ℚ) ^ p * (2 * p ^ p) = 4 * (p ^ p) ^ 2 by ring, ← pow_mul, mul_comm p 2, e]; ring
    have h4 : (4 * (p : ℚ) ^ 2) ≠ 0 := by positivity
    field_simp at this ⊢
    nlinarith [this]
  exact_mod_cast key

end Balanced

/-- A graph with a transition system has equal in- and out-degrees. -/
lemma card_head_eq_card_tail_of_mem {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : Multidigraph V E) {T : Equiv.Perm E} (hT : T ∈ G.transitionSystems) (v : V) :
    #(univ.filter fun e => G.head e = v) = #(univ.filter fun e => G.tail e = v) := by
  rw [Multidigraph.mem_transitionSystems] at hT
  refine card_bij (fun e _ => T e) ?_ (fun a _ b _ h => T.injective h) ?_
  · intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; rw [hT, he]
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    refine ⟨T.symm f, ?_, T.apply_symm_apply f⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← hT, T.apply_symm_apply, hf]

lemma deg_routing (M : Fin p → Fin p → ℕ) :
    (∀ i, (#(univ.filter fun e => (routingGraph M).tail e = Sum.inl i) : ℚ) = ∑ j, (M i j : ℚ)) ∧
    (∀ j, (#(univ.filter fun e => (routingGraph M).tail e = Sum.inr j) : ℚ) = p) ∧
    (∀ i, (#(univ.filter fun e => (routingGraph M).head e = Sum.inl i) : ℚ) = p) ∧
    (∀ j, (#(univ.filter fun e => (routingGraph M).head e = Sum.inr j) : ℚ) = ∑ i, (M i j : ℚ)) := by
  refine ⟨fun i => ?_, fun j => ?_, fun i => ?_, fun j => ?_⟩
  all_goals first
    | rw [card_tail_eq_sum, Nat.cast_sum]; simp_rw [cnt_routing M]; simp [Fintype.sum_sum_type]
    | rw [card_head_eq_sum, Nat.cast_sum]; simp_rw [cnt_routing M]; simp [Fintype.sum_sum_type]

/-- `a_1(M) = p^{2p-2} ((p-1)!)^{2p}` for balanced `M` (BEST theorem), and `0` otherwise. -/
theorem aRout_one (hp : 0 < p) (M : Fin p → Fin p → ℕ) :
    aRout M 1 = if (∀ i, ∑ j, M i j = p) ∧ (∀ j, ∑ i, M i j = p) then
      (p : ℤ) ^ (2 * p - 2) * ((p - 1)! : ℤ) ^ (2 * p) else 0 := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := deg_routing M
  split_ifs with hb
  · obtain ⟨hrow, hcol⟩ := hb
    have hout : ∀ v, (routingGraph M).outDeg v = p := fun v => by
      have := outDeg_routing M hrow hcol v; exact_mod_cast this
    have hin : ∀ v, (routingGraph M).inDeg v = p := fun v => by
      have := inDeg_routing M hrow hcol v; exact_mod_cast this
    have hE : (routingGraph M).IsEulerian := fun v => by rw [hin, hout]
    have hpos : ∀ v, 1 ≤ (routingGraph M).outDeg v := fun v => by rw [hout]; omega
    unfold aRout
    rw [← Multidigraph.numEulerianCircuits_eq_coeff,
      Multidigraph.numEulerianCircuits_eq hE hpos (Sum.inl ⟨0, hp⟩),
      numArborescences_routing M hrow hcol hp]
    simp only [hout, prod_const, card_univ, Fintype.card_sum, Fintype.card_fin]
    push_cast; ring_nf
  · unfold aRout
    rw [Multidigraph.coeff_circuitPoly]
    norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    intro T hT _
    apply hb
    have hdeg := card_head_eq_card_tail_of_mem (routingGraph M) hT
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have e1 := congrArg (Nat.cast : ℕ → ℚ) (hdeg (Sum.inl i))
      rw [h3, h1] at e1
      exact_mod_cast e1.symm
    · have e1 := congrArg (Nat.cast : ℕ → ℚ) (hdeg (Sum.inr j))
      rw [h4, h2] at e1
      exact_mod_cast e1

lemma factM_dvd_factorial_pow (M : Fin p → Fin p → ℕ) (hrow : ∀ i, ∑ j, M i j = p) : factM M ∣ (p !) ^ p := by
  calc factM M = ∏ i, ∏ j, (M i j)! := rfl
    _ ∣ ∏ _i : Fin p, p ! := prod_dvd_prod_of_dvd _ _ fun i _ => by
        have := Nat.prod_factorial_dvd_factorial_sum univ (fun j => M i j)
        rwa [hrow i] at this
    _ = (p !) ^ p := by rw [prod_const, card_univ, Fintype.card_fin]

lemma aRout_zero (M : Fin p → Fin p → ℕ) (hp : 0 < p) : aRout M 0 = 0 := by
  unfold aRout
  rw [Multidigraph.coeff_circuitPoly]
  norm_cast
  rw [card_eq_zero, filter_eq_empty_iff]
  intro T _ hT
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid T)) :=
    ⟨Quotient.mk _ (Sum.inr (⟨0, hp⟩, ⟨0, hp⟩))⟩
  have : 0 < numCycles T := by
    rw [numCycles]
    exact Nat.card_pos
  omega

end RoutingBEST

/-- **Lemma 4.5** (routings). For every exponent matrix `M`: `M! ∣ a_k(M)` for all `k`; `b_1(M) = a_1(M)/M!` is
divisible by `p^{p-2}`; and `[K^M] A ≡ 4 p^3 b_3(M) (mod p^4)`. -/
theorem routings (hp : p.Prime) (hp5 : 5 ≤ p) (M : Fin p → Fin p → ℕ) :
    (∀ k, (factM M : ℤ) ∣ aRout M k) ∧ (p : ℤ) ^ (p - 2) ∣ aRout M 1 / factM M ∧
      (srcA p).coeff (expK M) ≡ 4 * (p : ℤ) ^ 3 * (aRout M 3 / factM M) [ZMOD (p : ℤ) ^ 4] := by
  have hfac0 : (factM M : ℤ) ≠ 0 := by
    rw [factM]; push_cast
    exact prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => by positivity
  -- the divisibility of `b_1`
  have hb1 : (p : ℤ) ^ (p - 2) ∣ aRout M 1 / factM M := by
    rw [aRout_one hp.pos M]
    split_ifs with hb
    · obtain ⟨q, hq⟩ := factM_dvd_factorial_pow M hb.1
      have hfact : (p ! : ℤ) = p * ((p - 1)! : ℤ) := by
        rw [← Nat.mul_factorial_pred hp.pos.ne']; push_cast; ring
      have e : (p : ℤ) ^ (2 * p - 2) * ((p - 1)! : ℤ) ^ (2 * p) =
          factM M * ((p : ℤ) ^ (p - 2) * ((p - 1)! : ℤ) ^ p * q) := by
        have hq' : ((p ! : ℕ) : ℤ) ^ p = (factM M : ℤ) * q := by exact_mod_cast hq
        rw [hfact, mul_pow] at hq'
        have h2 : (p : ℤ) ^ (2 * p - 2) = (p : ℤ) ^ (p - 2) * (p : ℤ) ^ p := by
          rw [← pow_add]; congr 1; omega
        rw [h2, show 2 * p = p + p by ring, pow_add]
        linear_combination ((p : ℤ) ^ (p - 2) * ((p - 1)! : ℤ) ^ p) * hq'
      rw [e, Int.mul_ediv_cancel_left _ hfac0]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _
    · simp
  refine ⟨factM_dvd_aRout M, hb1, ?_⟩
  -- the polynomial `B_M(t) = ∑ b_k t^k`
  obtain ⟨P, hP⟩ := (Polynomial.C_dvd_iff_dvd_coeff (factM M : ℤ) (routingGraph M).circuitPoly).2
    (fun k => factM_dvd_aRout M k)
  have hPc : ∀ k, P.coeff k = aRout M k / factM M := fun k => by
    unfold aRout; rw [hP, Polynomial.coeff_C_mul, Int.mul_ediv_cancel_left _ hfac0]
  have hPe : ∀ a : ℕ, P.eval (-(a : ℤ)) =
      (-1) ^ (p ^ 2) * (((1 + Kgen p * Ygen p).det ^ a).coeff (allOnesExp p)).coeff (expK M) := fun a => by
    have := circuitPoly_routingGraph_eval M a
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C] at this
    apply mul_left_cancel₀ hfac0
    rw [this]; ring
  have hodd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
  have hroot : P.eval (-(p : ℤ)) = 0 := by
    rw [hPe p, coeff_det_one_add_pow_p hp (by omega)]; simp
  have h2p : P.eval (-2 * (p : ℤ)) = -(srcA p).coeff (expK M) := by
    rw [show -2 * (p : ℤ) = -((2 * p : ℕ) : ℤ) by push_cast; ring, hPe, hodd.neg_one_pow, srcA]; ring
  have h0 : P.coeff 0 = 0 := by rw [hPc, aRout_zero M hp.pos]; simp
  have h1 : (p : ℤ) * P.coeff 1 ∈ Ideal.span {(p : ℤ) ^ 4} := by
    rw [Ideal.mem_span_singleton, hPc]
    obtain ⟨c, hc⟩ := hb1
    rw [hc]
    exact ⟨p ^ (p - 2 - 3) * c, by
      rw [show (p : ℤ) * ((p : ℤ) ^ (p - 2) * c) = (p : ℤ) ^ (p - 1) * c by
        rw [← mul_assoc, ← pow_succ']; congr 2; omega]
      rw [show p - 1 = 4 + (p - 2 - 3) by omega, pow_add]; ring⟩
  have hk : ∀ k, 4 ≤ k → (p : ℤ) ^ k * P.coeff k ∈ Ideal.span {(p : ℤ) ^ 4} := fun k hk => by
    rw [Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ hk) _
  have h3 := three_cycles P (p : ℤ) 4 h0 hroot h1 hk
  rw [h2p, hPc, Ideal.mem_span_singleton] at h3
  rw [Int.modEq_iff_dvd]
  convert h3 using 1
  ring


/-- `p^3 ∣ A` coefficientwise. -/
theorem srcA_coeffDvd (hp : p.Prime) (hp5 : 5 ≤ p) : CoeffDvd ((p : ℤ) ^ 3) (srcA p) := by
  intro m
  have h := (routings hp hp5 (fun i j => m (i, j))).2.2
  have hm : expK (fun i j => m (i, j)) = m := by ext ij; rfl
  rw [hm] at h
  set b := aRout (fun i j => m (i, j)) 3 / factM (fun i j => m (i, j))
  have h1 : (p : ℤ) ^ 4 ∣ (srcA p).coeff m - 4 * (p : ℤ) ^ 3 * b := (Int.ModEq.dvd h.symm)
  have h1' : (p : ℤ) ^ 3 ∣ (srcA p).coeff m - 4 * (p : ℤ) ^ 3 * b :=
    (pow_dvd_pow (p : ℤ) (by norm_num : 3 ≤ 4)).trans h1
  have h2 : (p : ℤ) ^ 3 ∣ 4 * (p : ℤ) ^ 3 * b := ⟨4 * b, by ring⟩
  simpa using dvd_add h1' h2

/-- Equation (4.2) with denominators cleared: `det(K)^{p^2} B(K) = det(K)^{2p} A(adj K)` for the generic `K`. -/
lemma det_pow_mul_srcB :
    (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det ^ (p ^ 2) * srcB p =
      (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det ^ (2 * p) *
        aeval (fun ij => (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).adjugate ij.1 ij.2) (srcA p) := by
  have hinj : Function.Injective (algebraMap (KRing p) (FractionRing (KRing p))) := IsFractionRing.injective _ _
  have hdet' : ((Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).map (algebraMap (KRing p) (FractionRing (KRing p)))).det =
      algebraMap (KRing p) (FractionRing (KRing p)) (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det :=
    (RingHom.map_det _ _).symm
  have hι0 : algebraMap (KRing p) (FractionRing (KRing p)) (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (Matrix.det_mvPolynomialX_ne_zero _ _)
  have hunit : IsUnit ((Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).map
      (algebraMap (KRing p) (FractionRing (KRing p)))).det := by
    rw [hdet']; exact hι0.isUnit
  have hadj : ((Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).map (algebraMap (KRing p) (FractionRing (KRing p)))).adjugate =
      (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).adjugate.map (algebraMap (KRing p) (FractionRing (KRing p))) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  have hinv : ((Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).map (algebraMap (KRing p) (FractionRing (KRing p))))⁻¹ =
      (algebraMap (KRing p) (FractionRing (KRing p)) (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).det)⁻¹ •
        (Matrix.mvPolynomialX (Fin p) (Fin p) ℤ).adjugate.map (algebraMap (KRing p) (FractionRing (KRing p))) := by
    rw [Matrix.inv_def, hdet', Ring.inverse_eq_inv', hadj]
  have key := srcB_eq _ hunit
  rw [aeval_map_mvPolynomialX, hinv, srcA_smul, aeval_map_ringHom, hdet'] at key
  set K := Matrix.mvPolynomialX (Fin p) (Fin p) ℤ
  apply hinj
  rw [map_mul, map_mul, map_pow, map_pow, key, inv_pow]
  field_simp

/-- `p^3 ∣ B` coefficientwise (by equation (4.2) and Gauss's lemma). -/
theorem srcB_coeffDvd (hp : p.Prime) (hp5 : 5 ≤ p) : CoeffDvd ((p : ℤ) ^ 3) (srcB p) := by
  set K := Matrix.mvPolynomialX (Fin p) (Fin p) ℤ
  rw [coeffDvd_iff_le_pContent hp]
  have h1 := pContent_mul hp (K.det ^ (p ^ 2)) (srcB p)
  rw [det_pow_mul_srcB, pContent_mul hp, pContent_pow hp, pContent_pow hp, pContent_det_mvPolynomialX hp, mul_zero,
    mul_zero, zero_add, zero_add] at h1
  rw [← h1]
  exact (coeffDvd_iff_le_pContent hp _ 3).1 (coeffDvd_aeval (srcA_coeffDvd hp hp5) _)

/-- `p^3 ∣ Ξ` coefficientwise: the first statement of Proposition 4.2. -/
theorem Xi_coeffDvd (hp : p.Prime) (hp5 : 5 ≤ p) : CoeffDvd ((p : ℤ) ^ 3) (Xi p) := by
  intro m
  rw [Xi, coeff_sub]
  exact dvd_sub (srcA_coeffDvd hp hp5 m) (srcB_coeffDvd hp hp5 m)

end AlonTarsiTwoP
