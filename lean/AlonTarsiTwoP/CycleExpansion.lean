/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiTwoP.Fock
import AlonTarsiOrders.CircuitDet

/-!
# The cycle expansion of the determinant

For a finite directed multigraph `G` (loops and parallel arcs allowed) with arc variables `x_e` let `X_G` be the
matrix `(X_G)_{vw} = ∑_{e : v → w} x_e` (`arcMat`). The cycle expansion says that for every `a ∈ ℕ` the coefficient
of the product of all arc variables in `det(I - X_G)^a` is `j(G; -a)`, the circuit partition polynomial (the routings
of `G` counted by their number of cycles) at `-a`. In the paper this is the identity
`J(t) = [x^E] det(I - X)^{-t}`, used for `Γ_{p,m}` in Section 3.2 and for the two-block graphs `G_M` in Lemma 4.5.

* `cycle_expansion`: the statement for an arbitrary multidigraph. The proof subdivides every arc (`subdivGraph`,
  `circuitPoly_subdiv`), which makes the graph a loopless subdigraph of `K_n^*`, and applies `coeff_det_pow` of the
  copied library `AlonTarsiOrders.CircuitDet`; the determinant of the subdivision is computed by a Schur complement
  (`killCompl_arcMatrix_submatrix`, `det_fromBlocks_one₂₂`), and the substitution `x_e ↦ y_e z_e` does not change the
  multilinear coefficient (`coeff_onesExp_aeval_mul`).
* `det_one_sub_blockCyclic`: `det(1 - C) = det(1 - X_0 X_1 ⋯ X_{m-1})` for the block-cyclic matrix `C` with the
  blocks `X_i` in the positions `(i, i + 1 mod m)` (by Schur complements, `det_pathMat`).
-/

namespace AlonTarsiTwoP

open Finset AlonTarsiOrders Equiv

section Subdivision

variable {E : Type*}

/-- The transition system of the subdivided graph belonging to `T`: `inl e ↦ inr e`, `inr e ↦ inl (T e)`. -/
def subPerm (T : Perm E) : Perm (E ⊕ E) := (Equiv.sumCongr (Equiv.refl E) T).trans (Equiv.sumComm E E)

@[simp] lemma subPerm_inl (T : Perm E) (e : E) : subPerm T (Sum.inl e) = Sum.inr e := rfl
@[simp] lemma subPerm_inr (T : Perm E) (e : E) : subPerm T (Sum.inr e) = Sum.inl (T e) := rfl

lemma subPerm_sq (T : Perm E) : subPerm T ^ 2 = Equiv.sumCongr T T := by
  ext x; rcases x with e | e <;> simp [sq]

lemma subPerm_zpow_two (T : Perm E) (k : ℤ) : subPerm T ^ (2 * k) = Equiv.sumCongr (T ^ k) (T ^ k) := by
  rw [zpow_mul, zpow_two, ← sq, subPerm_sq]
  have := map_zpow (Equiv.Perm.sumCongrHom E E) (T, T) k
  simp only [Equiv.Perm.sumCongrHom_apply, Prod.pow_def] at this
  exact this.symm

lemma sameCycle_subPerm_of {T : Perm E} {x y : E} (h : T.SameCycle x y) :
    (subPerm T).SameCycle (Sum.inl x) (Sum.inl y) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k, by rw [subPerm_zpow_two]; simp [hk]⟩

lemma sameCycle_of_subPerm {T : Perm E} {a b : E ⊕ E} (h : (subPerm T).SameCycle a b) :
    T.SameCycle (Sum.elim id id a) (Sum.elim id id b) := by
  obtain ⟨k, hk⟩ := h
  have hk2 : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  have hr : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
  rw [hk2, zpow_add, Perm.mul_apply, subPerm_zpow_two] at hk
  rcases hr with hr | hr <;> rw [hr] at hk
  · rw [zpow_zero, Perm.one_apply] at hk
    rw [← hk]
    rcases a with e | e <;> exact ⟨k / 2, by simp⟩
  · rw [zpow_one] at hk
    rw [← hk]
    rcases a with e | e
    · exact ⟨k / 2, by simp⟩
    · refine ⟨k / 2 + 1, ?_⟩
      simp [zpow_add, Perm.mul_apply]

/-- Subdividing every arc does not change the number of closed trails. -/
lemma numCycles_subPerm (T : Perm E) : numCycles (subPerm T) = numCycles T := by
  unfold numCycles
  refine Nat.card_congr
    { toFun := Quotient.map' (Sum.elim id id) fun a b h => sameCycle_of_subPerm h
      invFun := Quotient.map' Sum.inl fun x y h => sameCycle_subPerm_of h
      left_inv := fun q => ?_
      right_inv := fun q => ?_ }
  · induction q using Quotient.inductionOn' with
    | h a =>
      simp only [Quotient.map'_mk'']
      apply Quotient.sound'
      rcases a with e | e
      · exact Perm.SameCycle.refl _ _
      · exact ⟨1, by simp⟩
  · induction q using Quotient.inductionOn' with
    | h x => simp only [Quotient.map'_mk'']; rfl

variable {V : Type*}

/-- The subdivision of a multidigraph: every arc `e : u → v` is replaced by `u → w_e → v`. -/
def subdivGraph (G : Multidigraph V E) : Multidigraph (V ⊕ E) (E ⊕ E) where
  tail x := Sum.elim (fun e => Sum.inl (G.tail e)) (fun e => Sum.inr e) x
  head x := Sum.elim (fun e => Sum.inr e) (fun e => Sum.inl (G.head e)) x

variable [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Subdividing every arc does not change the circuit partition polynomial. -/
theorem circuitPoly_subdiv (G : Multidigraph V E) : (subdivGraph G).circuitPoly = G.circuitPoly := by
  rw [Multidigraph.circuitPoly, Multidigraph.circuitPoly]
  symm
  refine sum_bij (fun T _ => subPerm T) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Multidigraph.mem_transitionSystems] at hT ⊢
    rintro (e | e)
    · rfl
    · simp [subdivGraph, hT e]
  · intro T1 _ T2 _ h
    ext e
    have := congrArg (fun σ : Perm (E ⊕ E) => σ (Sum.inr e)) h
    simpa using this
  · intro T' hT'
    rw [Multidigraph.mem_transitionSystems] at hT'
    -- `T'` sends `inr e` to an `inl`
    have hinl : ∀ e, ∃ f, T' (Sum.inr e) = Sum.inl f := fun e => by
      have := hT' (Sum.inr e)
      rcases h : T' (Sum.inr e) with f | f
      · exact ⟨f, rfl⟩
      · rw [h] at this; simp [subdivGraph] at this
    have hinr : ∀ e, T' (Sum.inl e) = Sum.inr e := fun e => by
      have := hT' (Sum.inl e)
      rcases h : T' (Sum.inl e) with f | f
      · rw [h] at this; simp [subdivGraph] at this
      · rw [h] at this; simp [subdivGraph] at this; rw [this]
    set t : E → E := fun e => Sum.elim id id (T' (Sum.inr e))
    have ht : ∀ e, T' (Sum.inr e) = Sum.inl (t e) := fun e => by
      obtain ⟨f, hf⟩ := hinl e; simp [t, hf]
    have htinj : Function.Injective t := fun e1 e2 h => by
      have : T' (Sum.inr e1) = T' (Sum.inr e2) := by rw [ht, ht, h]
      exact Sum.inr_injective (T'.injective this)
    set T := Equiv.ofBijective t (Finite.injective_iff_bijective.1 htinj)
    refine ⟨T, ?_, ?_⟩
    · rw [Multidigraph.mem_transitionSystems]
      intro e
      have := hT' (Sum.inr e)
      rw [ht] at this
      simpa [subdivGraph, T] using this
    · ext x
      rcases x with e | e
      · simp [hinr]
      · simp [ht, T]
  · intro T _
    rw [numCycles_subPerm]

end Subdivision

section CoeffLemmas

open MvPolynomial

/-- The coefficients of `killCompl`. -/
lemma coeff_killCompl {σ τ R : Type*} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial τ R) (m : σ →₀ ℕ) : (killCompl hf P).coeff m = P.coeff (m.mapDomain f) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  simp only [killCompl_monomial]
  rw [sum_eq_single (m.mapDomain f)]
  · rw [ite_eq_left, coeff_monomial, ite_eq_left]
    · exact Finsupp.comapDomain_mapDomain f hf m
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (by exact hx))
      exact ⟨y, rfl⟩
  · intro s _ hs
    split_ifs with hsub
    · rw [coeff_monomial, ite_eq_right]
      intro h
      apply hs
      rw [← h, Finsupp.mapDomain_comapDomain f hf s hsub]
    · rfl
  · intro h
    rw [notMem_support_iff.1 h]
    split_ifs <;> simp

/-- Substituting `x_e ↦ y_e z_e`: the multilinear coefficient is unchanged. -/
lemma coeff_onesExp_aeval_mul {E : Type*} [Fintype E] (Q : MvPolynomial E ℤ) :
    (aeval (fun e => (X (Sum.inl e) * X (Sum.inr e) : MvPolynomial (E ⊕ E) ℤ)) Q).coeff (onesExp (E ⊕ E)) =
      Q.coeff (onesExp E) := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  have hmon : ∀ n : E →₀ ℕ, aeval (fun e => (X (Sum.inl e) * X (Sum.inr e) : MvPolynomial (E ⊕ E) ℤ))
      (monomial n (Q.coeff n)) = monomial (n.mapDomain Sum.inl + n.mapDomain Sum.inr) (Q.coeff n) := by
    intro n
    rw [aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq]
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [monomial_eq]
    congr 1
    rw [Finsupp.prod_add_index (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add])]
    rfl
  simp only [hmon, coeff_monomial, mapDomain_add_eq_onesExp_iff, and_self]
  rw [sum_eq_single (onesExp E)]
  · simp
  · intro n _ hn; simp [hn]
  · intro h; simp [notMem_support_iff.1 h]

end CoeffLemmas

section CycleExpansion

open MvPolynomial Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The arc matrix `X_{vw} = ∑_{e : v → w} x_e` of a multidigraph. -/
noncomputable def arcMat (G : Multidigraph V E) : Matrix V V (MvPolynomial E ℤ) :=
  fun v w => ∑ e ∈ univ.filter (fun e => G.tail e = v ∧ G.head e = w), X e

/-- The arcs of the subdivision as arcs of `K_n^*`, `n = |V| + |E|`. -/
noncomputable def subArc (G : Multidigraph V E) (x : E ⊕ E) : StarArc (Fintype.card (V ⊕ E)) :=
  ⟨((Fintype.equivFin (V ⊕ E)) ((subdivGraph G).tail x), (Fintype.equivFin (V ⊕ E)) ((subdivGraph G).head x)), by
    rcases x with e | e <;> simp [subdivGraph]⟩

omit [DecidableEq V] [DecidableEq E] in
lemma subArc_injective (G : Multidigraph V E) : Function.Injective (subArc G) := by
  intro x y h
  have h1 := congrArg (fun a : StarArc _ => a.1.1) h
  have h2 := congrArg (fun a : StarArc _ => a.1.2) h
  simp only [subArc, EmbeddingLike.apply_eq_iff_eq] at h1 h2
  rcases x with e | e <;> rcases y with f | f <;> simp_all [subdivGraph]

omit [DecidableEq V] [DecidableEq E] in
lemma killCompl_X_subArc (G : Multidigraph V E) (x : E ⊕ E) :
    killCompl (subArc_injective G) (X (subArc G x) : MvPolynomial _ ℤ) = X x := by
  have := killCompl_rename_app (R := ℤ) (subArc_injective G) (X x)
  rwa [rename_X] at this

omit [DecidableEq V] [DecidableEq E] in
lemma killCompl_X_of_not (G : Multidigraph V E) {s : StarArc (Fintype.card (V ⊕ E))}
    (hs : ∀ x, subArc G x ≠ s) : killCompl (subArc_injective G) (X s : MvPolynomial _ ℤ) = 0 := by
  rw [killCompl, aeval_X, dite_eq_right]
  rintro ⟨x, hx⟩
  exact hs x hx

/-- The block `V × E` of the arc matrix of the subdivision: the arcs `v → w_e`. -/
noncomputable def subU (G : Multidigraph V E) : Matrix V E (MvPolynomial (E ⊕ E) ℤ) :=
  Matrix.of fun v e => if G.tail e = v then X (Sum.inl e) else 0

/-- The block `E × V` of the arc matrix of the subdivision: the arcs `w_e → w`. -/
noncomputable def subW (G : Multidigraph V E) : Matrix E V (MvPolynomial (E ⊕ E) ℤ) :=
  Matrix.of fun e w => if G.head e = w then X (Sum.inr e) else 0

/-- The four blocks of the arc matrix of the subdivision. -/
lemma killCompl_arcMatrix_submatrix (G : Multidigraph V E) :
    ((killCompl (R := ℤ) (subArc_injective G)).mapMatrix (1 - arcMatrix (Fintype.card (V ⊕ E)))).submatrix
        (Fintype.equivFin (V ⊕ E)) (Fintype.equivFin (V ⊕ E)) =
      fromBlocks 1 (-subU G) (-subW G) 1 := by
  set eq := Fintype.equivFin (V ⊕ E)
  have harc : ∀ a b : V ⊕ E, (killCompl (R := ℤ) (subArc_injective G)) (arcMatrix _ (eq a) (eq b)) =
      if h : ∃ x, (subdivGraph G).tail x = a ∧ (subdivGraph G).head x = b then X h.choose else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have : ¬ ∃ x, (subdivGraph G).tail x = a ∧ (subdivGraph G).head x = a := by
        rintro ⟨x, h1, h2⟩; rcases x with e | e <;> simp [subdivGraph] at h1 h2 <;> subst h1 <;> simp at h2
      rw [dite_eq_right this]; simp [arcMatrix]
    · have hne : eq a ≠ eq b := fun h => hab (eq.injective h)
      simp only [arcMatrix, Matrix.of_apply, dite_eq_right hne]
      split_ifs with h
      · have hx : subArc G h.choose = ⟨(eq a, eq b), hne⟩ := by
          apply Subtype.ext; simp only [subArc, h.choose_spec.1, h.choose_spec.2]; rfl
        rw [← hx, killCompl_X_subArc]
      · apply killCompl_X_of_not
        intro x hx
        apply h
        refine ⟨x, ?_, ?_⟩
        · exact (Fintype.equivFin (V ⊕ E)).injective (congrArg (fun s : StarArc _ => s.1.1) hx)
        · exact (Fintype.equivFin (V ⊕ E)).injective (congrArg (fun s : StarArc _ => s.1.2) hx)
  have huniq : ∀ x y : E ⊕ E, (subdivGraph G).tail x = (subdivGraph G).tail y →
      (subdivGraph G).head x = (subdivGraph G).head y → x = y := fun x y h1 h2 =>
    subArc_injective G (Subtype.ext (by simp only [subArc, h1, h2]))
  have hentry : ∀ a b : V ⊕ E,
      ((killCompl (R := ℤ) (subArc_injective G)).mapMatrix (1 - arcMatrix (Fintype.card (V ⊕ E)))).submatrix
        eq eq a b = (if a = b then 1 else 0) -
          if h : ∃ x, (subdivGraph G).tail x = a ∧ (subdivGraph G).head x = b then X h.choose else 0 := by
    intro a b
    rw [submatrix_apply, AlgHom.mapMatrix_apply, map_apply, Matrix.sub_apply, map_sub, harc, one_apply]
    congr 1
    by_cases h : a = b
    · subst h; simp
    · rw [ite_eq_right (fun h' => h (eq.injective h')), ite_eq_right h, map_zero]
  refine Matrix.ext fun i j => ?_
  rcases i with v | e <;> rcases j with w | f
  · rw [hentry, dite_eq_right (by rintro ⟨x, h1, h2⟩; rcases x with e | e <;> simp [subdivGraph] at h1 h2),
      fromBlocks_apply₁₁, one_apply, sub_zero]
    by_cases h : v = w
    · subst h; simp
    · rw [ite_eq_right (fun h' => h (Sum.inl_injective h')), ite_eq_right h]
  · rw [hentry]
    simp only [reduceCtorEq, ite_false, zero_sub, fromBlocks_apply₁₂, Matrix.neg_apply, subU, of_apply]
    by_cases ht : G.tail f = v
    · have hex : ∃ x, (subdivGraph G).tail x = Sum.inl v ∧ (subdivGraph G).head x = Sum.inr f :=
        ⟨Sum.inl f, by simp [subdivGraph, ht]⟩
      rw [dite_eq_left hex, ite_eq_left ht, huniq hex.choose (Sum.inl f) (by rw [hex.choose_spec.1]; simp [subdivGraph, ht])
        (by rw [hex.choose_spec.2]; rfl)]
    · rw [dite_eq_right, ite_eq_right ht, neg_zero]
      rintro ⟨x, h1, h2⟩
      rcases x with e | e <;> simp [subdivGraph] at h1 h2
      exact ht (h2 ▸ h1)
  · rw [hentry]
    simp only [reduceCtorEq, ite_false, zero_sub, fromBlocks_apply₂₁, Matrix.neg_apply, subW, of_apply]
    by_cases ht : G.head e = w
    · have hex : ∃ x, (subdivGraph G).tail x = Sum.inr e ∧ (subdivGraph G).head x = Sum.inl w :=
        ⟨Sum.inr e, by simp [subdivGraph, ht]⟩
      rw [dite_eq_left hex, ite_eq_left ht, huniq hex.choose (Sum.inr e) (by rw [hex.choose_spec.1]; rfl)
        (by rw [hex.choose_spec.2]; simp [subdivGraph, ht])]
    · rw [dite_eq_right, ite_eq_right ht, neg_zero]
      rintro ⟨x, h1, h2⟩
      rcases x with e' | e' <;> simp [subdivGraph] at h1 h2
      exact ht (h1 ▸ h2)
  · rw [hentry, dite_eq_right (by rintro ⟨x, h1, h2⟩; rcases x with e | e <;> simp [subdivGraph] at h1 h2),
      fromBlocks_apply₂₂, one_apply, sub_zero]
    by_cases h : e = f
    · subst h; simp
    · rw [ite_eq_right (fun h' => h (Sum.inr_injective h')), ite_eq_right h]

omit [Fintype V] [DecidableEq E] in
lemma subU_mul_subW (G : Multidigraph V E) :
    subU G * subW G = (arcMat G).map (aeval fun e => (X (Sum.inl e) * X (Sum.inr e) : MvPolynomial (E ⊕ E) ℤ)) := by
  refine Matrix.ext fun v w => ?_
  rw [mul_apply, map_apply, arcMat, map_sum, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [subU, subW, of_apply, aeval_X]
  by_cases h1 : G.tail e = v <;> by_cases h2 : G.head e = w <;> simp [h1, h2]

/-- **The cycle expansion of the determinant** for an arbitrary finite multidigraph (loops and parallel arcs
allowed): for every `a ∈ ℕ`, the coefficient of the product of all arc variables in `det(I - X_G)^a` is
`j(G; -a)`, where `(X_G)_{vw} = ∑_{e : v → w} x_e`. The proof subdivides every arc and applies the corresponding
statement for subdigraphs of `K_n^*` (`coeff_det_pow`). -/
theorem cycle_expansion (G : Multidigraph V E) (a : ℕ) :
    ((1 - arcMat G).det ^ a).coeff (onesExp E) = G.circuitPoly.eval (-(a : ℤ)) := by
  classical
  have hinj := subArc_injective G
  set F : Finset (StarArc (Fintype.card (V ⊕ E))) := univ.map ⟨subArc G, hinj⟩ with hF
  have hA : (subStar _ F).circuitPoly = (subdivGraph G).circuitPoly := by
    let ε : E ⊕ E ≃ F := Equiv.ofBijective (fun x => ⟨subArc G x, mem_map_of_mem _ (mem_univ x)⟩)
      ⟨fun x y h => hinj (congrArg Subtype.val h), fun y => by
        obtain ⟨x, -, hx⟩ := mem_map.1 y.2
        exact ⟨x, Subtype.ext hx⟩⟩
    exact Multidigraph.circuitPoly_congr (G := subdivGraph G) (G' := subStar _ F)
      (f := Fintype.equivFin (V ⊕ E)) (Fintype.equivFin _).injective ε (fun x => rfl) (fun x => rfl)
  rw [← circuitPoly_subdiv G, ← hA, ← coeff_det_pow F a]
  have hexp : (onesExp (E ⊕ E)).mapDomain (subArc G) = arcExponent F := by
    ext s
    rw [arcExponent_apply]
    by_cases hs : s ∈ F
    · obtain ⟨x, -, rfl⟩ := mem_map.1 hs
      rw [ite_eq_left hs]
      exact (Finsupp.mapDomain_apply_of_injective hinj _ x).trans rfl
    · rw [ite_eq_right hs, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, rfl⟩
      exact hs (mem_map_of_mem _ (mem_univ x))
  rw [← hexp, ← coeff_killCompl hinj, map_pow, AlgHom.map_det,
    ← det_submatrix_equiv_self (Fintype.equivFin (V ⊕ E)), killCompl_arcMatrix_submatrix, det_fromBlocks_one₂₂,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, subU_mul_subW, ← coeff_onesExp_aeval_mul, map_pow, AlgHom.map_det, AlgHom.mapMatrix_apply,
    Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]

end CycleExpansion


section BlockCyclic

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The block matrix with `1` on the diagonal, `-X_i` in the block `(i, i+1)` and `-Y` in the block `(m-1, 0)`. -/
def pathMat (m : ℕ) (X : ℕ → Matrix n n R) (Y : Matrix n n R) : Matrix (Fin m × n) (Fin m × n) R :=
  fun ia jb => (if ia.1 = jb.1 then (1 : Matrix n n R) ia.2 jb.2 else 0) -
    (if (jb.1 : ℕ) = ia.1 + 1 then X ia.1 ia.2 jb.2 else 0) -
    (if (ia.1 : ℕ) = m - 1 ∧ (jb.1 : ℕ) = 0 then Y ia.2 jb.2 else 0)

theorem det_pathMat : ∀ (m : ℕ) (X : ℕ → Matrix n n R) (Y : Matrix n n R),
    (pathMat (m + 1) X Y).det = (1 - Y * ((List.range m).map X).prod).det
  | 0, X, Y => by
    rw [List.range_zero, List.map_nil, List.prod_nil, mul_one]
    rw [← det_submatrix_equiv_self (Equiv.uniqueProd n (Fin 1)).symm]
    congr 1
    ext a b
    simp [pathMat, Matrix.sub_apply]
    rfl
  | m + 1, X, Y => by
    have ih := det_pathMat m (fun k => X (k + 1)) (Y * X 0)
    set B : Matrix n (Fin (m + 1) × n) R := Matrix.of fun a jb => if (jb.1 : ℕ) = 0 then -X 0 a jb.2 else 0
    set C : Matrix (Fin (m + 1) × n) n R := Matrix.of fun ia b => if (ia.1 : ℕ) = m then -Y ia.2 b else 0
    have hblocks : (pathMat (m + 2) X Y).submatrix (blockEquiv n (m + 1)) (blockEquiv n (m + 1)) =
        fromBlocks 1 B C (pathMat (m + 1) (fun k => X (k + 1)) (Y * X 0) + C * B) := by
      refine Matrix.ext fun i j => ?_
      rcases i with a | ⟨i, a⟩ <;> rcases j with b | ⟨j, b⟩
      · show pathMat (m + 2) X Y (0, a) (0, b) = (1 : Matrix n n R) a b
        simp [pathMat]
      · show pathMat (m + 2) X Y (0, a) (j.succ, b) = B a (j, b)
        simp only [pathMat, B, of_apply, Fin.val_succ, Fin.val_zero]
        rw [ite_eq_right (Fin.succ_ne_zero j).symm]
        by_cases hj : (j : ℕ) = 0 <;> simp [hj]
      · show pathMat (m + 2) X Y (i.succ, a) (0, b) = C (i, a) b
        simp only [pathMat, C, of_apply, Fin.val_succ]
        rw [ite_eq_right (Fin.succ_ne_zero i)]
        by_cases hi : (i : ℕ) = m <;> simp [hi]
      · show pathMat (m + 2) X Y (i.succ, a) (j.succ, b) = (pathMat (m + 1) (fun k => X (k + 1)) (Y * X 0) + C * B) (i, a) (j, b)
        simp only [pathMat, C, B, of_apply, Fin.val_succ, Matrix.add_apply, mul_apply,
          Fin.succ_inj]
        by_cases hi : (i : ℕ) = m <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]
    rw [← det_submatrix_equiv_self (blockEquiv n (m + 1)), hblocks, det_fromBlocks_one₁₁, add_sub_cancel_right,
      ih, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, Matrix.mul_assoc]
    rfl

/-- **The block-cyclic determinant**: `det(1 - C) = det(1 - X_0 X_1 ⋯ X_{m-1})` for the block matrix `C` with the
blocks `X_i` in the positions `(i, i + 1 mod m)`. -/
theorem det_one_sub_blockCyclic (m : ℕ) (hm : 1 ≤ m) (X : Fin m → Matrix n n R) :
    (1 - Matrix.of fun (ia jb : Fin m × n) => if jb.1 = finRotate m ia.1 then X ia.1 ia.2 jb.2 else 0).det =
      (1 - (List.ofFn X).prod).det := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set X' : ℕ → Matrix n n R := fun i => if h : i < k + 1 then X ⟨i, h⟩ else 0
  have hmat : (1 - Matrix.of fun (ia jb : Fin (k + 1) × n) =>
      if jb.1 = finRotate (k + 1) ia.1 then X ia.1 ia.2 jb.2 else 0) = pathMat (k + 1) X' (X (Fin.last k)) := by
    refine Matrix.ext fun ia jb => ?_
    obtain ⟨i, a⟩ := ia
    obtain ⟨j, b⟩ := jb
    simp only [Matrix.sub_apply, of_apply, pathMat, one_apply, Prod.mk.injEq]
    have hδ : (if i = j ∧ a = b then (1 : R) else 0) = if i = j then (if a = b then 1 else 0) else 0 := by
      by_cases hij : i = j <;> simp [hij]
    rw [hδ]
    rcases eq_or_ne i (Fin.last k) with hi | hi
    · subst hi
      have h1 : ¬ ((j : ℕ) = (Fin.last k : ℕ) + 1) := by simp; omega
      have h2 : (j = finRotate (k + 1) (Fin.last k)) ↔ ((Fin.last k : ℕ) = k + 1 - 1 ∧ (j : ℕ) = 0) := by
        rw [finRotate_last, Fin.ext_iff]; simp
      rw [ite_eq_right h1, sub_zero]
      by_cases h3 : (j = finRotate (k + 1) (Fin.last k))
      · rw [ite_eq_left h3, ite_eq_left (h2.1 h3)]
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (h2.2 h))]
    · have hik : (i : ℕ) < k := Fin.val_lt_last hi
      have hrot : (finRotate (k + 1) i : ℕ) = i + 1 := coe_finRotate_of_ne_last hi
      have h1 : (j = finRotate (k + 1) i) ↔ (j : ℕ) = i + 1 := by rw [Fin.ext_iff, hrot]
      have h2 : ¬ ((i : ℕ) = k + 1 - 1 ∧ (j : ℕ) = 0) := by omega
      rw [ite_eq_right h2, sub_zero]
      by_cases h3 : (j : ℕ) = i + 1
      · rw [ite_eq_left (h1.2 h3), ite_eq_left h3]
        simp only [X', dite_eq_left (show (i : ℕ) < k + 1 by omega)]
      · rw [ite_eq_right (fun h => h3 (h1.1 h)), ite_eq_right h3]
  rw [hmat, det_pathMat, det_one_sub_mul_comm, List.ofFn_succ', List.prod_concat]
  congr 3
  congr 1
  apply List.ext_getElem
  · simp
  · intro l h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, X']
    rw [dite_eq_left (by simp at h1; omega)]
    rfl

end BlockCyclic


end AlonTarsiTwoP
