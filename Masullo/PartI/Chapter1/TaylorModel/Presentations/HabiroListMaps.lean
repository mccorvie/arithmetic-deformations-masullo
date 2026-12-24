module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.IndependenceExact

/-! Complete, Theorem I.1.6.3.1, clause c1, pp. 43–44
(`1:thm:hab-independence`, TeX 3032–3039).

A value-preserving map of lists acts by substitution in every block of the
completed nerve. Its map on normalized totals commutes with passage to the
common Habiro complex, even when several positions have the same image.
-/

public section
noncomputable section

namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine
open scoped Classical TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => ModuleCat Habiro
local notation "U" => forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙ forget₂ (AlgCat Habiro) ModH
local notation "TotN" => Scholze.RelNormalization.functor Habiro ⋙
  ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q

section Substitutions

-- The uniqueness in `exists_substitution` reduces composition to a statement
-- about the indices of the variables in each block.
private theorem substitution_comp_indices (F : EnvelopeData) {r s t : ℕ}
    {R : Type} [CommRing R] [Algebra S R] (P : ToricPresentation r R)
    (T : ToricPresentation s R) (L : ToricPresentation t R)
    (φ ψ χ : R →ₐ[S] R) (v : Fin r → Fin s) (w : Fin s → Fin t) (z : Fin r → Fin t)
    (hv : ∀ i, φ (P.ε (MvPolynomial.X i)) = T.ε (MvPolynomial.X (v i)))
    (hw : ∀ i, ψ (T.ε (MvPolynomial.X i)) = L.ε (MvPolynomial.X (w i)))
    (hz : ∀ i, χ (P.ε (MvPolynomial.X i)) = L.ε (MvPolynomial.X (z i)))
    (h : ∀ i, w (v i) = z i) :
    substitution F P T φ v hv ≫ substitution F T L ψ w hw = substitution F P L χ z hz := by
  refine (exists_substitution F P L χ z hz).unique ?_ (substitution_app F P L χ z hz)
  intro a
  obtain ⟨f, hf, ef, e₁⟩ := substitution_app F P T φ v hv a
  obtain ⟨g, hg, eg, e₂⟩ := substitution_app F T L ψ w hw a
  have hc (x) : (g.comp f).toRingHom x = g.toRingHom (f.toRingHom x) := by
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
  have hj (x) (hx : x ∈ (P.blocks a.len).J) : (g.comp f).toRingHom x ∈ (L.blocks a.len).J := by
    rw [hc]
    exact hg _ (hf _ hx)
  refine ⟨g.comp f, hj, RingHom.ext fun x => ?_, ?_⟩
  · rw [hc, ef, eg]
    refine (MvPolynomial.rename_rename _ _ x).trans ?_
    apply congrArg (fun l => MvPolynomial.rename l x)
    funext i
    simp only [Function.comp_apply, Equiv.symm_apply_apply, h]
  · exact (congrArg₂ (· ≫ ·) e₁ e₂).trans (F.map_comp f g hf hg hj).symm

end Substitutions

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. A map of lists sends the variable
at position `i` in each block to the variable at `u i` in the same block. -/
@[expose] def listSubstitution (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    cech habiroData (listPresentation A V hV) ⟶ cech habiroData (listPresentation A W hW) :=
  substitution habiroData _ _ (AlgHom.id S _) u (by
    intro i
    simp only [AlgHom.id_apply, listPresentation_eval, MvPolynomial.aeval_X, hu])

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The induced map on the normalized
totalizations of the factorially completed nerves in `D(ℋ)`. -/
@[expose] def listArrow (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    listTotal A V hV ⟶ listTotal A W hW :=
  (TotN).map (Functor.whiskerRight (listSubstitution A V hV W hW u hu) (U))

section Values

private theorem listSubstitution_values (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i))
    (j : listValues A V hV ⟶ listValues A W hW) :
    listSubstitution A V hV W hW u hu ≫ listToValues A W hW =
      listToValues A V hV ≫ (stages habiroData A).map j := by
  -- Compare both composites with the substitution directly into the values of W.
  let z := listValueIndex A W hW ∘ u
  have hz (i) : (AlgHom.id S (S ⊗[ℤ] A.obj)) ((listPresentation A V hV).ε (MvPolynomial.X i)) =
      (stage A (listValues A W hW)).ε (MvPolynomial.X (z i)) := by
    simpa only [z, Function.comp_apply, listPresentation_eval, MvPolynomial.aeval_X, hu] using
      listValueIndex_eval A W hW (u i)
  refine Eq.trans (b := substitution habiroData (listPresentation A V hV)
    (stage A (listValues A W hW)) (AlgHom.id S _) z hz) ?_ ?_
  · apply substitution_comp_indices
    intro i
    rfl
  · symm
    apply substitution_comp_indices
    intro i
    apply congrArg (listValues A W hW).val.equivFin
    apply Subtype.ext
    simp only [listValueIndex, Equiv.symm_apply_apply]
    exact hu i

private theorem listSubstitution_colimit (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    listSubstitution A V hV W hW u hu ≫ listToValues A W hW ≫
      colimit.ι (stages habiroData A) (listValues A W hW) =
    listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV) := by
  have hsub : listValues A V hV ≤ listValues A W hW := by
    change (listValues A V hV).val ⊆ (listValues A W hW).val
    rw [listValues_val, listValues_val]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨u i, Finset.mem_univ _, (hu i).symm⟩
  rw [← Category.assoc, listSubstitution_values A V hV W hW u hu (homOfLE hsub),
    Category.assoc, colimit.w]

end Values

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. Substitution commutes with the
canonical comparison to the derived completion of the filtered colimit. -/
theorem listArrow_fac (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    listArrow A V hV W hW u hu ≫ listToHabiro A W hW = listToHabiro A V hV := by
  conv_rhs =>
    rw [listToHabiro, ← listSubstitution_colimit A V hV W hW u hu,
      Functor.whiskerRight_comp, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. Clause c1. Every map of generating
lists induces an isomorphism in `D(ℋ)`, including maps that identify occurrences. -/
theorem listArrow_iso (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    IsIso (listArrow A V hV W hW u hu) := by
  have h₁ := isIso_listToHabiro A V hV
  have h₂ := isIso_listToHabiro A W hW
  exact IsIso.of_isIso_fac_right (listArrow_fac A V hV W hW u hu)

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. On the affine line, collapsing
the two occurrences of `X` in `(X, X, 0)` to the first gives an isomorphism
even though the index map is neither injective nor surjective. -/
theorem listArrow_line_witness :
    ∃ (A : SmoothZ) (e : A.obj ≃+* Polynomial ℤ) (V : Fin 3 → A.obj)
      (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (u : Fin 3 → Fin 3)
      (hu : ∀ i, V i = V (u i)),
      e (V 0) = Polynomial.X ∧ e (V 1) = Polynomial.X ∧ e (V 2) = 0 ∧
        u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 2 ∧ ¬ Function.Injective u ∧ ¬ Function.Surjective u ∧
        IsIso (listArrow A V hV V hV u hu) := by
  obtain ⟨A, e, V, hV, h₀, h₁, h₂, _, _⟩ := listToHabiro_line_witness
  let u : Fin 3 → Fin 3 := fun i => if i = 1 then 0 else i
  have hu (i) : V i = V (u i) := by
    by_cases hi : i = 1
    · subst i
      exact e.injective (h₁.trans h₀.symm)
    · rw [show u i = i from ite_eq_right hi]
  have hn : ¬ Function.Injective u := fun h => zero_ne_one (h (show u 0 = u 1 by rfl))
  exact ⟨A, e, V, hV, u, hu, h₀, h₁, h₂, rfl, rfl, rfl, hn,
    mt Finite.injective_iff_surjective.mpr hn, listArrow_iso A V hV V hV u hu⟩

end Masullo.ADII.Hab
