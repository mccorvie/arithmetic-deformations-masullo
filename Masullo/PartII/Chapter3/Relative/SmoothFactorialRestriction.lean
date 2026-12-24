module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctorPullbacks
public import Masullo.PartII.Chapter3.Completed.SiteSectionsUncompleted

/-!
# Restriction of the smooth factorial diagram to étale charts

Complete, Theorem II.3.5.1.2 (clause 1), p. 187.

Identifies the restriction of `smoothDiagram f N k` along `SmoothChart.ofEtale f`
with the completed Čech diagram `completedCechDiagram f N k` on affine étale charts,
keeping track of the projections to each finite precision ring `B^{m,r}_{U,V,a}`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.CompletedFunctoriality

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2
open Masullo.ADIV.SiteSectionsUncompleted

universe u

attribute [local instance] HasDerivedCategory.standard

section Restriction

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The diagram of precision rings `B^{m,r}_{U,V,a}` pulled back from smooth presentations
to the affine étale charts of the site. -/
@[expose] def restrictedPrecisionLevels [Smooth f] :
    (Chart f × SimplexCategory) × (ℕ+ᵒᵈ × ℕ+ᵒᵈ) ⥤ CommAlgCat.{u} A :=
  Functor.prod (Functor.prod (Chart.toPresentation (f := f)) (𝟭 SimplexCategory))
      (𝟭 (ℕ+ᵒᵈ × ℕ+ᵒᵈ)) ⋙
    precisionLevels N k

/-- On affine étale charts the precision rings `PrecisionLevel` agree definitionally with
`reducedLevelFunctor`. -/
@[expose] def precisionLevelsComparison [Smooth f] :
    restrictedPrecisionLevels f N k ≅ reducedLevelFunctor f N k where
  hom :=
    { app := fun i => 𝟙 ((reducedLevelFunctor f N k).obj i)
      naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  inv :=
    { app := fun i => 𝟙 ((reducedLevelFunctor f N k).obj i)
      naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  hom_inv_id := NatTrans.ext (funext fun _ => Category.comp_id _)
  inv_hom_id := NatTrans.ext (funext fun _ => Category.comp_id _)

/-- Comparison of the `(m, r)`-limit computed in `CommAlgCat A` and in `ModuleCat A`. -/
@[expose] def etaleCompletedComparisonLimit [Smooth f] :
    Chart.toPresentation (f := f) ⋙ completedCoefficients N k ⋙ cosimplicialModule ⟶
      Functor.curry.obj
        (Functor.curry.obj (restrictedPrecisionLevels f N k ⋙ algebraModule A) ⋙ lim) :=
  Functor.curry.map (Functor.whiskerLeft (Functor.curry.obj (restrictedPrecisionLevels f N k))
    (limitComparison (J := ℕ+ᵒᵈ × ℕ+ᵒᵈ) (algebraModule A)))

/-- The canonical comparison from the restricted cosimplicial completed coefficients to
`completedChartLevels`. -/
@[expose] def etaleCompletedComparison [Smooth f] :
    Chart.toPresentation (f := f) ⋙ completedCoefficients N k ⋙ cosimplicialModule ⟶
      completedChartLevels f N k :=
  etaleCompletedComparisonLimit f N k ≫
    Functor.curry.map (Functor.whiskerRight
      (Functor.curry.map (Functor.whiskerRight (precisionLevelsComparison f N k).hom
        (algebraModule A))) lim)

/-- Projection compatibility of `etaleCompletedComparison` at every chart `C`,
simplex `a`, and precision pair `(m, r)`. -/
theorem etaleCompletedComparison_proj [Smooth f] (C : Chart f) (a : SimplexCategory)
    (m r : ℕ+) :
    ((etaleCompletedComparison f N k).app C).app a ≫
      Masullo.ADIV.SiteSectionsUncompleted.chartProjection f N k C a m r =
      (algebraModule A).map
        (limit.π ((Functor.curry.obj (precisionLevels N k)).obj
          ((Chart.toPresentation (f := f)).obj C, a))
          (OrderDual.toDual m, OrderDual.toDual r)) := by
  let F := (Functor.curry.obj (restrictedPrecisionLevels f N k)).obj (C, a)
  let G := (Functor.curry.obj (reducedLevelFunctor f N k)).obj (C, a)
  let α : F ⟶ G := (Functor.curry.map (precisionLevelsComparison f N k).hom).app (C, a)
  let j : ℕ+ᵒᵈ × ℕ+ᵒᵈ := (OrderDual.toDual m, OrderDual.toDual r)
  have h : (limit.post F (algebraModule A) ≫ limMap (Functor.whiskerRight α (algebraModule A))) ≫
      limit.π (G ⋙ algebraModule A) j =
      (algebraModule A).map (limit.π F j) ≫ (algebraModule A).map (α.app j) := by
    rw [Category.assoc, limMap_π, ← Category.assoc, limit.post_π]
    rfl
  exact h.trans (by
    change (algebraModule A).map (limit.π F j) ≫ (algebraModule A).map (𝟙 _) = _
    rw [(algebraModule A).map_id, Category.comp_id]
    rfl)

/-- Forgetting the algebra structure preserves the limit over both precision indices. -/
theorem etaleCompletedComparison_isIso [Smooth f] :
    IsIso (etaleCompletedComparison f N k) := by
  have := preservesLimitsOfSize_shrink.{0, u, 0, u} (algebraModule.{u, u} A)
  have : IsIso (limitComparison (J := ℕ+ᵒᵈ × ℕ+ᵒᵈ) (algebraModule.{u, u} A)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun K =>
      have : PreservesLimit K (algebraModule.{u, u} A) := inferInstance
      inferInstanceAs (IsIso (limit.post K (algebraModule.{u, u} A)))
  have hlim : IsIso (etaleCompletedComparisonLimit f N k) :=
    inferInstanceAs (IsIso (Functor.curry.map
      (Functor.whiskerLeft (Functor.curry.obj (restrictedPrecisionLevels f N k))
        (limitComparison (J := ℕ+ᵒᵈ × ℕ+ᵒᵈ) (algebraModule A)))))
  let e := Functor.isoWhiskerRight (precisionLevelsComparison f N k) (algebraModule A)
  let e' := Functor.curry.mapIso (Functor.isoWhiskerRight (Functor.curry.mapIso e) lim)
  exact IsIso.comp_isIso' hlim e'.isIso_hom

section

open HomologicalComplex

/-- Reading a map of extensions back in degree `n` recovers the original component. -/
private theorem mapExtend_f {B D : Type*} [Category* B] [Category* D]
    [HasZeroObject B] [HasZeroObject D] [HasZeroMorphisms B] [HasZeroMorphisms D]
    (F : B ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex B ℕ)
    {L : CochainComplex D ℕ} (φ : (F.mapHomologicalComplex _).obj K ⟶ L) (n : ℕ) :
    F.map (K.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv ≫
        ((mapHomologicalComplexExtendIso F K ComplexShape.embeddingUpNat).inv ≫
          extendMap φ ComplexShape.embeddingUpNat).f (n : ℤ) ≫
        (L.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom =
      φ.f n := by
  let b := ComplexShape.embeddingUpNat
  have h : b.f n = (n : ℤ) := rfl
  have he : F.map (K.extendXIso b h).inv =
      (((F.mapHomologicalComplex _).obj K).extendXIso b h).inv ≫
        (mapHomologicalComplexExtendIso F K b).hom.f (n : ℤ) := by
    rw [mapHomologicalComplexExtendIso_hom_f F K b h, Iso.inv_hom_id_assoc]
  rw [he, comp_f, extendMap_f φ b h, Category.assoc, Category.assoc,
    ← Category.assoc ((mapHomologicalComplexExtendIso F K b).hom.f (n : ℤ)),
    ← comp_f, Iso.hom_inv_id, id_f, Category.id_comp]
  rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

/-- Paper: Complete Theorem II.3.5.1.2 (clause 1), p. 187.
The restriction isomorphism induced by the comparison of the two precision limits. -/
@[expose] def etaleDiagramIso [Smooth f] :
    (reindex A (SmoothChart.ofEtale f)).mapCochainComplexPlus.obj (smoothDiagram f N k) ≅
      completedCechDiagram f N k := by
  have := etaleCompletedComparison_isIso f N k
  let M := completedCoefficients N k ⋙ cosimplicialModule
  let v := Chart.toPresentation (f := f)
  let e := asIso (etaleCompletedComparison f N k)
  -- By `SmoothChart.ofEtale_toPresentation`, the composite restriction is `v` by definition.
  let cochainsIso : ((reindex A v).mapHomologicalComplex _).obj (normalizedCochains M) ≅
      normalizedCochains (completedChartLevels f N k) := by
    refine HomologicalComplex.Hom.isoOfComponents (fun n =>
      { hom := (normalizedCochainsMap e.hom).f n
        inv := (normalizedCochainsMap e.inv).f n
        hom_inv_id := NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x =>
          Subtype.ext (ConcreteCategory.congr_hom
            (NatTrans.congr_app (e.hom_inv_id_app C) (.mk n)) x.val)))
        inv_hom_id := NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x =>
          Subtype.ext (ConcreteCategory.congr_hom
            (NatTrans.congr_app (e.inv_hom_id_app C) (.mk n)) x.val))) }) ?_
    intro i j hij
    obtain rfl : i + 1 = j := hij
    -- In consecutive degrees the differential is computed pointwise on either index category.
    have h := (normalizedCochainsMap e.hom).comm i (i + 1)
    dsimp only [Functor.mapHomologicalComplex_obj_d, normalizedCochains,
      Foundations.ChartSite.normalizedCochains, CochainComplex.of] at h ⊢
    simp only [CochainComplex.of_d] at h ⊢
    exact h
  exact ObjectProperty.isoMk _
    ((HomologicalComplex.mapHomologicalComplexExtendIso (reindex A v) (normalizedCochains M)
      ComplexShape.embeddingUpNat).symm ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor _).mapIso cochainsIso)

/-- Paper: Complete Theorem II.3.5.1.2 (clause 1), p. 187.
Restricting `smoothDiagram f N k` along `SmoothChart.ofEtale f` identifies it with
`completedCechDiagram f N k`, agreeing in every nonnegative degree with
`normalizedCochainsMap (etaleCompletedComparison f N k)` and hence with all `(m, r)`
precision projections (`etaleCompletedComparison_proj`). -/
theorem restricted_smoothDiagram_spec [Smooth f] :
    ∃ e : (reindex A (SmoothChart.ofEtale f)).mapCochainComplexPlus.obj (smoothDiagram f N k) ≅
        completedCechDiagram f N k,
      ∀ (n : ℕ) (C : Chart f),
        (((normalizedCochains (completedCoefficients N k ⋙ cosimplicialModule)).extendXIso
            ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv.app
            ((Chart.toPresentation (f := f)).obj C)) ≫
          ((e.hom.hom.f (n : ℤ)).app C) ≫
          (((normalizedCochains (completedChartLevels f N k)).extendXIso
            ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom.app C) =
        ((normalizedCochainsMap (etaleCompletedComparison f N k)).f n).app C := by
  refine ⟨etaleDiagramIso f N k, fun n C => ?_⟩
  let M := completedCoefficients N k ⋙ cosimplicialModule
  let v := Chart.toPresentation (f := f)
  exact NatTrans.congr_app (mapExtend_f (reindex A v) (normalizedCochains M)
    (L := normalizedCochains (completedChartLevels f N k)) _ n) C

/-- Paper: Complete Theorem II.3.5.1.2 (clause 1), p. 187.
The restriction of `smoothDiagram f N k` to affine étale charts is isomorphic to
`completedCechDiagram f N k`. -/
theorem restricted_smoothDiagram [Smooth f] :
    Nonempty ((reindex A (SmoothChart.ofEtale f)).mapCochainComplexPlus.obj
      (smoothDiagram f N k) ≅ completedCechDiagram f N k) :=
  let ⟨e, _⟩ := restricted_smoothDiagram_spec f N k
  ⟨e⟩

end Restriction

end Masullo.PartII.Chapter3.CompletedFunctoriality
