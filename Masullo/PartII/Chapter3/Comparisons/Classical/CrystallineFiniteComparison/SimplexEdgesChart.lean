module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SimplexEdgesLimit
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ProjectionIso

/-! The strict edge computation followed by the chart unit.
The two coordinates of the chosen resolution are isolated from the
calculation with ordinary and derived limits. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.SimplexEdges

open CategoryTheory Limits HomologicalComplex DerivedCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard openLimits AffineCris.cochainSigns
universe u
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
local notation "P" => I × SimplexCategory
local notation "N" => ComplexShape.up ℕ
local notation "E" => ComplexShape.embeddingUpNat
local notation "π₁" => Functor.ran (CategoryTheory.Prod.fst I SimplexCategory) (H := ModuleCat R)
local notation:max "mc" H:arg => Functor.mapHomologicalComplex H N
local notation:max "mz" H:arg => Functor.mapHomologicalComplex H (ComplexShape.up ℤ)
local notation:max "M" f:arg => chartLimitMap (largeMap f)

section
variable (V : CochainComplex (I × SimplexCategory ⥤ ModuleCat.{u} R) ℕ)
    {D : I × SimplexCategory ⥤ ModuleCat.{u} R}

/-- Totalization on the larger carriers, compared to the precise chart model
that raises the small modules after extending to integer degrees. -/
@[expose] def raisedTotal :
    (L.obj ((mc ((Functor.whiskeringRight P _ _).obj
      (ModuleCat.uliftFunctor.{u+1,u} R))).obj V)).extend E ≅ (largeDiagram (L.obj V)).obj :=
  totalIsoInt (ModuleCat.uliftFunctor.{u+1,u} R) V

/-- The transported coefficient edge on the actual large diagrams. -/
theorem raised_j (e : (CochainComplex.single₀ _).obj D ⟶ V) :
    jInt (mapAug (ModuleCat.uliftFunctor.{u+1,u} R) e) ≫ (raisedTotal V).hom =
      (altIsoInt (ModuleCat.uliftFunctor.{u+1,u} R) D).hom ≫ (largeMap (j e)).hom :=
  jInt_totalIso (ModuleCat.uliftFunctor.{u+1,u} R) e

/-- The transported cone edge on the actual large diagrams. -/
theorem raised_a {X : CochainComplex (I ⥤ ModuleCat.{u} R) ℕ}
    (s : (mc ((Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj
      (CategoryTheory.Prod.fst I SimplexCategory))).obj X ⟶ V) :
    aInt (mapCone (ModuleCat.uliftFunctor.{u+1,u} R) s) ≫ (raisedTotal V).hom =
      (mapHomologicalComplexExtendIso ((Functor.whiskeringRight I _ _).obj
        (ModuleCat.uliftFunctor.{u+1,u} R)) X E).hom ≫ (largeMap (a s)).hom :=
  aInt_totalIso (ModuleCat.uliftFunctor.{u+1,u} R) s

/-- Apply the unit only after the computation of strict limits. -/
theorem projectionUnit_edge :
    Q.map (projectionLimit V).hom ≫ chartUnit (largeDiagram ((mc π₁).obj V)) ≫ M (ranEdge V) =
      Q.map (raisedStrict V) ≫ chartUnit (largeDiagram (L.obj V)) := by
  rw [← chartUnit_natural, ← Category.assoc, ← Q.map_comp, projectionLimit_edge]

end

variable {D : I × SimplexCategory ⥤ ModuleCat.{u} R} (J : InjectiveResolution D)

/-- Postcomposition cancels the inverse of the second edge in the chosen comparison. -/
theorem chartSimplexIso_cancel :
    (chartSimplexIso J).hom ≫ M (simplexResolution J).2.2.val =
      M (simplexResolution J).2.1.val := by
  have := chartLimitMap_isIso _ (largeMap_quasiIso _ (simplexResolution J).2.2.property)
  change (M (simplexResolution J).2.1.val ≫ inv (M (simplexResolution J).2.2.val)) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The coefficient edge with the domain of the chart comparison. -/
@[expose] def resolutionJ : simplexComplex.obj D ⟶ L.obj J.cocomplex := j J.ι

/-- Coordinates identifying the two entries of the chosen resolution.
The target of the resolution is hidden across the module boundary. -/
@[expose] def Coordinates : Prop :=
  ∃ w : (simplexResolution J).1 ≅ L.obj J.cocomplex,
    (simplexResolution J).2.1.val ≫ w.hom = ranEdge J.cocomplex ∧
    (simplexResolution J).2.2.val ≫ w.hom = resolutionJ J

/-- In degree zero both entries have the same target summand. -/
theorem resolution_zero (h : Coordinates J) :
    ∃ w : (simplexResolution J).1 ≅ L.obj J.cocomplex, ∀ i : I,
      (((simplexResolution J).2.1.val ≫ w.hom).f 0).app i =
        (((CategoryTheory.Prod.fst I SimplexCategory).ranCounit.app
          (J.cocomplex.X 0)).app (i, ⦋0⦌)) ≫
            ((bicomplex J.cocomplex).ιTotal N 0 0 0 rfl).app i ∧
      (((simplexResolution J).2.2.val ≫ w.hom).f 0).app i =
        (J.ι.f 0).app (i, ⦋0⦌) ≫ ((bicomplex J.cocomplex).ιTotal N 0 0 0 rfl).app i := by
  obtain ⟨w, h₁, h₂⟩ := h
  refine ⟨w, fun i => ?_⟩
  rw [h₁, h₂]
  exact ⟨rfl, rfl⟩

theorem chartSimplexIso_edge (h : Coordinates J) :
    (chartSimplexIso J).hom ≫ M (resolutionJ J) = M (ranEdge J.cocomplex) := by
  obtain ⟨w, h₁, h₂⟩ := h
  rw [← h₁, ← h₂, largeLimitMap_comp, largeLimitMap_comp, ← Category.assoc,
    chartSimplexIso_cancel]

/-- Product calculation with the unit, after cancelling the coefficient edge. -/
theorem chart_product (h : Coordinates J) :
    Q.map (projectionLimit J.cocomplex).hom ≫
      chartUnit (largeDiagram ((mc π₁).obj J.cocomplex)) ≫
      (chartSimplexIso J).hom ≫ M (resolutionJ J) =
    Q.map (raisedStrict J.cocomplex) ≫ chartUnit (largeDiagram (L.obj J.cocomplex)) := by
  rw [chartSimplexIso_edge J h, projectionUnit_edge]

/-- The same computation starting at the derived limit of the product resolution. -/
theorem projectionIso_product (h : Coordinates J) :
    (projectionIso J).hom ≫ (chartSimplexIso J).hom ≫ M (resolutionJ J) =
      (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors.hom.app
        ((mz lim).obj J.cochainComplex) ≫ Q.map (raisedStrict J.cocomplex) ≫
          chartUnit (largeDiagram (L.obj J.cocomplex)) := by
  erw [← chart_product J h]
  dsimp only [projectionIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.app_hom]
  simp only [Category.assoc]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.SimplexEdges
