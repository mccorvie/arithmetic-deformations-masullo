module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Effective

/-!
# The integral comparison on finite affine covers

Paper: Complete I.3.5.3.2–3, pp. 103–105. Descend the simultaneous
pair comparison. Independence allows arbitrary systems of principal
charts in the formula for the resulting morphism.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open IntegralQPeriod IntegralQPeriod.Principal Tuple
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ N) t
local notation "D" t:max => Functor.mapDerivedCategory (W t)

/-- The comparison on the ordered principal intersections. -/
@[expose] def rows : RowData c where
  iso A E := factorComparison (tupleCharts A) E
  change A B f r w F E v ha hπ :=
    factorComparison_change (tupleCharts A) E (tupleCharts B) F f.hom
      (reselect r.reindex (atlasMap f r A B w)) (moveFactors r.reindex (atlasMap f r A B w))
      v (tupleCharts_over f r A B w) ha hπ (tupleRestriction f r A B w F E v ha hπ)

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Comparison on the derived
category of the entire finite intersection diagram, before taking limits. -/
@[expose] def diagramMap (Y : SmSch) (U : FiniteAffines Y.obj) (E : QIntegralModel c Y) :
    qDiagram (.period c) Y U ⟶ formalCoverDiagram c Y U E :=
  comparison (rows c) (descent c) (CoverDiagram.select (rings Y U)) E

theorem diagramMap_iso (Y : SmSch) (U : FiniteAffines Y.obj) (E : QIntegralModel c Y) :
    IsIso (diagramMap c Y U E) :=
  comparison_iso (rows c) (descent c) _ E

theorem diagramMap_vertex (Y : SmSch) (U : FiniteAffines Y.obj) (E : QIntegralModel c Y)
    (i : U.intersections) :
    IsIso (((evaluation U.intersections N).obj i).mapDerivedCategory.map (diagramMap c Y U E)) := by
  have := diagramMap_iso c Y U E
  exact @Functor.map_isIso _ _ _ _ _ _ ((evaluation U.intersections N).obj i).mapDerivedCategory _ this

theorem diagramMap_natural {X Y : SmSch} (f : X ⟶ Y) {V : FiniteAffines X.obj}
    {U : FiniteAffines Y.obj} (r : Refinement V U f.hom)
    (F : QIntegralModel c X) (E : QIntegralModel c Y) (v : F.Z ⟶ E.Z)
    (ha : v ≫ E.a = F.a) (hπ : v ≫ E.π = F.π ≫ f.hom) :
    qDiagramPullMap (.period c) f r ≫ diagramMap c X V F =
      (D r.reindex).map (diagramMap c Y U E) ≫ formalCoverPull c f r F E v ha hπ :=
  comparison_natural (rows c) (descent c) _ _ f r F E v ha hπ

theorem diagramMap_fac {Y : SmSch} {U : FiniteAffines Y.obj}
    (A : CoverDiagram (rings Y U)) (E : QIntegralModel c Y) :
    (D (outer A.atlas)).map (diagramMap c Y U E) ≫ formalToRows A E =
      qToRows c A.atlas ≫ (factorComparison (tupleCharts A) E).hom := by
  rw [diagramMap, independent (rows c) (descent c) _ A E]
  exact comparison_fac (rows c) (descent c) A E

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
