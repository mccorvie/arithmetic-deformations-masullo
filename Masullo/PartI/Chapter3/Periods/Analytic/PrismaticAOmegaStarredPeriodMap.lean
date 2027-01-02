module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredGeometric
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredRegularPeriod

/-!
# The geometric arrow through normalized period blocks

Paper: Complete, I.3.5.3.1, p. 102. Identify restriction of the actual
Taylor comparison to the labelled tower with the composite through the
regular toric period comparison, retaining the specified evaluation map.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite AlgebraicTopology NormalizedLimit
open IntegralQPeriod GlobalComparison IntegralSource FixedCech
open scoped NormedField Valued Simplicial TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid wNerve rNerve labelledBase
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "W₀" => Ainf c
local notation "Qb" => QBase.period c
local notation "PC" => coefficients (diagram c F)
local notation "PM" => levelModules (coefficients (diagram c F))
local notation "CC" => continuousCochains c b V
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "FPC" => coefficients (FrameNerve.diagram c F)
local notation "Lat" => liftComplex W₀

open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Scholze.ToricNerve
local instance blockValuationNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance blockValuationComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
attribute [local instance] periodEnvelopes
variable (D : Stabilized F)
local notation "φ" => JacksonLog.fibre E
local notation "P₀" => present c D.q E φ
local notation "SM" => smallNerve Qb E P₀
local notation "iso₀" => periodBlockNerveIso c D.q E φ

/-- Evaluate the period blocks degree by degree on the labelled nerve. -/
@[expose] def blockMap :=
  normMap (nerveModulesMap (iso₀).hom) ≫ ordinary c F D

private theorem through_blocks {C : Type*} [Category* C] {T Q A X Y R : C}
    (α : T ⟶ Q) (r : Q ⟶ X) (β₀ : T ⟶ A) (a : A ⟶ Y) (e : Y ≅ X)
    (u : Q ⟶ R) (f : Y ⟶ R)
    (h : α ≫ r = β₀ ≫ a ≫ e.hom)
    (hu : u = r ≫ e.inv ≫ f) :
    α ≫ u = β₀ ≫ a ≫ f := by
  rw [hu, ← Category.assoc, h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

/-- The normalized period map agrees with geometric restriction of
the original comparison in the derived category. -/
theorem period_geometric :
    (taylorQ c).hom.app E ≫ FrameNerve.directFrame c F ≫ (Lat).map (inflate c F) =
      (labelledComparison c D.q E φ).hom ≫ (Lat).map (blockMap c F D) := by
  have h : (taylorQ c).hom.app E ≫ smallRes Qb E P₀ =
      (labelledComparison c D.q E φ).hom ≫
        liftNormalizedMap (iso₀).hom ≫ (normalizationLimit SM).hom :=
    (taylorQ_restrict_period c D.basis).trans
      (congrArg ((labelledComparison c D.q E φ).hom ≫ ·) (periodLabelledN_hom c D.q E φ))
  refine (through_blocks _ _ _ _ _ _ _ h (small_direct c F D)).trans ?_
  exact congrArg ((labelledComparison c D.q E φ).hom ≫ ·)
    ((Lat).map_comp (normMap (nerveModulesMap (iso₀).hom)) (ordinary c F D)).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
