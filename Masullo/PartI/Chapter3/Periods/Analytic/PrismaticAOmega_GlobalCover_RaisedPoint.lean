module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_AnalyticPoint

/-!
# Evaluating the raised Kummer comparison on an embedded chart

Paper: Complete I.3.5.3.2, pp. 103–104. Compute the terminal component of the raised
comparison and identify its pullback with the ordinary Čech map on the smooth model.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {I J : Type} [SmallCategory I] [SmallCategory J]
  {s : I ⥤ Factor} {t : J ⥤ Factor}
  (A : Charts Y (s ⋙ Factor.rings)) (D : QIntegralModel c Y)
  (B : Charts X (t ⋙ Factor.rings)) (E : QIntegralModel c X)

local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "V" => (ModuleCat R₀ : Type 2)
local notation "x" => Charts.opens A D
local notation "R" => rigid c (QIntegralModel.atlas D)
local notation "N" => ν_formal (QIntegralModel.atlas D)

open CoverRows DerivedCech FixedCech AtlasOpens
local notation "e" => ComplexShape.embeddingUpNat
local notation "F" => family A D
local notation "H" => resolve c R
local notation "t" => (x ⋙ Functor.op N)
attribute [local instance] uliftCategory
local notation "a" => bases A D
local notation "J₀" => ProEtale.analyticTopology (ModelCover.rigid (QIntegralModel.atlas D))
  (rigid_analytic (QIntegralModel.atlas D))

variable (i : I)
local notation "Col" => Family.column F i
local notation "L" => Factor.rings.obj (Functor.obj s i)
local notation "Fr" => Factor.frames (Functor.obj s i)
local notation "W" => PrincipalCech.wittModule c L

local notation "T₀" => (s ⋙ raisedFactors c)
local notation "ev" => Functor.obj (CategoryTheory.evaluation I V) i
local notation "E₀" => Functor.mapDerivedCategory ev
local notation "h₀" => Marked.coverCriterion c

/-- The analytic period comparison before applying décalage. -/
@[expose] def raisedAnalytic : Q.obj (collectQ.obj (T₀)) ⟶
    (sectionsOn R₀ J₀ t).obj (formalPeriodComplex c D.atlas) :=
  (Family.raisedToRaw F h₀).hom ≫ analytic A D

theorem raised_top (ht : IsTerminal ((t).obj i).unop) :
    (collectQEval (T₀) i).inv ≫ (E₀).map (raisedAnalytic A D) ≫
      (atTop J₀ R₀ t i ht).hom.app (formalPeriodComplex c D.atlas) =
    Q.map ((Family.strictRows F h₀).inv.app i) ≫ Family.topAugmentation F t a H i ht := by
  have k := Family.analytic_top F t a H i ht
  change (Functor.mapDerivedCategoryFactors ev).inv.app _ ≫ (E₀).map
    ((Q.map (collectQ.map (Family.strictRows F h₀).inv) ≫ (Family.rawPresentation F).hom) ≫
      analytic A D) ≫ _ = _
  erw [Category.assoc (Q.map (collectQ.map (Family.strictRows F h₀).inv)),
    (E₀).map_comp (Q.map (collectQ.map (Family.strictRows F h₀).inv)), Category.assoc,
    ← Category.assoc ((Functor.mapDerivedCategoryFactors ev).inv.app _), factor_natural,
    Category.assoc, k]
  rfl

theorem strict_geom :
    (Family.strictRows F h₀).inv.app i ≫ HomologicalComplex.extendMap (Col).toWitt e =
      (raisedIso c h₀).hom.app (s.obj i) := by
  let g := Functor.isoWhiskerRight (Family.geometricRows F h₀)
    (ComplexShape.embeddingUpNat.extendFunctor V)
  change ((raisedIso c h₀).hom.app (s.obj i) ≫ g.inv.app i) ≫ g.hom.app i = _
  erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

theorem raised_point (ht : IsTerminal ((t).obj i).unop) :
    (collectQEval (T₀) i).inv ≫ (E₀).map (raisedAnalytic A D) ≫
      (atTop J₀ R₀ t i ht).hom.app (formalPeriodComplex c D.atlas) ≫
        (A.chart i).periodChange D =
    Q.map ((raisedIso c h₀).hom.app (s.obj i)) ≫
      PeriodCech.cechToSections c Fr ⊥ R₀ W ≫ completeToModel c L := by
  have k := congrArg (· ≫ (A.chart i).periodChange D) (raised_top A D i ht)
  erw [Category.assoc, Category.assoc, Category.assoc (Q.map _), augmentation_point A D i ht,
    ← Q.map_comp_assoc, strict_geom A D i] at k
  exact k

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
