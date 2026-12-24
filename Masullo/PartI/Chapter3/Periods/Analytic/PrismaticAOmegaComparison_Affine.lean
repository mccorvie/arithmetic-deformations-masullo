module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Constants
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Localization
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Descent

/-!
# Affine prismatic comparison and naturality

Paper: BS Theorem 17.2, p. 117 and Complete I.3.5.3.1, p. 102.
The degree-zero integral computation is an explicit parameter of the
construction. No comparison theorem is asserted here.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory GlobalComparison PullbackClosure IntegralQPeriod
open EtaleKummerTower EnlargedKummer Masullo.Foundations.ChartSite.NormalizedLimit
open InvertMu

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

section Fixed
variable (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- The fixed-frame Čech arrow from the degree-zero equations. -/
def fixedFrameCechArrowOfIntegral (h : FixedCech.ScalarEquations c E F) :
    frameCochains c E F ⟶ formalProEtaleSections c (smoothModel c E) :=
  FixedCech.fixedFrameCechArrowOfConstants c E F (FixedCech.preservesConstants_of_integral c E F h)

/-- The décalage of the fixed-frame comparison. -/
def fixedFrameToFormalOfIntegral (h : FixedCech.ScalarEquations c E F) :
    frameDecalage c E F ⟶ formalSections c (smoothModel c E) :=
  FixedCech.fixedFrameToFormalOfConstants c E F (FixedCech.preservesConstants_of_integral c E F h)

end Fixed

/-- The integral calculation needed uniformly on enlarged towers. -/
@[expose] def PeriodCech.Normalization : Prop :=
  ∀ {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))],
    PeriodCech.IntegralScalars c F s

/-- The actual Čech comparison from a single integral coordinate test
on each enlarged tower. -/
def periodCechToModelOfIntegral (h : PeriodCech.Normalization c)
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    (liftComplex (Ainf c)).obj (continuousCochains c (coeff c F) (periodUnits c F s)) ⟶
      formalProEtaleSections c (smoothModel c E) :=
  PeriodCech.periodCechToModelOfConstants c F s
    (PeriodCech.preservesConstants_of_integral c F s (h F s))

/-- Paper: BS Theorem 17.2, p. 117. The three comparison data with
the integral normalization kept explicit until the tower computation
is available. The last equation concerns the complexes before décalage. -/
structure PrismaticAOmegaComparisonDataOfIntegral (h : PeriodCech.Normalization c) where
  iso : ∀ E : smoothZ.FullSubcategory, (qSections (.period c)).obj E ≅
    formalSections c (smoothModel c E)
  natural : ∀ {E B : smoothZ.FullSubcategory} (u : E ⟶ B),
    (qSections (.period c)).map u ≫ (iso B).hom =
      (iso E).hom ≫ formalSections_pullback c (smoothModel c B) (smoothModel c E)
        (smoothModelMap c u) (smoothModelMap_over c u)
  localized_eq : ∀ {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))],
    (invertMu (periodMu c)).map (iso E).hom ≫ (formalToProEtaleLocalized c E).hom =
      (invertMu (periodMu c)).map (directContinuous c F s ≫ periodCechToModelOfIntegral c h F s)

/-- Existence of the three comparison data for the supplied normalization. -/
@[expose] def PrismaticAOmegaComparisonOfIntegral (h : PeriodCech.Normalization c) : Prop :=
  Nonempty (PrismaticAOmegaComparisonDataOfIntegral c h)

namespace PrismaticAOmegaComparisonDataOfIntegral

variable {c}

private theorem isoEpi {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) :
    Epi e.hom := inferInstance

/-- Cancel the affine comparison in the identity naturality square. -/
theorem pullback_id {h : PeriodCech.Normalization c}
    (a : PrismaticAOmegaComparisonDataOfIntegral c h) (E : smoothZ.FullSubcategory) :
    integralPullback c (𝟙 E) = 𝟙 _ :=
  @integralPullback_id p _ c _ E (a.iso E).hom (isoEpi (a.iso E)) (a.natural (𝟙 E))

/-- Cancel the affine comparison in the three squares for a composable pair. -/
theorem pullback_comp {h : PeriodCech.Normalization c}
    (a : PrismaticAOmegaComparisonDataOfIntegral c h) {E B R : smoothZ.FullSubcategory}
    (u : E ⟶ B) (v : B ⟶ R) :
    integralPullback c (u ≫ v) = integralPullback c u ≫ integralPullback c v :=
  @integralPullback_comp p _ c _ E B R u v (a.iso E).hom (a.iso B).hom (a.iso R).hom
    (isoEpi (a.iso E)) (a.natural u) (a.natural v) (a.natural (u ≫ v))

/-- Formal sections with the prescribed inverse-image pullbacks. -/
@[expose] def affineSections {h : PeriodCech.Normalization c}
    (a : PrismaticAOmegaComparisonDataOfIntegral c h) :
    smoothZ.FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} (Ainf c)) where
  obj E := formalSections c (smoothModel c E)
  map u := integralPullback c u
  map_id := a.pullback_id
  map_comp := a.pullback_comp

/-- Paper: Complete I.3.5.3.1, p. 102. The affine q-crystalline comparison
is natural for arbitrary smooth integral algebras. -/
@[expose] def affineIso {h : PeriodCech.Normalization c}
    (a : PrismaticAOmegaComparisonDataOfIntegral c h) : qSections (.period c) ≅ a.affineSections :=
  NatIso.ofComponents a.iso (fun u => a.natural u)

/-- Paper: Complete I.3.5.3.1, p. 102. Compose with the Taylor comparison.
The argument can be instantiated with `taylorQ c`. -/
@[expose] def affineTaylor {h : PeriodCech.Normalization c}
    (a : PrismaticAOmegaComparisonDataOfIntegral c h) (t : taylorOverPeriod c ≅ qSections (.period c)) :
    taylorOverPeriod c ≅ a.affineSections :=
  t ≪≫ a.affineIso

end PrismaticAOmegaComparisonDataOfIntegral

variable {c}

local notation "L" => invertMu (periodMu c)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat (Localization.Away (periodMu c)) : Type 2) 0

/-- The localized comparison on degree-zero classes. The two maps on
the right are induced by the direct evaluation and the Čech augmentation. -/
theorem PrismaticAOmegaComparisonDataOfIntegral.localized_zero
    {h : PeriodCech.Normalization c} (a : PrismaticAOmegaComparisonDataOfIntegral c h)
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
    (x : (H).obj ((L).obj ((qSections (.period c)).obj E))) :
    ((H).map (formalToProEtaleLocalized c E).hom)
        (((L) ⋙ (H)).map (a.iso E).hom x) =
      ((L) ⋙ (H)).map (periodCechToModelOfIntegral c h F s)
        (((L) ⋙ (H)).map (directContinuous c F s) x) := by
  have he := congrArg (H).map (a.localized_eq F s)
  erw [Functor.map_comp, (L).map_comp, Functor.map_comp] at he
  exact ConcreteCategory.congr_hom he x

section

/-- Defining formula for `periodCechToModelOfIntegral`. -/
theorem periodCechToModelOfIntegral_eq (c : Cyclo p) [PeriodPair c]
    (h : PeriodCech.Normalization c)
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    periodCechToModelOfIntegral c h F s =
      PeriodCech.periodCechToModelOfConstants c F s
        (PeriodCech.preservesConstants_of_integral c F s (h F s)) := by
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega
