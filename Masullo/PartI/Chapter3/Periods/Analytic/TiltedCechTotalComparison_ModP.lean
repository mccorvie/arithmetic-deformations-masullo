module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Derived
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_ModP_Imports

/-!
# Derived reduction of analytic period sections

Paper: BMS §5 and §9. We express derived reduction by a distinguished
triangle whose first arrow is multiplication by the prime.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti AnalyticSite
open DerivedCategory Pretriangulated
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local instance reductionGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (J : GrothendieckTopology D) [HasSheafify J AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf J AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}

local instance reductionInjectives {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D) :
    EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{1}) :=
  Masullo.ADIV.CoefficientReduction.enoughDiagrams

/-- Evaluation of an abelian sheaf in the bounded-below derived category. -/
@[expose] def derivedSections {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D)
    (Y : D) (F : Sheaf J AddCommGrpCat.{1}) : DerivedCategory AddCommGrpCat.{1} :=
  let G := sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op Y)
  Plus.ι.obj (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj F))

/-- Derived tensor with the two-term free resolution of the prime field. -/
@[expose] def ModPrime (p : ℕ) (K L : DerivedCategory AddCommGrpCat.{1}) : Prop :=
  ∃ (s : K ⟶ L) (t : L ⟶ K⟦(1 : ℤ)⟧), Triangle.mk (p • 𝟙 K) s t ∈ distTriang _

section

private theorem reduce_tower {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D)
    (p : ℕ) [Fact p.Prime] (F : Sheaf J CommRingCat.{1})
    (hF : ∀ V, PerfectRing (F.obj.obj V) p) (hz : ∀ V, (p : F.obj.obj V) = 0)
    (Y : D) {K : DerivedCategory AddCommGrpCat.{1}}
    (e : K ≅ derivedTower J Y (finiteWittTower p F)) :
    ModPrime p K (derivedSections J Y (additiveSheaf F)) :=
  reduction_triangle (sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op Y))
    p _ _ (tail_shortExact p F hF hz) e

end

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {X : AdicSpace.{0}} (b : 𝒪[c.C] →+* adicPlus.obj (op X))

local notation "q" => (p : ℕ)
local notation "J" hX:max => ProEtale.analyticTopology X hX
local notation "W" => (ULift (Ainf c) : Type 1)
local notation "A" hX:max => analyticTilted hX q

/-- Paper: BMS §5. Derived reduction of period sections over any object
is derived evaluation of the additive tilted sheaf. -/
theorem periodSections_modP (hX : X.IsLocallyNoetherianAnalytic) (Y : AnalyticProEtale X hX) :
    ModPrime q ((forget₂ (ModuleCat.{1} W) AddCommGrpCat.{1}).mapDerivedCategory.obj
      ((derivedAt (J hX) W Y).obj (analyticPeriodComplex c b hX)))
      (derivedSections (J hX) Y (additiveSheaf (A hX))) :=
  reduce_tower (J hX) q (A hX) (analyticTilted_perfect c b hX) (analyticTilted_cast_zero c b hX)
    Y (periodSections c b hX Y)

/-- Paper: BMS §9. Derived reduction of the global period sections,
computed at the terminal analytic object. -/
theorem globalPeriodSections_modP (hX : X.IsLocallyNoetherianAnalytic) :
    letI := AnalyticEtale.finiteLimits hX
    ModPrime q ((forget₂ (ModuleCat.{1} W) AddCommGrpCat.{1}).mapDerivedCategory.obj
      ((RΓ (J hX) W).obj (analyticPeriodComplex c b hX)))
      (derivedSections (J hX) ((ν (ProEtale.analyticData X hX)).obj (AnalyticEtale.base hX))
        (additiveSheaf (A hX))) := by
  let := AnalyticEtale.finiteLimits hX
  exact reduce_tower (J hX) q (A hX) (analyticTilted_perfect c b hX) (analyticTilted_cast_zero c b hX)
    _ (globalPeriodSections c b hX)

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
