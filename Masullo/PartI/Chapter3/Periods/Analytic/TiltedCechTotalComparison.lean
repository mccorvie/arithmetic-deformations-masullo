module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Global
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Bridge
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Scalars
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Imports

/-!
# The tilted Čech comparison on the enlarged Kummer tower

Paper: Complete I.3.5.3.1, p. 102, via BMS §9. This specialization uses
the literature result only for the admissible fibre powers. The comparison
is in the derived category of abelian groups in the universe of the site.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits ProEtale TauCeti
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "u" => affineGenericBase c E
local notation "A" => analyticTilted hn p.val
local notation "W" => WittVector p.val (PreTilt 𝒪[Cyclo.C c] p.val)

/-- Paper: BMS §9, Lemma 9.12(i), p. 75. The additive comparison of
the derived reductions, for the geometric action on the tilted sheaf.
The sole acyclicity input is the literature theorem on admissible objects.
The second conclusion transfers this to any compatible small module model. -/
theorem geometricComparison [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
    (I : InjectiveResolution (additiveSheaf A)) :
    AdditiveComparison c F s (geometricScalars c u) I ∧
    ∀ {C D : DerivedCategory (ModuleCat.{0} W)} (g : C ⟶ D),
      ReducedConeModel c F s I g → AlmostModPrime c g := by
  have h := bms_5_5_tilted_acyclicity c hn u
  exact ⟨comparison_of_admissible c F s h I, fun g => almostModPrime_of_model c F s I g h⟩

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
