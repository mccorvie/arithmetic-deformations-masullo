module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Integral
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Powers
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Stages
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Boundary
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Cochains

/-!
# The normalized Kummer nerve and the comparison with sections

Paper: Complete I.3.5.3.1, p. 102, via BMS §§5, 9 and BS Theorem 17.2.
The actual analytic charts compute the integral presheaf at the source
of the cover. The Witt evaluation below keeps the finite sheafification
conditions explicit. Perfectoidness alone does not supply this comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic


variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "V" => periodTower c F s
local notation "M" n:max => (periodModel c F s n)
local notation "D" n:max => FiniteModel.chart (M n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Y" => op (periodObject c F s)

local instance nerveLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ


/-- The colimit also agrees with the existing abstract diagram via the
two canonical identifications with the same integral closure. -/
def periodPlusColimitIso : (I).obj Y ≅ colimit (plusDiagram c b U) :=
  periodIntegralIso c F s ≪≫ (plusColimitIso c b U).symm

/-- Paper: Complete I.3.5.3.1, p. 102. This is the actual pro-étale cover
of the base, with integral perfectoid completed colimit. -/
theorem periodIntegralPerfectoidCover :
    Sieve.generate (Presieve.singleton (periodCover c F s)) ∈
      analyticTopology X hn ((ν_X X hn).obj (AnalyticEtale.base hn)) ∧
    IsProEtale S (periodCover c F s).hom ∧
    Perfectoid.IsIntegralPerfectoid q ((completedColimit S Γ q).obj Y) :=
  ⟨periodCover_mem c F s, periodCover_isProEtale c F s, periodCompleted_perfectoid c F s⟩

/-- The special fibre before sheafification is unchanged by completion. -/
def periodReduction : ModP B q ≃+* ModP ((I).obj Y) q :=
  (completionMod q ↥P).trans
    ((reduction q).mapIso (periodIntegralIso c F s)).commRingCatIsoToRingEquiv.symm

local notation "Z" => (I ⋙ reduction q) ⋙ liftRing

/-- Modulo p, the comparison into sections of the sheafification. -/
def periodSpecial : ModP B q →+* (sheafify (ProEtaleSite S) Z).obj Y :=
  specialMap (p := p) S Γ Y (periodReduction c F s)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "W" => WittVector q (PreTilt B q)
local notation "Aᵢ" => wittSheaf q (tiltedSheaf S Γ q)

/-- Paper: Complete I.3.5.3.1, p. 102, BMS Definition 5.4. Ordinary
evaluation from the Witt coefficients to the actual sheaf on the tower. -/
def periodWittEvaluation : W →+* (Aᵢ).obj.obj Y :=
  wittEvaluation (p := p) S Γ Y (periodReduction c F s)

/-- An explicit sufficient analytic condition. Surjectivity is required
only after applying one Frobenius to the sheafified mod p sections. -/
theorem periodWittEvaluation_bijective
    (hi : Function.Injective (periodSpecial c F s))
    (hf : ∀ y, ∃ x, periodSpecial c F s x =
      ((sheafifyMap (ProEtaleSite S) (Functor.whiskerRight
        (Functor.whiskerLeft I (specialFrob q)) liftRing)).app Y).hom y) :
    Function.Bijective (periodWittEvaluation c F s) :=
  wittEvaluation_bijective (p := p) S Γ Y (periodReduction c F s) hi hf

end Masullo.Foundations.PrismaticSite.AOmega
