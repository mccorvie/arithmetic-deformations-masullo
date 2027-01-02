module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementCoordinates
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementFunctions
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementNerve
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Nerve

/-!
# Reindexing on the integral nerve

Paper: Complete I.3.5.3.1, p. 102. The map of finite models acts on sections by the
same reindexing of all tensor factors. The formula passes to the pro-object.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued Simplicial
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => p.val
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Γ" => analyticPlus X
local notation "S" => ProEtale.analyticData X hn
local notation "φ" => EnlargedKummer.reindex c b U V _ (periodUnits_frame c F s)

local instance limitsIntegralRefinement : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn


open FixedCech
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => frameFibrePowers c F k
local notation "Z'" k:max => periodFibrePowers c F s k
local notation "H" k:max => (Fin k → gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c])
local notation "H'" k:max => (Fin k → gamma q s.val.card 𝒪[Cyclo.C c])
local notation "W" k:max => PowerPresentation.W (Z k)
local notation "W'" k:max => PowerPresentation.W (Z' k)
local notation "π" => frameSlots c F s
local notation "j" k:max => functions c b U V π φ k
local notation "r" k:max => onPowers (restrictTower c F s) (Z k) (Z' k)
local notation "t" k:max => restrictStages (restrictTower c F s) (Z k) (Z' k)

theorem restrict_coordinates (k n : ℕ) (x : (Γ).obj (op ((W k).F.obj (op n)))) :
    ((periodTensorChart c F s k n).sections ((Γ).map ((t k).app (op n)).op x)).val =
      tensorMap c b U V φ k n ((frameTensorChart c E F k n).sections x).val := by
  have h := change_coordinates c b U V (k := k) (n := n) (T := affineChart c E)
    (i := frameMap c F n) (i' := ProEtale.periodMap c F s n)
    (D := frameModel c F n) (D' := periodModel c F s n)
    (w := fun a => ((Z k).leg a).app (op n)) (w' := fun a => ((Z' k).leg a).app (op n))
    (frameTensorChart c E F k n) (periodTensorChart c F s k n)
    φ ((t k).app (op n)) (atK_frame c F s n)
    (restrictTower_leg c F s k n) ((Z k).finitePower (op n)) x
  exact h

theorem integral_reindex (k : ℕ) (x : (I).obj (op (Z k).Z)) :
    periodNerveIntegral c F s k ((I).map (r k).op x) =
      (j k) (frameNerveIntegral c E F k x) := by
  obtain ⟨n, y, rfl⟩ := frameIntegral_surj c E F k x
  have ht := sectionLeg_nat («S» := S) («Y» := (Z k).Z) («Z» := (Z' k).Z)
    (W k) (W' k) Γ (r k) (t k) (onPowers_rep (restrictTower c F s) (Z k) (Z' k)) n
  have hm := ConcreteCategory.congr_hom ht y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hm
  erw [hm]
  apply LocallyConstant.ext
  intro g
  apply Subtype.ext
  refine (period_tensor_eval c F s k n _ g).trans ?_
  rw [restrict_coordinates, tensorPoint_reindex]
  refine (congrArg (φ).generic (frame_tensor_eval c E F k n y (project c π ∘ g)).symm).trans ?_
  exact ((φ).onPlus_val _).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
