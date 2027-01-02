module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementWitt
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Cech

/-!
# Reindexing after sheafification

Paper: Complete I.3.5.3.1, p. 102. Pull back the evaluated cochains through the
map of pro-objects. Use only the naturality of the evaluation homomorphism.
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

section Pull
open FixedCech
attribute [local instance 2000] frameSheafify frameGrothendieck

variable {D : Type 1} [Category.{0} D] [HasFiniteLimits D] (A : Data D)
  {p : Nat.Primes} [hp : Fact p.val.Prime] (Γ : Dᵒᵖ ⥤ CommRingCat.{0})
  {Y Y' : (objects A).FullSubcategoryᵒᵖ}

local notation "q" => p.val
local notation "I" => integralPresheaf A Γ
local notation "W" => wittSheaf q (tiltedSheaf A Γ q)
local notation "C" i:max => Functor.obj (completedColimit A Γ q) i

theorem pull_eval (g : Y ⟶ Y')
    (h : Fact ¬IsUnit (q : (C Y : CommRingCat))) (h' : Fact ¬IsUnit (q : (C Y' : CommRingCat)))
    (x : WittVector q (PreTilt (C Y : CommRingCat) q)) :
    @wittEvaluation _ _ _ A p hp Γ Y' (C Y' : CommRingCat) _ h'
      (completionMod q ((I).obj Y' : CommRingCat))
        (@pullWitt q hp ((I).obj Y) ((I).obj Y') h h' ((I).map g) x) =
      ((W).obj.map g).hom (@wittEvaluation _ _ _ A p hp Γ Y (C Y : CommRingCat) _ h
        (completionMod q ((I).obj Y : CommRingCat)) x) :=
  (@PeriodCech.evaluatePull _ _ _ A p hp Γ Y Y' (C Y : CommRingCat) _ h
    (completionMod q ((I).obj Y : CommRingCat)) g (C Y' : CommRingCat) _ h'
    (completionMod q ((I).obj Y' : CommRingCat))
    ((completeRing q).map ((I).map g)).hom (completionMod_natural q _) x).symm

end Pull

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

local instance limitsEvaluationRefinement : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn


open FixedCech
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => frameFibrePowers c F k
local notation "Z'" k:max => periodFibrePowers c F s k
local notation "H" k:max => (Fin k → gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c])
local notation "H'" k:max => (Fin k → gamma q s.val.card 𝒪[Cyclo.C c])
local notation "π" => frameSlots c F s
local notation "j" k:max => functions c b U V π φ k
local notation "r" k:max => onPowers (restrictTower c F s) (Z k) (Z' k)
local notation "t" k:max => restrictStages (restrictTower c F s) (Z k) (Z' k)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

attribute [local instance] scalarTopology scalarDiscrete
attribute [local instance] frameNerve_nonunit periodNerve_nonunit nerve_nonunit

local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "D'ₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z' k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "C'ₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z' k)))
local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "T'ₖ" k:max => WittVector q (PreTilt (C'ₖ k : CommRingCat) q)
local notation "L" k:max => LocallyConstant (H k) (plus c b U)
local notation "L'" k:max => LocallyConstant (H' k) (plus c b V)
local notation "Rep" J:max => kummerRepresentation c b J
local notation "gₖ" k:max =>
  @pullWitt q hp (Dₖ k) (D'ₖ k) (frameNerve_nonunit c E F k)
    (periodNerve_nonunit c F s k) (CategoryTheory.Functor.map I (Quiver.Hom.op (r k)))

attribute [local instance 2000] frameSheafify frameGrothendieck

local notation "WSh" => wittSheaf q (tiltedSheaf S Γ q)
local notation "ev" k:max => @wittEvaluation _ _ _ S p hp Γ (op (PowerPresentation.Z (Z k))) (Cₖ k : CommRingCat) _
  (frameNerve_nonunit c E F k) (completionMod q (Dₖ k : CommRingCat))
local notation "ev'" k:max => @wittEvaluation _ _ _ S p hp Γ (op (PowerPresentation.Z (Z' k))) (C'ₖ k : CommRingCat) _
  (periodNerve_nonunit c F s k) (completionMod q (D'ₖ k : CommRingCat))

theorem eval_reindex (k : ℕ) (x : Tₖ k) :
    (ev' k) ((gₖ k) x) =
      ((WSh).obj.map (r k).op).hom ((ev k) x) := by
  have he := @pull_eval _ _ _ S p hp Γ (op (Z k).Z) (op (Z' k).Z) (r k).op
    (frameNerve_nonunit c E F k) (periodNerve_nonunit c F s k) x
  exact he

local instance weakEvaluation : TopologicalSpace (WittVector q (PreTilt (Completed c b U) q)) :=
  weakTopology c b U
local instance ringEvaluation : IsTopologicalRing (WittVector q (PreTilt (Completed c b U) q)) :=
  topologicalWitt c b U
local instance weakEvaluation' : TopologicalSpace (WittVector q (PreTilt (Completed c b V) q)) :=
  weakTopology c b V
local instance ringEvaluation' : IsTopologicalRing (WittVector q (PreTilt (Completed c b V) q)) :=
  topologicalWitt c b V

/-- The restriction of the section of the Witt sheaf equals evaluation of the inflation. -/
theorem evaluation_reindex (k : ℕ) (x : (continuousCochains c b U).X k) :
    cochainEvaluation c F s k (((frameInflate c F s).f k).hom x) =
      ((WSh).obj.map (r k).op).hom (frameEvaluation c E F k x) := by
  obtain ⟨y, rfl⟩ := (frameNerveWitt c E F k).surjective x
  have h : (periodNerveWitt c F s k).symm
      (((frameInflate c F s).f k).hom (frameNerveWitt c E F k y)) = (gₖ k) y :=
    (periodNerveWitt c F s k).symm_apply_eq.mpr (witt_reindex c F s k y)
  have h₀ : frameEvaluation c E F k (frameNerveWitt c E F k y) = (ev k) y := by
    rw [frameEvaluation_eq]
    exact congrArg (ev k) ((frameNerveWitt c E F k).symm_apply_apply y)
  rw [cochainEvaluation_eq, h₀]
  exact (congrArg (ev' k) h).trans (eval_reindex c F s k y)


end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
