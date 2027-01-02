module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittCech
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Ready

/-!
# Factorization through actual Witt Čech complexes

Paper: Complete I.3.5.3.1–2, pp. 102–104. Use the already proved geometric scalar maps
at both frames to compare the unlocalized arrows before completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "C₀" => Stage(q, c, VerySmallFrame.d H, VerySmallFrame.torus H, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "b''" => EnlargedKummer.coeff c H
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t
local notation "W" => periodUnits c H v



local notation "Xₛ" => affineGeneric c E
local notation "Xₜ" => affineGeneric c E'
local notation "hₛ" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hₜ" => affineGeneric_isLocallyNoetherianAnalytic c E'
local notation "m" => affineGenericMap c f
local notation "φ" => affineGeneric.affineMap c f
local notation "bc" => AnalyticEtale.baseChange m hₜ
local notation "Mₛ" n:max => periodModel c F s n
local notation "Mₜ" n:max => periodModel c G t n

open DirectComparison.BasePowers
attribute [local instance] analyticPowerLimits analyticPowerPreserves

local notation "Z" k:max => periodFibrePowers c F s k
local notation "Z'" k:max => periodFibrePowers c G t k
local notation "Wₛ" k:max => PowerPresentation.W (Z k)
local notation "Wₜ" k:max => PowerPresentation.W (Z' k)
local notation "pc" => proChange m hₛ hₜ
local notation "Yₛ" k:max n:max => Functor.obj (Stages.F (Wₛ k)) (op n)
local notation "Yₜ" k:max n:max => Functor.obj (Stages.F (Wₜ k)) (op n)
local notation "aₛ" => AnalyticEtale.toAdic Xₛ
local notation "aₜ" => AnalyticEtale.toAdic Xₜ
local notation "aΓ" => analyticPlus Xₛ
local notation "aΓ'" => analyticPlus Xₜ


attribute [local instance] fibreTarget

local notation "Sₛ" => ProEtale.analyticData Xₛ hₛ
local notation "Sₜ" => ProEtale.analyticData Xₜ hₜ
local notation "Iₛ" => integralPresheaf Sₛ aΓ
local notation "Iₜ" => integralPresheaf Sₜ aΓ'
local notation "Lₛ" k:max => Functor.obj Iₛ (op (PowerPresentation.Z (Z k)))
local notation "Lₜ" k:max => Functor.obj Iₜ (op (PowerPresentation.Z (Z' k)))
local notation "πₛ" k:max n:max => sectionLeg (S := Sₛ) (Y := PowerPresentation.Z (Z k)) (Wₛ k) aΓ n
local notation "πₜ" k:max n:max => sectionLeg (S := Sₜ) (Y := PowerPresentation.Z (Z' k)) (Wₜ k) aΓ' n

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]

attribute [local instance] periodNerve_nonunit

local notation "Bₛ" k:max => Functor.obj (completedColimit Sₛ aΓ q) (op (PowerPresentation.Z (Z k)))
local notation "Bₜ" k:max => Functor.obj (completedColimit Sₜ aΓ' q) (op (PowerPresentation.Z (Z' k)))
local notation "W₁" => wittSheaf q (tiltedSheaf Sₛ aΓ q)
local notation "W₂" => wittSheaf q (tiltedSheaf Sₜ aΓ' q)
local notation "Ψ" k:max => @wittEvaluation _ _ _ Sₛ p hp aΓ (op (PowerPresentation.Z (Z k)))
  (Bₛ k : CommRingCat) _ (periodNerve_nonunit c F s k) (completionMod q (Lₛ k : CommRingCat))
local notation "Ψ'" k:max => @wittEvaluation _ _ _ Sₜ p hp aΓ' (op (PowerPresentation.Z (Z' k)))
  (Bₜ k : CommRingCat) _ (periodNerve_nonunit c G t k) (completionMod q (Lₜ k : CommRingCat))


open GlobalComparison FixedCech AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow
open ConstantsAssembly DirectComparison.Refinement
open Masullo.Foundations.ChartSite.NormalizedLimit
open scoped Simplicial

attribute [local instance 2000] frameSheafify frameGrothendieck

local notation "Jₛ" => ProEtale.analyticTopology Xₛ hₛ
local notation "Jₜ" => ProEtale.analyticTopology Xₜ hₜ
local notation "a₀" => affineGenericScalars c E
local notation "a₁" => affineGenericScalars c E'
local notation "M₁" => analyticPeriodModule c a₀ hₛ
local notation "M₂" => analyticPeriodModule c a₁ hₜ
local notation "AR" => (ULift (Ainf c) : Type 1)
local notation "L" => largeMod (Ainf c)
local notation "wc" => wittModuleChange c m hₛ hₜ a₀ a₁ (affineGenericScalars_natural c f)

open DerivedCategory HomologicalComplex ComplexShape

local notation "hs" => PeriodCech.preservesConstants_of_integral c F s (periodNormalization c F s)
local notation "ht" => PeriodCech.preservesConstants_of_integral c G t (periodNormalization c G t)

/-- The comparison to the ordinary Witt Čech complex on the enlarged frame. -/
@[expose] def wittSource :
    (liftComplex (Ainf c)).obj (continuousCochains c b U) ⟶
      (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.obj
        (Q.obj ((PeriodCech.wittCech c F s).extend embeddingUpNat)) :=
  (PeriodCech.liftCochains _ (continuousCochains c b U)).hom ≫
    (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
      (Q.map (extendMap (PeriodCech.toWittCech c F s hs) embeddingUpNat))

theorem wittSource_factor :
    periodCechToModel c F s = wittSource c F s ≫ PeriodCech.wittCechToModel c F s := by
  erw [periodCechToModel_eq, periodCechToModelOfIntegral_eq,
    PeriodCech.periodCechToModelOfConstants_eq, wittSource]
  exact (Category.assoc _ _ _).symm

theorem wittSource_natural (h : Carries c f F G s t) :
    (liftComplex (Ainf c)).map (chartCochains c f F G s t h) ≫ wittSource c G t =
      wittSource c F s ≫
        (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
          (Q.map (extendMap (wittCechChange c f F G s t h) embeddingUpNat)) := by
  let D := (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory
  have hu := congrArg (fun g => Q.map (extendMap g embeddingUpNat))
    (toWittCech_change c f F G s t h hs ht)
  erw [extendMap_comp, extendMap_comp, Q.map_comp, Q.map_comp] at hu
  rw [wittSource, wittSource]
  erw [← Category.assoc, PeriodCech.liftCochains_natural, Category.assoc]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact (D.map_comp _ _).symm.trans ((congrArg D.map hu).trans (D.map_comp _ _))

theorem period_change_of_witt (h : Carries c f F G s t)
    (g₀ : formalProEtaleSections c (smoothModel c E) ⟶ formalProEtaleSections c (smoothModel c E'))
    (hg : (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
        (Q.map (extendMap (wittCechChange c f F G s t h) embeddingUpNat)) ≫
        PeriodCech.wittCechToModel c G t = PeriodCech.wittCechToModel c F s ≫ g₀) :
    (liftComplex (Ainf c)).map (chartCochains c f F G s t h) ≫ periodCechToModel c G t =
      periodCechToModel c F s ≫ g₀ := by
  rw [wittSource_factor, wittSource_factor, ← Category.assoc, wittSource_natural,
    Category.assoc, hg, Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
