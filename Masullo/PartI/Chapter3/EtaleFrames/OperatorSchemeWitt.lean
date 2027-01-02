module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeAnalytic

/-!
# Restriction of Witt coefficients

Paper: Complete I.3.5.3.1, pp. 102–103. Describe how the Witt coefficients change under maps
of analytic spaces, keeping the homomorphism on scalars explicit.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued
open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition CoverRows
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

variable {E E₂ : Space c} (f : Map c E E₂)
local notation "q" => (p : ℕ)
local notation "X" => Space.space E
local notation "Y" => Space.space E₂
local notation "hX" => Space.analytic E
local notation "hY" => Space.analytic E₂
local notation "m" => Map.hom f
local notation "F₀" => proChange m hX hY
local notation "aₓ" => Space.scalars E
local notation "aᵧ" => Space.scalars E₂
local notation "SX" => ProEtale.analyticData X hX
local notation "SY" => ProEtale.analyticData Y hY
local notation "Int" => integralChange m hX hY
local notation "W" => specialTilt q ⋙ fullWitt q
local notation "Pₓ" => completedColimit SX (analyticPlus X) q ⋙ W
local notation "Pᵧ" => completedColimit SY (analyticPlus Y) q ⋙ W

theorem completedBase_change (P : (AnalyticProEtale X hX)ᵒᵖ) :
    ((completeRing q).map ((Int).app P)).hom.comp (completedBase c E P) =
      completedBase c E₂ ((F₀).op.obj P) := by
  have e := NatTrans.congr_app (integral_base_change c m hX hY aₓ aᵧ
    f.scalar) P
  exact RingHom.ext fun a => (extend_of q _ _).trans (congrArg (algebraMap _ _)
    (ConcreteCategory.congr_hom e a))

/-- Restriction of the Witt presheaf, before extension of the module universe. -/
@[expose] def wittRestriction : Pₓ ⟶ (F₀).op ⋙ Pᵧ :=
  Functor.whiskerRight (Int) (completeRing q ⋙ W)

theorem ainfBase_change (P : (AnalyticProEtale X hX)ᵒᵖ) :
    ((wittRestriction c f).app P).hom.comp (ainfBase c E P) =
      ainfBase c E₂ ((F₀).op.obj P) := by
  change (WittVector.map (tiltMap q ((completeRing q).map ((Int).app P)).hom)).comp
    (WittVector.map ((tiltMap q (completedBase c E P)).comp _)) = _
  erw [← WittVector.map_comp, ← RingHom.comp_assoc, ← tiltMap_comp, completedBase_change c f]
  rfl

/-- The linear map on the presheaves of Witt vectors of the tilted completed sections. -/
@[expose] def siteWittBase : siteAinfModules c E ⟶ (F₀).op ⋙ siteAinfModules c E₂ :=
  constantModulesMap (F := Pₓ) (G := (F₀).op ⋙ Pᵧ)
    (a := fun P => (ainfBase c E P).comp (periodCoefficients c))
    (a' := fun P => (ainfBase c E₂ ((F₀).op.obj P)).comp (periodCoefficients c))
    (fun i => congrArg (fun r => r.comp (periodCoefficients c)) (ainfBase_map c E i))
    (fun i => congrArg (fun r => r.comp (periodCoefficients c)) (ainfBase_map c E₂ ((F₀).op.map i)))
    (wittRestriction c f)
    (fun P => congrArg (fun r => r.comp (periodCoefficients c)) (ainfBase_change c f P))

theorem siteWittBase_apply (P : (AnalyticProEtale X hX)ᵒᵖ) (x : (Pₓ).obj P) :
    ((siteWittBase c f).app P).hom (ULift.up x) =
      ULift.up (((wittRestriction c f).app P).hom x) := rfl

local notation "wc" => wittModuleChange c m hX hY aₓ aᵧ (Map.scalar f)
variable (L : Resolution c E) (H : Resolution c E₂)
theorem siteWitt_square :
    L.comparison ≫ (wc).hom =
      siteWittBase c f ≫ Functor.whiskerLeft (F₀).op (H.comparison) := by
  apply NatTrans.ext
  funext P
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x⟩ := x
  let := finiteLimits hX
  let := finiteLimits hY
  let v := ((L.comparison).app P).hom (ULift.up x)
  let y := ((wittRestriction c f).app P).hom x
  refine Eq.trans (wittModuleChange_apply c m hX hY aₓ aᵧ f.scalar P v) ?_
  refine Eq.trans (congrArg ((wittChange m hX hY q).hom.app P).hom (L.formula P x)) ?_
  refine (wittToSheaf_change m hX hY q P x).trans ?_
  refine (H.formula ((F₀).op.obj P) y).symm.trans ?_
  exact congrArg ((H.comparison).app ((F₀).op.obj P)).hom (siteWittBase_apply c f P x).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
