module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeAnalytic

/-!
# Resolution of the completed Witt sheaf

Paper: Complete I.3.5.3.1, pp. 102–103. Choose the ambient resolution and verify its
comparison with the completed Witt sheaf. The construction also covers an empty rigid space.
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

variable (E : Space c)
local notation "X₀" => Space.space E
local notation "hX" => Space.analytic E
local notation "aₓ" => Space.scalars E
local notation "q" => (p : ℕ)
local notation "A" => LargeRing (Ainf c)
local notation "JX" => ProEtale.analyticTopology X₀ hX
local notation "Dₓ" => ProEtale.analyticData X₀ hX
local notation "Γₓ" => analyticPlus X₀
private def ambientModule : Sheaf JX (ModuleCat.{1} A) := analyticPeriodModule c aₓ hX
local notation "Mₓ" => ambientModule c E
local notation "Kₓ" => analyticPeriodComplex c aₓ hX

local instance resolutionLimits : HasFiniteLimits (AnalyticEtale X₀) := finiteLimits hX

private def ainfToSheafAt (Y : (AnalyticProEtale X₀ hX)ᵒᵖ) :
    (siteAinfModules c E).obj Y ⟶ (Mₓ).obj.obj Y :=
  ConcreteCategory.ofHom (C := ModuleCat.{1} A) (X := (siteAinfModules c E).obj Y)
    (Y := (Mₓ).obj.obj Y)
    { toFun := fun x => show (Mₓ).obj.obj Y from ((wittToSheaf Dₓ Γₓ q).app Y).hom x
      map_add' := fun x y => map_add ((wittToSheaf Dₓ Γₓ q).app Y).hom x y
      map_smul' := fun r x => (map_mul ((wittToSheaf Dₓ Γₓ q).app Y).hom
        (ULift.up (ainfBase c E Y (periodCoefficients c r))) x).trans
          (congrArg (· * ((wittToSheaf Dₓ Γₓ q).app Y).hom x)
            (wittToSheaf_base Dₓ Γₓ c (analyticScalars c aₓ hX) Y r.down)) }

private def toSheaf : siteAinfModules c E ⟶ (Mₓ).obj where
  app Y := ainfToSheafAt c E Y
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((wittToSheaf Dₓ Γₓ q).naturality f) x)

theorem periodComplex_bounded : TStructure.t.plus (Kₓ) := by
  have := completeTowerInjectives JX (ULift.{1} (Ainf c))
  have := towerLimitAdditive (M := Sheaf JX (ModuleCat.{1} (ULift.{1} (Ainf c))))
  rw [analyticPeriodComplex_eq, completeDerived_eq]
  exact ObjectProperty.FullSubcategory.property _

/-- Existence of comparison data without an affineness assumption. -/
theorem hasResolution : Nonempty (Resolution c E) := by
  let M := (exists_injectiveModel _ (periodComplex_bounded c E)).some
  let u := (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app (Mₓ) ≫ FixedCech.completionUnit JX A q (Mₓ)
  refine ⟨toSheaf c E, fun _ _ => rfl, M, M.lift _ u, ?_⟩
  erw [M.lift_spec _ u]
  exact Iso.hom_inv_id_app_assoc _ _ _

/-- The chosen resolution on a general analytic space. -/
@[expose] def resolve : Resolution c E := (hasResolution c E).some

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
