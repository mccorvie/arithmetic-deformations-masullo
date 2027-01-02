module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsFamilies_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalOpen

/-!
# Witt coefficients on an ambient analytic site

Paper: Complete I.3.5.3.1, pp. 102–103. Package the scalar map and the Witt coefficients of
an ambient rigid space. For smooth affines use the existing resolution of the period sheaf.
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

/-- Analytic space with its structure on integral constants. -/
structure Space where
  space : AdicSpace.{0}
  analytic : space.IsLocallyNoetherianAnalytic
  scalars : 𝒪[c.C] →+* adicPlus.obj (op space)

/-- A geometric change preserving the specified constants. -/
structure Map (S T : Space c) where
  hom : T.space ⟶ S.space
  scalar : (adicPlus.map hom.op).hom.comp S.scalars = T.scalars

/-- The original analytic space on a smooth affine. -/
@[expose] def affine (R : smoothZ.FullSubcategory) : Space c :=
  ⟨affineGeneric c R, affineGeneric_isLocallyNoetherianAnalytic c R, affineGenericScalars c R⟩

variable (E : Space c)
local notation "X" => Space.space E
local notation "hX" => Space.analytic E
local notation "aₓ" => Space.scalars E
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" => LargeRing (Ainf c)
local notation "JX" => ProEtale.analyticTopology X hX
local notation "Dₓ" => ProEtale.analyticData X hX
local notation "Γₓ" => analyticPlus X
local notation "Int" => integralPresheaf Dₓ Γₓ
local notation "Ĉ" => completedColimit Dₓ Γₓ q
local notation "W₀" => WittVector q (PreTilt O q)
local notation "Mₓ" => analyticPeriodModule c aₓ hX
local notation "Kₓ" => analyticPeriodComplex c aₓ hX

local instance analyticLimits : HasFiniteLimits (AnalyticEtale X) := finiteLimits hX

/-- The constants from `𝒪_C` in the completed integral sections on any pro-object. -/
@[expose] def completedBase (Y : (AnalyticProEtale X hX)ᵒᵖ) : O →+* (Ĉ).obj Y :=
  (algebraMap _ PComp(q, (Int).obj Y)).comp
    ((integralBase Dₓ Γₓ c (analyticScalars c aₓ hX)).app Y).hom

theorem completedBase_map {Y Z : (AnalyticProEtale X hX)ᵒᵖ} (u : Y ⟶ Z) :
    ((Ĉ).map u).hom.comp (completedBase c E Y) = completedBase c E Z := by
  refine RingHom.ext fun a => (extend_of q _ _).trans (congrArg (algebraMap _ _) ?_)
  exact (ConcreteCategory.congr_hom ((integralBase Dₓ Γₓ c
    (analyticScalars c aₓ hX)).naturality u) a).symm

/-- The constants from `𝔸_inf(𝒪_C)` in the sections of `𝔸_inf` on any pro-object. -/
@[expose] def ainfBase (Y : (AnalyticProEtale X hX)ᵒᵖ) :
    W₀ →+* (Ĉ ⋙ specialTilt q ⋙ fullWitt q).obj Y :=
  WittVector.map ((tiltMap q (completedBase c E Y)).comp (tiltEquiv q O).symm.toRingHom)

theorem ainfBase_map {Y Z : (AnalyticProEtale X hX)ᵒᵖ} (u : Y ⟶ Z) :
    ((Ĉ ⋙ specialTilt q ⋙ fullWitt q).map u).hom.comp (ainfBase c E Y) = ainfBase c E Z := by
  change (WittVector.map (tiltMap q ((Ĉ).map u).hom)).comp (WittVector.map _) = _
  rw [← WittVector.map_comp, ← RingHom.comp_assoc, ← tiltMap_comp, completedBase_map c E]
  rfl

/-- Linearized sections of the Witt presheaf. -/
@[expose] def siteAinfModules : (AnalyticProEtale X hX)ᵒᵖ ⥤ ModuleCat.{1} A :=
  constantModules (Ĉ ⋙ specialTilt q ⋙ fullWitt q)
    (fun Y => (ainfBase c E Y).comp (periodCoefficients c))
    (fun i => congrArg (fun r => r.comp (periodCoefficients c)) (ainfBase_map c E i))

/-- Computation data on this site. Keeping the choice of resolution
explicit allows use of the prescribed representative on an affine. -/
structure Resolution where
  comparison : siteAinfModules c E ⟶ (Mₓ).obj
  formula : ∀ (Y : (AnalyticProEtale X hX)ᵒᵖ) (x : (Ĉ ⋙ specialTilt q ⋙ fullWitt q).obj Y),
    (comparison.app Y).hom (ULift.up x) = ((wittToSheaf Dₓ Γₓ q).app Y).hom (ULift.up x)
  model : InjectiveModel Kₓ
  rep : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ model.complex
  unit : (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (Mₓ) ≫
    DerivedCategory.Q.map rep ≫ model.iso.hom = FixedCech.completionUnit JX A q (Mₓ)

/-- Use the actual affine calculation. -/
@[expose] def onAffine (R : smoothZ.FullSubcategory) : Resolution c (affine c R) :=
  ⟨PrincipalCech.ainfToSheaf c R, PrincipalCech.ainfToSheaf_apply c R,
    PrincipalCech.periodModel c R, PrincipalCech.unitRepresentative c R,
    PrincipalCech.unitRepresentative_completionUnit c R⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
