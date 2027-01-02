module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenPeriod_Specialization
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Affine

/-!
# The formal model restricted to an open affine

Paper: Complete I.3.5.3.1, pp. 102–103. Pull the actual period morphism across the localization of the analytic site. An isomorphism of its inverse image identifies the presheaf décalage on the formal chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace OpenRows


open FixedCech ConstantsArrow CoverRows PullbackClosure ProperPullback FormalLeg
open TauCeti.AdicSpace ProEtale TauCeti GlobalComparison AnalyticSite Analytification AnalyticEtale
open DirectComparison.Refinement
open scoped NormedField Valued
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck towerLimitAdditive
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open Stacks.DerivedFunctor PullbackFinal PrincipalOpens ConstantsAssembly
variable {I : Type} [SmallCategory I]

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')

local notation "X" => affineGeneric c E
local notation "Y" => affineGeneric c E'
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hY" => affineGeneric_isLocallyNoetherianAnalytic c E'
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "hD" => rigid_analytic D
local notation "hD'" => rigid_analytic D'
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology X hX
local notation "K" => ProEtale.analyticTopology Y hY
local notation "L" => ProEtale.analyticTopology (ModelCover.rigid D) hD
local notation "L'" => ProEtale.analyticTopology (ModelCover.rigid D') hD'
local notation "a" => affineGenericScalars c E
local notation "a'" => affineGenericScalars c E'
local notation "b" => Specialization.scalars D
local notation "b'" => Specialization.scalars D'
local notation "m" => Iso.hom (smoothModelRigidIso c E)
local notation "m'" => Iso.hom (smoothModelRigidIso c E')
local notation "n" => smoothFormalMap c f
local notation "r" => affineGenericMap c f
local notation "hn" => formalMap_scalars c D' D (smoothModelMap c f) (smoothModelMap_over c f)
local notation "u" => proChange r hX hY
local notation "v" => proChange n hD hD'


open scoped TensorProduct
local notation "O" => 𝒪[Cyclo.C c]
local notation "B₁" => Analytification.sp (algebraMap O (O ⊗[ℤ] E.obj))
local notation "B₂" => Analytification.sp (algebraMap O (O ⊗[ℤ] E'.obj))
local notation "J₁" => formalZariski B₁
local notation "J₂" => formalZariski B₂
local notation "U" => formalOpenMap (smoothModelMap c f) (smoothModelMap_over c f)
local notation "ν" => ν_formal D
local notation "ν'" => ν_formal D'

local notation "M₁" => FormalOpens (formalSpace B₁)
local notation "M₂" => FormalOpens (formalSpace B₂)
local notation "P₁" => AnalyticProEtale (ModelCover.rigid D) hD
local notation "P₂" => AnalyticProEtale (ModelCover.rigid D') hD'
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "ρ" w0:max => Functor.obj (Functor.whiskeringLeft _ _ V) w0
local notation "der" F:max => Functor.mapDerivedCategory F

/-- Comparison of the unsheafified complexes of the two formal models. -/
def formalOpenIso {F : M₂ ⥤ M₁} {G : P₂ ⥤ P₁} [G.Full] [G.Faithful]
    [G.IsContinuous L' L] (adj : G ⊣ v) (hs : Supported adj) (i : F ⋙ ν ≅ ν' ⋙ G)
    (hf : IsIso ((derivedPull L L' R₀ v).map
      (formalPeriodComplex_pullback c D' D (smoothModelMap c f) (smoothModelMap_over c f)))) :
    (der (ρ F.op)).obj (formalDecalage c D) ≅ formalDecalage c D' := by
  let e := chartSections L L' adj hs
    (formalPeriodComplex_pullback c D' D (smoothModelMap c f) (smoothModelMap_over c f)) hf
  exact etaComparison F (periodMu c)
    (sectionComparison F J₁ J₂ G L L' ν ν' i e)

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
