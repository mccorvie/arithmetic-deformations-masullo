module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Completion

/-!
# Pullback to the rigid model on a whole diagram of opens

Paper: Complete I.3.5.3.1, pp. 102–103. The completed coefficient comparison for an affine chart is compatible with the actual pullback to the formal model, including its chosen maps on the opens.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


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


theorem smoothTransport_square
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (x' : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    (z : I ⥤ (AnalyticProEtale (ModelCover.rigid D) hD)ᵒᵖ)
    (z' : I ⥤ (AnalyticProEtale (ModelCover.rigid D') hD')ᵒᵖ)
    (g : x ⋙ (proChange m hX hD).op ⟶ z) (g' : x' ⋙ (proChange m' hY hD').op ⟶ z')
    (j : x ⋙ (u).op ⟶ x') (k : z ⋙ (v).op ⟶ z')
    (hx : ∀ i, IsSubterminal (x.obj i).unop) :
    periodAcross c m hX hD a b (smoothModelRigidIso_scalars c E) x z g ≫
        PointwiseEta.sectionsAcross L L' v z z' k
          (formalPeriodComplex_pullback c D' D (smoothModelMap c f) (smoothModelMap_over c f)) =
      periodAcross c r hX hY a a' (affineGenericScalars_natural c f) x x' j ≫
        periodAcross c m' hY hD' a' b' (smoothModelRigidIso_scalars c E') x' z' g' := by
  erw [← smooth_periodAcross c f z z' k]
  exact periodAcross_square c m n hX hD hD' a b b' r m' hY a'
    (smoothModelRigidIso_natural c f) (smoothModelRigidIso_scalars c E) hn
    (affineGenericScalars_natural c f) (smoothModelRigidIso_scalars c E') x z z' x' g k j g' hx

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
