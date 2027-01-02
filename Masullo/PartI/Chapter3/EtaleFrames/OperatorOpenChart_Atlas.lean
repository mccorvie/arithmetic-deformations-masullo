module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenChart_Criterion
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRefine_Sheaf
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlasOpens

/-!
# The atlas diagram of sheafified décalage comparisons

Paper: Complete I.3.5.3.1, pp. 102–103. Use the localization criterion on each piece of the actual atlas, including the empty intersections. Evaluation detects invertibility in the derived category of diagrams.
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

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (A : Principal.Atlas)
open PointwiseEta Principal.AtlasOpens

local notation "D₀" z:max => smoothModel c z
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "rig" z:max => rigid_analytic (D₀ z)
local notation "gnd" z:max => Specialization.scalars (D₀ z)
local notation "r" => Principal.Atlas.base A
local notation "μ" => periodMu c
open scoped TensorProduct
local notation "O" => 𝒪[Cyclo.C c]
local notation "B" => Analytification.sp (algebraMap O
  (O ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj r)))
local notation "J" => formalZariski B
local notation "P" => Functor.obj (RνFormal R₀ (D₀ r)) (formalPeriodComplex c (D₀ r))

theorem atlas_unit (hw : ∀ Z : Principal.Piece A.base,
      WittOnOpen c (smoothFormalMap c Z.base) (rig r) (rig Z.ring) (gnd r) (gnd Z.ring)
        (formalMap_scalars c (D₀ Z.ring) (D₀ r) (smoothModelMap c Z.base)
          (smoothModelMap_over c Z.base)))
    (h : ∀ W, Marked.CoverCriterion c W) :
    IsIso (siteUnit μ J (tA c A) P) := by
  apply siteUnit_isIso
  intro i
  exact piece_unit_of_cover c (X A i) (hw _) h

/-- Comparison on the actual system of analytic and formal opens of an atlas. -/
theorem atlas_eta (hw : ∀ Z : Principal.Piece A.base,
      WittOnOpen c (smoothFormalMap c Z.base) (rig r) (rig Z.ring) (gnd r) (gnd Z.ring)
        (formalMap_scalars c (D₀ Z.ring) (D₀ r) (smoothModelMap c Z.base)
          (smoothModelMap_over c Z.base)))
    (h : ∀ W, Marked.CoverCriterion c W) :
    IsIso (chartEta c A.base (xA c A) (tA c A) (Principal.AtlasOpens.comparison c A).hom) :=
  chartEta_isIso c A.base (xA c A) (tA c A) (Principal.AtlasOpens.comparison c A).hom
    (atlas_unit c A hw h)

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
