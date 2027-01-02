module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsSite_Principal
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsGeometric_Detection

/-!
# The diagram on a marked affine chart

Paper: Complete I.3.5.3.1, pp. 102–103. The same perfectoid Čech criterion used for a marked affine chart controls the sheafification unit on every small diagram of principal opens in that chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TopologicalSpace
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly Analytification ProEtale GlobalComparison FormalLeg
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

namespace PointwiseEta

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    (Y : Marked c) {I : Type} [SmallCategory I]

local notation "A" => LargeRing (Ainf c)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ZD" => formalZariski (Analytification.sp (algebraMap O (O ⊗[ℤ] Y.base.obj)))
local notation "𝓑" => principalOpens (algebraMap O (O ⊗[ℤ] Y.base.obj))
local notation "ι" => Functor.op (basisInclusion 𝓑)
local notation "X" => Functor.obj (RνFormal A (smoothModel c (Marked.base Y)))
  (formalPeriodComplex c (smoothModel c (Marked.base Y)))

/-- One criterion for the entire diagram of principal formal opens of the marked chart. -/
theorem marked_unit_isIso (h : Marked.CoverCriterion c Y) (w : I ⥤ (BasisOpens 𝓑)ᵒᵖ) :
    IsIso (siteUnit (periodMu c) ZD (w ⋙ ι) X) :=
  have : AlgebraicGeometry.LocallyOfFiniteType (Analytification.sp
      (algebraMap O (O ⊗[ℤ] Y.base.obj))) := frameModelMap_locallyOfFiniteType c Y.base
  principal_unit_isIso c (smoothModel c Y.base) (Marked.formalCriterion_of_cover c Y h) w

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
