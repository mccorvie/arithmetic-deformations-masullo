module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenKummer_Piece
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenChart_Criterion
import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitialCover

/-!
# Geometric Čech maps and restriction to principal pieces

Paper: Complete I.3.5.3.1, pp. 102–103. The marked criterion gives
invertibility on the two geometric legs, on the diagram of formal
principal opens and on the Kummer nerves of individual pieces.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory CategoryTheory.MonoidalClosed OperatorDescent
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open Masullo.ADI.Scholze GlobalComparison FixedCech
open PrincipalCech LocalizedTower DerivedCategory DerivedCech
open Stacks.DerivedFunctor ProperPullback DirectComparison PullbackClosure
open ConstantsAssembly Analytification FormalLeg
attribute [local instance 10000] directSheafify
attribute [local instance 2000] frameSheafify frameGrothendieck
attribute [local instance] legSheafGrothendieck

namespace Marked

variable (X : Marked c)

theorem wittEvaluation : IsIso (wittEvaluationAt c X) :=
  wittEvaluationAt_isIso c X (coverCriterion c X)

/-- The augmentation is invertible after décalage. -/
theorem augmentIso : IsIso ((moduleLEta (periodMu c)).map (geometricAugment c X)) :=
  geometricAugment_iso c X (coverCriterion c X)

/-- The map from the geometric complex to formal sections is invertible. -/
theorem formalIso : IsIso (geometricFormal c X) :=
  geometricFormal_iso c X (coverCriterion c X)

/-- The actual row obtained by composing the two legs. -/
theorem rowIso :
    IsIso ((moduleLEta (periodMu c)).map (geometricAugment c X) ≫ geometricFormal c X) :=
  geometricRow_iso c X (coverCriterion c X)

end Marked

namespace PointwiseEta
open scoped TensorProduct

variable (Y : Marked c) {I : Type} [SmallCategory I]

local notation "O" => 𝒪[Cyclo.C c]
local notation "ZD" => formalZariski (Analytification.sp (algebraMap O (O ⊗[ℤ] Y.base.obj)))
local notation "𝓑" => principalOpens (algebraMap O (O ⊗[ℤ] Y.base.obj))
local notation "ι" => Functor.op (basisInclusion 𝓑)
local notation "X" => Functor.obj (RνFormal (LargeRing (Ainf c)) (smoothModel c (Marked.base Y)))
  (formalPeriodComplex c (smoothModel c (Marked.base Y)))

/-- The unit on an arbitrary diagram of principal formal opens of a marking. -/
theorem markedUnit (w : I ⥤ (BasisOpens 𝓑)ᵒᵖ) :
    IsIso (siteUnit (periodMu c) ZD (w ⋙ ι) X) :=
  marked_unit_isIso c Y (Marked.coverCriterion c Y) w

end PointwiseEta

namespace CoverRows

open PointwiseEta OpenRows FormalLeg.PushComposition
attribute [local instance] towerLimitAdditive

section Nerves
variable {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

/-- Evaluation in each degree, including when the completion is empty. -/
theorem wittAt (n : SimplexCategory) :
    IsIso ((ainfToSheaf c E).app ((TiltedCech.periodDiagram c F s).obj n)) :=
  enlargedWitt_isIso c F s (Marked.coverCriterion c) n

theorem wittDiagram : IsIso (enlargedWitt c F s) :=
  enlargedWitt_cosimplicial c F s (Marked.coverCriterion c)

theorem wittAlternating : IsIso (enlargedWittCech c F s) :=
  enlargedWitt_alternating c F s (Marked.coverCriterion c)

end Nerves

/-- The site comparison on the enlarged nerve of a marked chart. -/
theorem markedTest (X : Marked c) :
    IsIso ((moduleLEta (periodMu c)).map (Q.map (cechTotal.map (nerveValuesMap
      (Functor.leftOp (TiltedCech.periodDiagram c (E := X.base) X.frame X.units))
      (siteComparison c (E := X.base) (unitRepresentative c X.base)))))) :=
  test_marked c X (Marked.coverCriterion c X)

variable {R : smoothZ.FullSubcategory} (Z : Principal.Piece R)

/-- Mayer–Vietoris on the formal model associated to the specified piece. -/
theorem pieceMayerVietoris : PrincipalMayerVietoris c (smoothModel c Z.ring) :=
  piece_criterion c Z (Marked.coverCriterion c)

/-- The local site comparison on each piece of any smooth affine,
including the empty case. -/
theorem pieceTest (s : Set.Ici (Z.frame.completedUnits (.period c))) :
    IsIso ((moduleLEta (periodMu c)).map (Q.map (cechTotal.map (nerveValuesMap
      (Functor.leftOp (TiltedCech.periodDiagram c (E := Z.ring) Z.frame s))
      (siteComparison c (E := Z.ring) (unitRepresentative c Z.ring)))))) :=
  test_local c Z s (Marked.coverCriterion c)

end CoverRows
end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
