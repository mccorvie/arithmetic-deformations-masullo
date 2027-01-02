module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Push
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Completion

/-!
# Specialization on a formal model

Paper: Complete I.3.5.3.1, pp. 102–103. The canonical square of sections realizes the direct image used by the formal pullback before décalage.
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


open AlgebraicGeometry (Scheme Spec)
variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
  {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])}
  (D : ModelCover p) (E : ModelCover q)
  [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]
  (f : Y ⟶ Z)
local notation "A" => (ULift (Ainf c) : Type 1)
local notation "J" => formalZariski q
local notation "J'" => formalZariski p
local notation "L" => ProEtale.analyticTopology (ModelCover.rigid E) (rigid_analytic E)
local notation "L'" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)

theorem squareChange_before (hf : f ≫ q = p) :
    squareChange J L L' J' A (ν_formal E)
      (proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
        (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
      (formalOpenMap f hf) (ν_formal D) (Iso.symm (formalMap_νChange D E f hf))
      (formalPeriodComplex_pullback c D E f hf) = beforeEtaPush c D E f hf := by
  rfl

theorem formalPushRows (hf : f ≫ q = p)
    (x : I ⥤ (FormalOpens (formalSpace q))ᵒᵖ) (t : I ⥤ (FormalOpens (formalSpace p))ᵒᵖ)
    (j : x ⋙ (formalOpenMap f hf).op ⟶ t) :
    (pushRows J L A (ν_formal E) x (formalPeriodComplex c E)).hom ≫
        PointwiseEta.sectionsAcross L L'
          (proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
            (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
          (x ⋙ (ν_formal E).op) (t ⋙ (ν_formal D).op)
          (imageArrow (ν_formal E)
            (proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
              (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
            (formalOpenMap f hf) (ν_formal D) (Iso.symm (formalMap_νChange D E f hf)) x t j)
          (formalPeriodComplex_pullback c D E f hf) =
      PointwiseEta.sectionsAcross J J' (formalOpenMap f hf) x t j (beforeEtaPush c D E f hf) ≫
        (pushRows J' L' A (ν_formal D) t (formalPeriodComplex c D)).hom := by
  rw [← squareChange_before]
  exact pushRows_change J L L' J' A (ν_formal E)
    (proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
      (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
    (formalOpenMap f hf) (ν_formal D) (Iso.symm (formalMap_νChange D E f hf)) x t j
    (formalPeriodComplex_pullback c D E f hf)

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
