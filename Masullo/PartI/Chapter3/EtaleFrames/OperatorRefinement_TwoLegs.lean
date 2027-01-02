module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Algebras
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarSite_Inflation

/-!
# The two Čech maps test the algebra equivalence

Paper: Complete I.3.5.3.1, pp. 102–103. At the canonical period pair the marked additive criterion is equivalent to the comparison on the enlarged tower as soon as the fixed-frame comparison holds.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory DerivedCategory Masullo.ADI.Scholze
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit GlobalComparison IntegralLift
attribute [local instance] HasDerivedCategory.standard

open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine
open Masullo.ADII.Scholze.ToricNerve Hab.PeriodNormalization Hab.TaylorBaseChange
open JacksonLog PeriodChart ToricPresentation PeriodChange
open IntegralSource FixedAssembly FixedCech IntegralQPeriod
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic blockValuationNonunit blockValuationComplete
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid
  nComplete nerve_nonunit perfectoid_nerve frameNerve_nonunit framePower_perfectoid labelledBase
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "φ" => JacksonLog.fibre E
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "W₀" => WittVector p.val (PreTilt 𝒪[c.C] p.val)
local notation "μ" => (WittVector.teichmuller p.val (Cyclo.ε c) - (1 : W₀))
local notation "η" => largeModuleLEta W₀ μ
local notation "Lat" => liftComplex W₀
local notation "e" => ComplexShape.embeddingUpNat
local notation "K" => towerKoszul c b V
local notation "leg" => towerCochainMap c b U
local notation "leg'" => towerCochainMap c b V
local notation "LE" => (Lat) ⋙ (η)

variable (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [d₀ : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
local notation "M" => smoothModel c E
local notation "g₀" => canonicalFixedFrameCechArrow c E F
local notation "a₀" => NatTrans.app (Iso.hom (taylorQ c)) E

open Masullo.Complete.EInfinity.BEDecalage.Residue


private theorem refine_iff {C : Type*} [Category* C] {A B D : C}
    (u : A ⟶ B) (v : B ⟶ D) (h : IsIso (u ≫ v)) : IsIso u ↔ IsIso v :=
  ⟨fun _ => (isIso_comp_left_iff u v).mp h, fun _ => (isIso_comp_right_iff u v).mp h⟩

theorem kummer_iff_enlargement (h₀ : IsIso ((η).map (g₀))) :
    QuasiIso (kummer c F s) ↔ IsIso ((η).map (periodCechToModel c F s)) := by
  refine (powerLift_iff c F s).symm.trans ?_
  refine (powerLift_iff_inflation c F s).trans (refine_iff _ _ ?_)
  have hf := congrArg (η).map (Refinement.refinement c F s)
  erw [CategoryTheory.Functor.map_comp] at hf
  erw [← hf] at h₀
  exact h₀

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
