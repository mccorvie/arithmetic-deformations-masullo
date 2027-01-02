module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ProperFiniteEstimate
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Models

/-!
# The arithmetic base with an arbitrary model cover

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
At the identity of the valuation scheme one may use the chosen
one-chart atlas in the integral comparison. This also applies to
the two split points in the Gaussian example.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper specZIsTerminal)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage
open scoped NormedField Valued TensorProduct

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "Tₚ" => Localization.Away d.μ
local notation "Ab₁" => (AddCommGrpCat : Type 2)

local notation "Cₚ" => Spec (CommRingCat.of 𝒪[ℂ_[p.val]])


theorem section_square_of_mono {C : Type*} [Category* C] {A B U : C}
    (f : A ⟶ B) (u : B ⟶ U) [Mono u] :
    IsPullback f (𝟙 _) u (f ≫ u) := by
  refine IsPullback.of_isLimit' ⟨(Category.id_comp _).symm⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun z => z.snd) ?_ ?_ ?_
  · intro z
    exact (cancel_mono u).mp ((Category.assoc _ _ _).trans z.condition.symm)
  · intro z
    exact Category.comp_id _
  · intro z m _ e
    exact (Category.comp_id _).symm.trans e

/-- The specified atlas over the valuation ring is an integral model
of the arithmetic base itself. -/
@[expose] def integralModelOfIdentity (V : ModelCover (K := ℂ_[p.val]) (𝟙 (Spec (CommRingCat.of 𝒪[ℂ_[p.val]])))) :
    QIntegralModel (cyclo d) (smoothScheme (𝟙 Base(N)) inferInstance) where
  Z := Cₚ
  π := base d
  a := 𝟙 _
  square := by
    let i := Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N)))
    have : Mono i := by unfold i; infer_instance
    change IsPullback (base d) (𝟙 _) (specZIsTerminal.from Base(N)) (specZIsTerminal.from Cₚ)
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from Base(N)) i,
      specZIsTerminal.hom_ext (specZIsTerminal.from Cₚ) (base d ≫ i)]
    exact section_square_of_mono (base d) i
  separated := inferInstanceAs (AlgebraicGeometry.IsSeparated (𝟙 Cₚ))
  atlas := V

/-- The coherent comparison implies the characteristic-p cone condition
on the point with its given atlas. -/
theorem primitive_on_point_of_coherent
    (D : ModelCover (K := ℂ_[p.val]) (𝟙 (Spec (CommRingCat.of 𝒪[ℂ_[p.val]]))))
    (q : CoherentPrismaticAOmegaComparisonData (cyclo d)) :
    PrimitiveConeModP (cyclo d) D := by
  let g := 𝟙 Base(N)
  have s : Smooth g := by unfold g; infer_instance
  have h : IsProper g := by unfold g; infer_instance
  let e := completedDWPeriod d g s ≪≫ globalViaCover q (coverTaylorQData (cyclo d))
    (smoothScheme g s) (properCover g s h).some (integralModelOfIdentity d D)
  exact primitive_of_integral_iso (cyclo d) (integralModelOfIdentity d D).atlas e (liftedDW_finite_pair d g s h)

end Masullo.Complete.BettiLattices.ProperBetaBMS57
