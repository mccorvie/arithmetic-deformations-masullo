module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SectionsTransport

/-!
# Rigid transport and the completed Witt map

Paper: Complete I.3.5.3.1, p. 102. Compare the two formulas for pullback through the isomorphism from the rigidification.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback PullbackFinal
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] frameSheafify frameGrothendieck
attribute [local instance] towerLimitAdditive completeTowerInjectives

open ProEtale TauCeti GlobalComparison
open AnalyticSite Analytification AnalyticEtale
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open Masullo.ADI.Scholze
open PullbackClosure

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    (E : smoothZ.FullSubcategory)

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "D" => smoothModel c E
local notation "R" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology X hn
local notation "a" => affineGenericScalars c E
local notation "K" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "b" => Specialization.scalars D
local notation "m" => Iso.hom (smoothModelRigidIso c E)

theorem rigid_completed_witt :
    rigidPeriodTransport c E ≫ (RΓ K R).map (eqToHom (formalPeriodComplex_completion c D)) =
      (RΓ J R).map (eqToHom (analyticPeriodComplex_completion c hn a)) ≫
        completedWittMap c m hn (rigid_analytic D) a b (smoothModelRigidIso_scalars c E) := by
  obtain ⟨f, hf, h⟩ := rigidPeriodTransport_completion c E
  rw [hf]
  exact completedSectionsMap_transport J K R (proChange m hn (rigid_analytic D)) p.val
    (wittModuleChange c m hn (rigid_analytic D) a b (smoothModelRigidIso_scalars c E))
    (analyticPeriodComplex_completion c hn a) (formalPeriodComplex_completion c D) f h

theorem completeToModel_completed_witt :
    completeToModel c E ≫ (RΓ K R).map (eqToHom (formalPeriodComplex_completion c D)) =
      (RΓ J R).map (unitModel p.val (analyticPeriodModule c a hn)) ≫
        completedWittMap c m hn (rigid_analytic D) a b (smoothModelRigidIso_scalars c E) := by
  rw [completeToModel_factor, Category.assoc, rigid_completed_witt]
  erw [← Category.assoc, ← (RΓ J R).map_comp, Category.assoc, eqToHom_trans, ← completion_factor_model]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
