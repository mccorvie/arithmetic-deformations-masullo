module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittTriangle

/-!
# The completed Witt map on sections

Paper: Complete I.3.5.3.1, p. 102. Pulling back through two analytic maps gives the completed Witt pullback through the composite.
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

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    {X Y Z : AdicSpace.{0}}

local notation "R" => (ULift (Ainf c) : Type 1)

@[expose] def completedWittMap (m : Y ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (hm : (adicPlus.map m.op).hom.comp a = b) :
    (RΓ (ProEtale.analyticTopology X hX) R).obj (koszulCompletion l.val (analyticPeriodModule c a hX)) ⟶
    (RΓ (ProEtale.analyticTopology Y hY) R).obj (koszulCompletion l.val (analyticPeriodModule c b hY)) :=
  completedSectionsMap (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)
    R (proChange m hX hY) l.val (wittModuleChange c m hX hY a b hm)

theorem completedWittMap_comp (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (d : 𝒪[c.C] →+* adicPlus.obj (op Z))
    (h : n ≫ m = k)
    (hm : (adicPlus.map m.op).hom.comp a = b)
    (hn : (adicPlus.map n.op).hom.comp b = d)
    (hk : (adicPlus.map k.op).hom.comp a = d) :
    completedWittMap c k hX hZ a d hk =
      completedWittMap c m hX hY a b hm ≫ completedWittMap c n hY hZ b d hn :=
  completedSectionsMap_comp (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)
    (ProEtale.analyticTopology Z hZ) R (proChange m hX hY) (proChange n hY hZ) (proChange k hX hZ)
    (proChangeOf m n k hX hY hZ h) l.val
    (wittModuleChange c m hX hY a b hm) (wittModuleChange c n hY hZ b d hn)
    (wittModuleChange c k hX hZ a d hk)
    (wittModuleChange_comp c m n k hX hY hZ a b d h hm hn hk)

theorem analyticPeriodComplex_completion (hX : X.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) :
    analyticPeriodComplex c a hX =
      koszulCompletion l.val (analyticPeriodModule c a hX) := by
  rw [analyticPeriodComplex_eq, completeDerived_eq]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
