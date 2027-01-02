module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CompletedWitt

/-!
# Naturality of the completed Witt pullback

Paper: Complete I.3.5.3.1, p. 102. A square of maps with the specified maps of scalars gives a square of pullbacks on completed sections.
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

theorem completedWittMap_square
    (m : Y ⟶ X) (n : Z ⟶ Y)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (d : 𝒪[c.C] →+* adicPlus.obj (op Z))
    {W : AdicSpace.{0}} (r : W ⟶ X) (s : Z ⟶ W) (hW : W.IsLocallyNoetherianAnalytic)
    (e : 𝒪[c.C] →+* adicPlus.obj (op W)) (h : n ≫ m = s ≫ r)
    (hm : (adicPlus.map m.op).hom.comp a = b)
    (hn : (adicPlus.map n.op).hom.comp b = d)
    (hr : (adicPlus.map r.op).hom.comp a = e)
    (hs : (adicPlus.map s.op).hom.comp e = d) :
    completedWittMap c m hX hY a b hm ≫ completedWittMap c n hY hZ b d hn =
      completedWittMap c r hX hW a e hr ≫ completedWittMap c s hW hZ e d hs := by
  have hk : (adicPlus.map (s ≫ r).op).hom.comp a = d := by
    rw [op_comp, adicPlus.map_comp, CommRingCat.hom_comp, RingHom.comp_assoc, hr, hs]
  exact (completedWittMap_comp c m n (s ≫ r) hX hY hZ a b d h hm hn hk).symm.trans
    (completedWittMap_comp c r s (s ≫ r) hX hW hZ a e d rfl hr hs hk)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
