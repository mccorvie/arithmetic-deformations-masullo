module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SectionComp

/-!
# Witt module pullback around a triangle

Paper: Complete I.3.5.3.1, p. 102. Compose the actual module maps over three analytic spaces using compatibility on Witt sections.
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

theorem wittModuleChange_comp (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (d : 𝒪[c.C] →+* adicPlus.obj (op Z))
    (h : n ≫ m = k)
    (hm : (adicPlus.map m.op).hom.comp a = b)
    (hn : (adicPlus.map n.op).hom.comp b = d)
    (hk : (adicPlus.map k.op).hom.comp a = d) :
    wittModuleChange c k hX hZ a d hk ≫
        (Functor.sheafPushforwardContinuousComp' (proChangeOf m n k hX hY hZ h)
          (ModuleCat.{1} R) (ProEtale.analyticTopology X hX)
          (ProEtale.analyticTopology Y hY) (ProEtale.analyticTopology Z hZ)).inv.app
            (analyticPeriodModule c d hZ) =
      wittModuleChange c m hX hY a b hm ≫
        ((proChange m hX hY).sheafPushforwardContinuous (ModuleCat.{1} R)
          (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)).map
            (wittModuleChange c n hY hZ b d hn) := by
  let J := ProEtale.analyticTopology X hX
  let K := ProEtale.analyticTopology Y hY
  let L := ProEtale.analyticTopology Z hZ
  let u := proChange m hX hY
  let v := proChange n hY hZ
  let w := proChange k hX hZ
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext P
  let e := proChangeOf m n k hX hY hZ h
  let M := analyticPeriodModule c d hZ
  refine Eq.trans (congrArg (fun g => (wittModuleChange c k hX hZ a d hk).hom.app P ≫ g)
    (pushComp_inv_app J K L u v w e M P)) ?_
  apply ConcreteCategory.hom_ext
  intro x
  have e₁ := wittModuleChange_apply c k hX hZ a d hk P x
  have e₂ := wittModuleChange_apply c m hX hY a b hm P x
  have e₃ := wittModuleChange_apply c n hY hZ b d hn ((u).op.obj P)
  have ew := (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (wittChange_comp m n k hX hY hZ h l.val P)) x).symm
  refine (congrArg ((M.obj.map (e.hom.app P.unop).op).hom) e₁).trans (Eq.trans ew ?_)
  exact ((e₃ _).trans (congrArg _ e₂)).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
