module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittTriangle
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure_Lex

/-!
# The completed period map on sections over a small diagram

Paper: Complete I.3.5.3.1, pp. 102–103. A map of spaces over the ground valuation ring and a map of
diagrams induce a comparison. Its composition law uses the specified change on pro-objects.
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

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    {X Y Z : AdicSpace.{0}} {I : Type} [SmallCategory I]
local notation "J" t:max H:max => ProEtale.analyticTopology t H
local notation "R" => (ULift (Ainf c) : Type 1)
local notation "val" t:max => adicPlus.obj (op t)


/-- Completed Witt pullback followed by restriction to a new diagram. -/
@[expose] def periodAcross (m : Y ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* val X) (b : 𝒪[c.C] →+* val Y)
    (hm : (adicPlus.map m.op).hom.comp a = b)
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (y : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    (s : x ⋙ (proChange m hX hY).op ⟶ y) :
    (sectionsOn R (J X hX) x).obj (analyticPeriodComplex c a hX) ⟶
      (sectionsOn R (J Y hY) y).obj (analyticPeriodComplex c b hY) :=
  sectionsAcross (J X hX) (J Y hY) (proChange m hX hY) x y s
    (completionAcross (proChange m hX hY) (wittModuleChange c m hX hY a b hm) l.val)

theorem periodAcross_triangle (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* val X) (b : 𝒪[c.C] →+* val Y) (d : 𝒪[c.C] →+* val Z)
    (h : n ≫ m = k)
    (hm : (adicPlus.map m.op).hom.comp a = b)
    (hn : (adicPlus.map n.op).hom.comp b = d)
    (hk : (adicPlus.map k.op).hom.comp a = d)
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (y : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    (z : I ⥤ (AnalyticProEtale Z hZ)ᵒᵖ)
    (s : x ⋙ (proChange m hX hY).op ⟶ y) (t : y ⋙ (proChange n hY hZ).op ⟶ z)
    (r : x ⋙ (proChange k hX hZ).op ⟶ z)
    (eq : ∀ i, ((proChangeOf m n k hX hY hZ h).hom.app (x.obj i).unop).op ≫
      (proChange n hY hZ).op.map (s.app i) ≫ t.app i = r.app i) :
    periodAcross c m hX hY a b hm x y s ≫ periodAcross c n hY hZ b d hn y z t =
      periodAcross c k hX hZ a d hk x z r :=
  sectionsAcross_completion (J X hX) (J Y hY) (J Z hZ) R
    (proChange m hX hY) (proChange n hY hZ) (proChange k hX hZ)
    (proChangeOf m n k hX hY hZ h) x y z s t r eq l.val _ _ _
    (wittModuleChange_comp c m n k hX hY hZ a b d h hm hn hk)

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
