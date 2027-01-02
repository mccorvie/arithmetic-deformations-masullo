module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Periods
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Covering

/-!
# Commuting diagrams of analytic bases

Paper: Complete I.3.5.3.1, pp. 102–103. Subterminality on the source diagram suffices for compatibility
with the pro-site composition comparison. The target and intermediate diagrams are arbitrary.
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


theorem periodAcross_square
    (m : Y ⟶ X) (n : Z ⟶ Y)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* val X) (b : 𝒪[c.C] →+* val Y) (d : 𝒪[c.C] →+* val Z)
    {W : AdicSpace.{0}} (r : W ⟶ X) (s : Z ⟶ W) (hW : W.IsLocallyNoetherianAnalytic)
    (e : 𝒪[c.C] →+* val W) (h : n ≫ m = s ≫ r)
    (hm : (adicPlus.map m.op).hom.comp a = b)
    (hn : (adicPlus.map n.op).hom.comp b = d)
    (hr : (adicPlus.map r.op).hom.comp a = e)
    (hs : (adicPlus.map s.op).hom.comp e = d)
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (y : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    (z : I ⥤ (AnalyticProEtale Z hZ)ᵒᵖ) (w : I ⥤ (AnalyticProEtale W hW)ᵒᵖ)
    (f : x ⋙ (proChange m hX hY).op ⟶ y) (g : y ⋙ (proChange n hY hZ).op ⟶ z)
    (j : x ⋙ (proChange r hX hW).op ⟶ w) (k : w ⋙ (proChange s hW hZ).op ⟶ z)
    (hx : ∀ i, IsSubterminal (x.obj i).unop) :
    periodAcross c m hX hY a b hm x y f ≫ periodAcross c n hY hZ b d hn y z g =
      periodAcross c r hX hW a e hr x w j ≫ periodAcross c s hW hZ e d hs w z k := by
  have hk : (adicPlus.map (s ≫ r).op).hom.comp a = d := by
    rw [op_comp, adicPlus.map_comp, CommRingCat.hom_comp, RingHom.comp_assoc, hr, hs]
  let u := proChange (s ≫ r) hX hZ
  let t : x ⋙ u.op ⟶ z :=
    Functor.whiskerLeft x (NatTrans.op (proChangeOf r s _ hX hW hZ rfl).hom) ≫
      (Functor.associator x (proChange r hX hW).op (proChange s hW hZ).op).inv ≫
        Functor.whiskerRight j (proChange s hW hZ).op ≫ k
  refine (periodAcross_triangle c m n _ hX hY hZ a b d h hm hn hk x y z f g t ?_).trans
    (periodAcross_triangle c r s _ hX hW hZ a e d rfl hr hs hk x w z j k t ?_).symm
  all_goals
    intro i
    apply Quiver.Hom.unop_inj
    exact push_unique u (fun _ a b => hx i a b) _ _ _

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
