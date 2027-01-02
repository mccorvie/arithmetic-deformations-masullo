module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalMates
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsFamilies_Transport

/-!
# Augmented families of Kummer nerves

Paper: Complete I.3.5.3.1, pp. 102–103. Form one family for the full category
of ordered tuples in each atlas. Refinement changes the analytic site and
the tuple index simultaneously.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Opposite AnalyticSite ProEtale DerivedCech CoverRows
open Masullo.Complete.EInfinity
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic uliftCategory

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "Rows" A:max => (ULift ((Idx A)ᵒᵖ) : Type 1)
local notation "hA" A:max => affineGeneric_isLocallyNoetherianAnalytic c (Atlas.base A)
local notation "Site" A:max => AnalyticProEtale (affineGeneric c (Atlas.base A)) (hA A)
local notation "J" A:max => ProEtale.analyticTopology (affineGeneric c (Atlas.base A)) (hA A)
local notation "U" f:max => proChange (affineGenericMap c (Atlas.Change.ring f)) (hA _) (hA _)

/-- View a tuple as a row of a family in the universe of the analytic site. -/
@[expose] def chooseRow (A : Atlas) : Idx A ⥤ (Rows A)ᵒᵖ :=
  opOp _ ⋙ ULift.upFunctor.op

/-- The selected row of the parent atlas. -/
@[expose] def parentRow {A B : Atlas} (f : A ⟶ B) : Rows B ⥤ Rows A :=
  ULift.downFunctor ⋙ (pull f).op ⋙ ULift.upFunctor

/-- Each arrow of tuple indices acts by the ordinary restriction of nerves. -/
@[expose] def chartDiagram (A : Atlas) : (Idx A)ᵒᵖ ⥤ SimplicialObject (Site A) where
  obj i := (X A i.unop).chartNerve c ⊥
  map u := (overMap (A := A) u.unop).nerveRestrict c
  map_id i := Piece.Over.nerveRestrict_id c (X A i.unop)
  map_comp u v := (Piece.Over.nerveRestrict_comp c (overMap (A := A) v.unop)
    (overMap (A := A) u.unop)).symm

/-- The full simplicial diagram, with one marked tower per tuple. -/
@[expose] def chartFamily (A : Atlas) : SimplicialObject (Rows A ⥤ Site A) :=
  (ULift.downFunctor ⋙ chartDiagram c A).flip

/-- Augmentation objects of the rows. -/
@[expose] def chartBases (A : Atlas) : Rows A ⥤ Site A :=
  ULift.downFunctor ⋙ (xA c A).leftOp

/-- The projections and covering conditions on every row, including the empty opens. -/
@[expose] def atlasCover (A : Atlas) :
    Augments (chartFamily c A) (chartBases c A) ×
      CechCovering (J A) (chartBases c A) (chartFamily c A) :=
  chartRows c (fun d : Rows A => X A d.down.unop) (fun _ => ⊥)
    (chartFamily c A) (chartBases c A) (fun _ => Iso.refl _) (fun _ => Iso.refl _)

variable {A B : Atlas} (f : A ⟶ B)

/-- The rowwise change on the localized Čech powers is natural in both indices. -/
@[expose] def chartFamilyChange :
    chartFamily c B ⟶ pushFamily (U f) (restrictFamily (parentRow f) (chartFamily c A)) where
  app n :=
    { app i := ((overChange f i.down.unop).nerveChange c).app n
      naturality := by
        intro i j u
        let t : j.down.unop ⟶ i.down.unop := Quiver.Hom.unop
          (ULift.downFunctor.map u)
        exact (Piece.Over.nerveChange_after c (overChange f j.down.unop)
          (overMap (A := B) t) n).trans
            (Piece.Over.nerveChange_before c (overMap (A := A) ((pull f).map t))
              (overChange f i.down.unop) n).symm }
  naturality _ _ g := NatTrans.ext (funext fun d =>
    ((overChange f d.down.unop).nerveChange c).naturality g)

/-- The refinement on the base objects is the original analytic restriction. -/
@[expose] def chartBaseChange :
    chartBases c B ⟶ (parentRow f ⋙ chartBases c A) ⋙ U f where
  app i := ((xChange c f).app i.down.unop).unop
  naturality i j u := by
    let t : j.down.unop ⟶ i.down.unop := Quiver.Hom.unop (ULift.downFunctor.map u)
    exact congrArg Quiver.Hom.unop ((xChange c f).naturality t).symm

theorem chartFamily_augment (n : SimplexCategoryᵒᵖ) :
    (chartFamilyChange c f).app n ≫
        (pushAugment (U f) (restrictAugment (parentRow f) (atlasCover c A).1)).app n =
      (atlasCover c B).1.app n ≫ chartBaseChange c f := by
  apply NatTrans.ext
  funext i
  exact push_unique (U f) ((atlasCover c A).2.unique ((parentRow f).obj i)) _ _ _

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
