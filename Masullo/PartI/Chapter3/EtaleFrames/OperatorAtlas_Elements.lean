module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlas_TestMaps

/-!
# Identity and composite arrows above a family of tests

Paper: Complete I.3.5.3.1, pp. 102–103. Arrows above composites use the underlying composite of tests, retaining the point on the final test rather than transporting the ring.
-/

public section
noncomputable section


namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
open CategoryTheory Opposite

variable {I J : Type*} [Category* I] [Category* J] (S : Jᵒᵖ ⥤ I ⥤ Type*)
  {A B C : J} (f : A ⟶ B) (g : B ⟶ C)
  (X : (S.obj (op A)).Elements) (Y : (S.obj (op B)).Elements) (Z : (S.obj (op C)).Elements)

/-- The pointed identity above an identity of bases. -/
@[expose] def pointedId : X ⟶ (NatTrans.mapElements (S.map (𝟙 A).op)).obj X where
  hom := 𝟙 _
  map_val := by
    change _ = (S.map (𝟙 A).op).app X.obj X.val
    rw [op_id, S.map_id, CategoryTheory.Functor.map_id]
    rfl

/-- A pointed composite above the composite of base maps. -/
@[expose] def pointedComp (a : X ⟶ (NatTrans.mapElements (S.map f.op)).obj Y)
    (b : Y ⟶ (NatTrans.mapElements (S.map g.op)).obj Z) :
    X ⟶ (NatTrans.mapElements (S.map (f ≫ g).op)).obj Z where
  hom := a.hom ≫ b.hom
  map_val := by
    change (S.obj (op A)).map (a.hom ≫ b.hom) X.val = (S.map (f ≫ g).op).app Z.obj Z.val
    rw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, a.map_val, op_comp,
      CategoryTheory.Functor.map_comp]
    have hb : (S.obj (op B)).map b.hom Y.val = (S.map g.op).app Z.obj Z.val := b.map_val
    exact ((NatTrans.naturality_apply (S.map f.op) b.hom Y.val).symm.trans
      (congrArg ((S.map f.op).app Z.obj) hb))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
