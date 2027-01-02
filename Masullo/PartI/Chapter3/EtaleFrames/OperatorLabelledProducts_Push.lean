module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Diagram

/-!
# Pushing diagrams along the projection of the category of elements

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the labelled
products construction to a morphism of diagrams.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

variable {C : Type} [SmallCategory C] (P : Cᵒᵖ ⥤ Type)
  {D : Type*} [Category* D]

variable [HasProducts.{0} D] {T T' : P.Elementsᵒᵖ ⥤ D} (v : T ⟶ T')

/-- The map of products induced by a map between the separate factors. -/
@[expose] def component (i : C) : value P T i ⟶ value P T' i :=
  Limits.Pi.map fun x => v.app (node P i x)

theorem component_proj (i : C) (x : P.obj (op i)) :
    component P v i ≫ proj P T' i x = proj P T i x ≫ v.app (node P i x) :=
  Limits.Pi.map_π _ _

/-- The map between the two diagrams of products. -/
@[expose] def productMap : products P T ⟶ products P T' where
  app := component P v
  naturality i j f := by
    change along P T f ≫ component P v j = component P v i ≫ along P T' f
    apply ext P T'
    intro y
    rw [Category.assoc, Category.assoc, component_proj, along_proj P T' f _ y rfl,
      ← Category.assoc, ← Category.assoc, component_proj, along_proj P T f _ y rfl,
      Category.assoc, v.naturality, Category.assoc]

/-- Take the product over each discrete fibre. -/
@[expose] def push : (P.Elementsᵒᵖ ⥤ D) ⥤ (C ⥤ D) where
  obj := products P
  map u := productMap P u
  map_id T := by
    apply NatTrans.ext
    funext i
    exact Limits.Pi.map_id
  map_comp f g := by
    apply NatTrans.ext
    funext i
    exact (Limits.Pi.map_comp_map (fun x => f.app (node P i x)) (fun x => g.app (node P i x))).symm

end Labelled

end Masullo.Complete.EInfinity.CechLimit
