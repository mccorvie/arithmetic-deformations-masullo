module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Products

/-!
# The functor of labelled products

Paper: Complete I.3.5.3.1, pp. 102–103. The transition maps compose exactly,
including changes of ordinal and of cover at the same time.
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

variable [HasProducts.{0} D] (T : P.Elementsᵒᵖ ⥤ D)

theorem along_id (i : C) : along P T (𝟙 i) = 𝟙 _ := by
  apply ext P T
  intro x
  have h : P.map (𝟙 i).op x = x := by simp
  rw [along_proj P T _ x x h, edge_id, T.map_id, Category.comp_id, Category.id_comp]

theorem along_comp {i j k : C} (f : i ⟶ j) (g : j ⟶ k) :
    along P T (f ≫ g) = along P T f ≫ along P T g := by
  apply ext P T
  intro z
  let y := P.map g.op z
  let x := P.map f.op y
  have h : P.map (f ≫ g).op z = x := by rw [op_comp, Functor.map_comp]; rfl
  rw [along_proj P T _ x z h, Category.assoc, along_proj P T g y z rfl,
    ← Category.assoc, along_proj P T f x y rfl,
    edge_comp P f g (y := y) rfl rfl h, T.map_comp, Category.assoc]

/-- The diagram of products, with the prescribed reindexing of the labels. -/
@[expose] def products : C ⥤ D where
  obj := value P T
  map f := along P T f
  map_id := along_id P T
  map_comp := along_comp P T

end Labelled

end Masullo.Complete.EInfinity.CechLimit
