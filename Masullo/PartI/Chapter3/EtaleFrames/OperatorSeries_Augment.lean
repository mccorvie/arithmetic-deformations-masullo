module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSeries_Base

/-!
# The category of resolutions

An object is a weak arrow from a good object. A map is a strictly commuting square.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open ComposableArrows

namespace Series

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D) (G : ObjectProperty C) (W : MorphismProperty C)

variable {J : Type u} [SmallCategory J] {n : ℕ}


/-- A choice of resolution of an object of C. -/
structure Choice where
  source : C
  target : C
  arrow : source ⟶ target
  good : G source
  weak : W arrow

namespace Choice

variable {G W}

/-- The two maps in a morphism of choices. -/
@[ext] structure Hom (x y : Choice G W) where
  left : x.source ⟶ y.source
  right : x.target ⟶ y.target
  comm : left ≫ y.arrow = x.arrow ≫ right

instance instCategoryChoice : SmallCategory (Choice G W) where
  Hom := Hom
  id x := ⟨𝟙 _,𝟙 _,by rw [Category.id_comp,Category.comp_id]⟩
  comp f g := ⟨f.left ≫ g.left,f.right ≫ g.right,by
    rw [Category.assoc,g.comm,← Category.assoc,f.comm,Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.left) (Category.id_comp f.right)
  comp_id f := Hom.ext (Category.comp_id f.left) (Category.comp_id f.right)
  assoc f g h := Hom.ext (Category.assoc f.left g.left h.left)
    (Category.assoc f.right g.right h.right)

end Choice

end Series

end Masullo.Complete.EInfinity.OperatorDescent
