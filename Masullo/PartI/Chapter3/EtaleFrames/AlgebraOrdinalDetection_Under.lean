module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Post

/-!
# Remembering the structure maps

Paper: Complete I.3.5.5.1, pp. 107–108. Lift a cone to the undercategory of its tip. The
result supplies the cone maps for operations out of tensor powers.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

variable {J : Type} [Category.{0} J]
  {A B : Type 1} [Category.{0} A] [Category.{0} B] (T : J ⥤ A) (c : Cone T)

local notation "N" => nerve (ULift J : Type 1)

/-- The diagram of arrows from the vertex. -/
@[expose] def pointed : J ⥤ Under c.pt where
  obj j := Under.mk (c.π.app j)
  map f := Under.homMk (T.map f) (c.w f)
  map_id _ := by ext; exact T.map_id _
  map_comp _ _ := by ext; exact T.map_comp _ _

/-- All structure arrows at once, including the identity of the vertex. -/
@[expose] def pointedCone : Cone (pointed T c) where
  pt := Under.mk (𝟙 c.pt)
  π := {
    app := fun j => Under.homMk (c.π.app j) (Category.id_comp _)
    naturality := fun i j f => by
      erw [Functor.const_obj_map, Category.id_comp]
      ext
      exact (c.w f).symm }

theorem pointed_strict :
    RowLimit.strict (pointed T c) (pointedCone T c) ≫ nerveMap (Under.forget c.pt) =
      RowLimit.strict T c := by
  rw [strict_post]
  rfl

/-- The transformation to the forgetful functor. -/
@[expose] def radial (x : A) : (Functor.const (Under x)).obj x ⟶ Under.forget x where
  app Z := Z.hom
  naturality _ _ f := by erw [Functor.const_obj_map, Category.id_comp]; exact (Under.w f).symm

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
