module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Projection

/-!
# The adjunction for the projection

Paper: Complete I.3.5.3.1, pp. 102–103. Pullback is exact. Its right adjoint takes products
of the factors with their specified restriction maps.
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

local notation "I" => P.Elementsᵒᵖ

variable [HasProducts.{0} D]

local notation "res" => Functor.obj (Functor.whiskeringLeft _ _ D) (projection P)

/-- The unit which repeats a value at every label. -/
@[expose] def repeats : 𝟭 (C ⥤ D) ⟶ res ⋙ push P where
  app := repeatAt P
  naturality B B' f := by
    apply NatTrans.ext
    funext i
    apply ext P (projection P ⋙ B')
    intro y
    let v := Functor.whiskerLeft (projection P) f
    change (f.app i ≫ (repeatAt P B').app i) ≫ _ =
      ((repeatAt P B).app i ≫ component P v i) ≫ _
    erw [Category.assoc, Category.assoc, repeatAt_proj, component_proj,
      ← Category.assoc, repeatAt_proj, Category.id_comp, Category.comp_id]
    rfl

/-- The counit selects the required projection. -/
@[expose] def projects : push P ⋙ res ⟶ 𝟭 (I ⥤ D) where
  app := project P
  naturality T T' f := by
    apply NatTrans.ext
    funext j
    exact component_proj P f j.unop.obj.unop j.unop.val

/-- The projection adjunction on ordinary diagrams. -/
def pushAdj : res ⊣ push P where
  unit := repeats P
  counit := projects P
  left_triangle_components B := by
    apply NatTrans.ext
    funext i
    exact repeatAt_proj P B i.unop.obj.unop i.unop.val
  right_triangle_components T := by
    apply NatTrans.ext
    funext i
    apply ext P T
    intro x
    change ((repeatAt P (products P T)).app i ≫ component P (project P T) i) ≫
      proj P T i x = 𝟙 _ ≫ _
    erw [Category.assoc, component_proj, ← Category.assoc, repeatAt_proj, Category.id_comp]

end Labelled

end Masullo.Complete.EInfinity.CechLimit
