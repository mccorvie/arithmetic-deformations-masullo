module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Constant
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Descent

/-!
# The category of labelled indices

Paper: Complete I.3.5.3.1, pp. 102–103. The projection from the opposite category of elements
is a discrete fibration. We use its individual projections explicitly.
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

/-- Forget the factor of the product. -/
@[expose] def projection : I ⥤ C where
  obj i := i.unop.obj.unop
  map f := f.unop.hom.unop

variable [HasProducts.{0} D] (T : P.Elementsᵒᵖ ⥤ D)

/-- Projection to each of the original factors. -/
@[expose] def project : projection P ⋙ products P T ⟶ T where
  app i := proj P T _ i.unop.val
  naturality i j f :=
    along_proj P T f.unop.hom.unop i.unop.val j.unop.val f.unop.map_val

/-- The diagonal for a diagram pulled back to the category of elements. -/
@[expose] def repeatAt (B : C ⥤ D) : B ⟶ products P (projection P ⋙ B) where
  app i := Pi.lift fun _ => 𝟙 (B.obj i)
  naturality i j f := by
    apply Labelled.ext P (projection P ⋙ B)
    intro y
    erw [Category.assoc, Category.assoc, Pi.lift_comp_π, along_proj P _ f _ y rfl,
      ← Category.assoc, Pi.lift_comp_π, Category.comp_id, Category.id_comp]
    rfl

theorem repeatAt_proj (B : C ⥤ D) (i : C) (x : P.obj (op i)) :
    (repeatAt P B).app i ≫ proj P (projection P ⋙ B) i x = 𝟙 (B.obj i) :=
  Pi.lift_comp_π _ _

end Labelled

end Masullo.Complete.EInfinity.CechLimit
