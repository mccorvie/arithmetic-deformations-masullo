module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Presentation

/-!
# Changing the target of a presentation

Paper: Complete I.3.5.3.1, pp. 102–103. The required projection squares
are preserved by functors preserving the products of labels.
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

section
variable [HasProducts.{0} D] (T : P.Elementsᵒᵖ ⥤ D)

/-- The canonical presentation by the projections. -/
@[expose] def standard : Presentation P T (products P T) where
  π := proj P T
  limit _ := productIsProduct _
  comm f y := along_proj P T f _ y rfl
end

variable {P} {T : P.Elementsᵒᵖ ⥤ D} {B : C ⥤ D}

/-- Apply a functor which preserves the products in question. -/
@[expose] def Presentation.map (a : Presentation P T B) {E : Type*} [Category* E] (G : D ⥤ E)
    [∀ i, PreservesLimitsOfShape (Discrete (P.obj (op i))) G] :
    Presentation P (T ⋙ G) (B ⋙ G) where
  π i x := G.map (a.π i x)
  limit i := isLimitFanMkObjOfIsLimit G _ (a.π i) (a.limit i)
  comm f y := (G.map_comp _ _).symm.trans
    ((congrArg G.map (a.comm f y)).trans (G.map_comp _ _))

end Labelled

end Masullo.Complete.EInfinity.CechLimit
