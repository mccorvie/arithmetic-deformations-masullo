module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Adjunction

/-!
# Computing the ordinary limit by fibre products

Paper: Complete I.3.5.3.1, pp. 102–103. Cone points over a product diagram and over the
diagram of individual factors coincide.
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

variable [HasProducts.{0} D] [HasLimitsOfShape P.Elementsᵒᵖ D]
  [HasLimitsOfShape C D] (T : P.Elementsᵒᵖ ⥤ D)

/-- A cone over the product diagram by grouping the limit projections. -/
@[expose] def gather (i : C) : limit T ⟶ value P T i :=
  Pi.lift fun x => limit.π T (node P i x)

theorem gather_proj (i : C) (x : P.obj (op i)) :
    gather P T i ≫ proj P T i x = limit.π T (node P i x) :=
  Pi.lift_comp_π _ _

/-- The ordinary comparison in the direction of the derived pullback. -/
@[expose] def fromProducts : limit (products P T) ⟶ limit T :=
  limit.pre (products P T) (projection P) ≫ limMap (project P T)

theorem fromProducts_proj (i : I) :
    fromProducts P T ≫ limit.π T i =
      limit.π (products P T) i.unop.obj.unop ≫ proj P T _ i.unop.val := by
  rw [fromProducts, Category.assoc, limMap_π, limit.pre_π_assoc]
  rfl

/-- The ordinary comparison in the other direction. -/
@[expose] def toProducts : limit T ⟶ limit (products P T) :=
  limit.lift _ { pt := limit T
                 π := {
                   app := gather P T
                   naturality := by
                     intro i j f
                     apply ext P T
                     intro y
                     change (𝟙 _ ≫ gather P T j) ≫ _ = (gather P T i ≫ along P T f) ≫ _
                     erw [Category.id_comp, gather_proj, Category.assoc, along_proj P T f _ y rfl,
                       ← Category.assoc, gather_proj, limit.w] } }

theorem toProducts_proj (i : C) :
    toProducts P T ≫ limit.π (products P T) i = gather P T i :=
  limit.lift_π _ _

theorem fromProducts_inv : IsIso (fromProducts P T) := by
  refine ⟨⟨toProducts P T, ?_, ?_⟩⟩
  · apply limit.hom_ext
    intro i
    apply ext P T
    intro x
    rw [Category.id_comp, Category.assoc, toProducts_proj]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (gather_proj P T i x)).trans
      (fromProducts_proj P T (node P i x)))
  · apply limit.hom_ext
    intro i
    erw [Category.assoc, fromProducts_proj, ← Category.assoc, toProducts_proj, gather_proj,
      Category.id_comp]
    rfl

end Labelled

end Masullo.Complete.EInfinity.CechLimit
