module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Labels

/-!
# Products indexed by the labels

Paper: Complete I.3.5.3.1, pp. 102–103. Form each product in the chosen target
category. Its projections specify the transition maps uniquely.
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

/-- The product diagram over one index. -/
@[expose] def value (i : C) : D :=
  ∏ᶜ fun x => T.obj (node P i x)

/-- Projection to the factor at one label. -/
@[expose] def proj (i : C) (x : P.obj (op i)) :
    value P T i ⟶ T.obj (node P i x) :=
  Pi.π _ x

theorem ext {i : C} {Z : D} {u v : Z ⟶ value P T i}
    (e : ∀ x, u ≫ proj P T i x = v ≫ proj P T i x) : u = v :=
  Pi.hom_ext _ _ e

variable {i j k : C}

/-- Pull back the label, project, then make the indicated change of factor. -/
@[expose] def along (f : i ⟶ j) : value P T i ⟶ value P T j :=
  Pi.lift fun y => proj P T i (P.map f.op y) ≫ T.map (edge P f rfl)

theorem along_proj (f : i ⟶ j) (x : P.obj (op i)) (y : P.obj (op j))
    (h : P.map f.op y = x) :
    along P T f ≫ proj P T j y = proj P T i x ≫ T.map (edge P f h) := by
  subst x
  exact Pi.lift_comp_π _ _

end Labelled

end Masullo.Complete.EInfinity.CechLimit
