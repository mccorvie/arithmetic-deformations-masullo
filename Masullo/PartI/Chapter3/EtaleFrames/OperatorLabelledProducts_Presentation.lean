module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Exact

/-!
# Recognizing the diagram from its projections

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the product construction
with any diagram realizing the same projections and the same maps between factors.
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

/-- A diagram whose terms are the products of the specified factors and whose
arrows agree on all projections. -/
structure Presentation (T : P.Elementsᵒᵖ ⥤ D) (B : C ⥤ D) where
  π : ∀ i x, B.obj i ⟶ T.obj (node P i x)
  limit : ∀ i, IsLimit (Fan.mk (B.obj i) (π i))
  comm : ∀ {i j} (f : i ⟶ j) (y : P.obj (op j)),
    B.map f ≫ π j y = π i (P.map f.op y) ≫ T.map (edge P f rfl)

variable {P} {T : P.Elementsᵒᵖ ⥤ D} {B : C ⥤ D}
namespace Presentation
variable (a : Presentation P T B) [HasProducts.{0} D]

/-- The universal isomorphism to the chosen product. -/
@[expose] def atIndex (i : C) : B.obj i ≅ value P T i :=
  (a.limit i).conePointUniqueUpToIso (productIsProduct (fun x => T.obj (node P i x)))

theorem atIndex_proj (i : C) (x : P.obj (op i)) :
    (a.atIndex i).hom ≫ proj P T i x = a.π i x :=
  (a.limit i).conePointUniqueUpToIso_hom_comp
    (productIsProduct (fun y => T.obj (node P i y))) (Discrete.mk x)

/-- The original product diagram retains the given reindexing. -/
@[expose] def iso : B ≅ products P T :=
  NatIso.ofComponents a.atIndex (by
    intro i j f
    change B.map f ≫ (a.atIndex j).hom = (a.atIndex i).hom ≫ along P T f
    apply Labelled.ext P T
    intro y
    rw [Category.assoc, Category.assoc, atIndex_proj, along_proj P T f _ y rfl,
      ← Category.assoc, atIndex_proj]
    exact a.comm f y)

end Presentation

end Labelled

end Masullo.Complete.EInfinity.CechLimit
