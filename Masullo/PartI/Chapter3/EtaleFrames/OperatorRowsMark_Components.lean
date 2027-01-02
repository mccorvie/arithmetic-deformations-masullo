module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Transport

/-!
# Comparing the complexes of products

Paper: Complete I.3.5.3.1, pp. 102–103. Take the exact functor of products of the fibres on the specified comparison of derived diagrams. Both sides carry the original presentation maps.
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

variable [Abelian D] [HasProducts.{0} D] [HasDerivedCategory (C ⥤ D)]
variable [HasDerivedCategory (P.Elementsᵒᵖ ⥤ D)]

attribute [local instance] additive limits

/-- Take the exact functor of products of the fibres on the specified comparison of derived diagrams. -/
@[expose] def productIso {T T' : P.Elementsᵒᵖ ⥤ CochainComplex D ℤ}
    {B B' : C ⥤ CochainComplex D ℤ} (a : Presentation P T B) (b : Presentation P T' B')
    (hf : ∀ i, Finite (P.obj (op i)))
    (e : DerivedCategory.Q.obj (collectQ.obj T) ≅ DerivedCategory.Q.obj (collectQ.obj T')) :
    DerivedCategory.Q.obj (collectQ.obj B) ≅ DerivedCategory.Q.obj (collectQ.obj B') := by
  have := colimits P (D := D) hf
  let Q := DerivedCategory.Q (C := C ⥤ D)
  let W := push P (D := D)
  exact Q.mapIso a.collect ≪≫ (W.mapDerivedCategoryFactors.app _).symm ≪≫
    W.mapDerivedCategory.mapIso e ≪≫ W.mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso b.collect.symm

end Labelled

end Masullo.Complete.EInfinity.CechLimit
