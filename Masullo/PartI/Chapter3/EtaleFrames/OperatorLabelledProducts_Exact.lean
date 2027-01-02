module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Push

/-!
# Exactness of the product construction

Paper: Complete I.3.5.3.1, pp. 102–103. The functor on labelled factors is
exact because each fibre is finite.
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

/-- Collect the factors into a discrete diagram, before applying the product. -/
@[expose] def family (i : C) : (P.Elementsᵒᵖ ⥤ D) ⥤ (Discrete (P.obj (op i)) ⥤ D) where
  obj T := Discrete.functor fun x => T.obj (node P i x)
  map v := Discrete.natTrans fun x => v.app (node P i x.as)
  map_id _ := rfl
  map_comp _ _ := rfl

variable [Abelian D] [HasProducts.{0} D]

theorem limits : PreservesFiniteLimits (push P (D := D)) := by
  apply preservesFiniteLimits_of_evaluation
  intro i
  have : PreservesFiniteLimits (family P (D := D) i) :=
    preservesFiniteLimits_of_evaluation _ fun x =>
      inferInstanceAs (PreservesFiniteLimits ((evaluation P.Elementsᵒᵖ D).obj (node P i x.as)))
  exact inferInstanceAs (PreservesFiniteLimits (family P (D := D) i ⋙ lim))

theorem colimits (hf : ∀ i, Finite (P.obj (op i))) : PreservesFiniteColimits (push P (D := D)) := by
  apply preservesFiniteColimits_of_evaluation
  intro i
  have : PreservesFiniteColimits (family P (D := D) i) :=
    preservesFiniteColimits_of_evaluation _ fun x =>
      inferInstanceAs (PreservesFiniteColimits ((evaluation P.Elementsᵒᵖ D).obj (node P i x.as)))
  have : HasFiniteBiproducts D := by apply HasFiniteBiproducts.of_hasFiniteProducts
  have : Finite (P.obj (op i)) := hf i
  have : PreservesFiniteColimits (lim : (Discrete (P.obj (op i)) ⥤ D) ⥤ D) :=
    preservesFiniteColimits_of_natIso HasBiproductsOfShape.colimIsoLim
  exact inferInstanceAs (PreservesFiniteColimits (family P (D := D) i ⋙ lim))

end Labelled

end Masullo.Complete.EInfinity.CechLimit
