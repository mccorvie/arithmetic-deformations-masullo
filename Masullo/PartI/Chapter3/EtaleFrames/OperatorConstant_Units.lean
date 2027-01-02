module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Product

/-!
# The unit legs of a strict product

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The left and right unit laws in the external product convention use heterogeneous equality across degrees.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorConstant

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open OperatorLabels InjectionBar SSet
open scoped Mixed TensorProduct MonObj Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

variable (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ))

theorem left (p : ℤ) (x : A.X.X p) :
    HEq (mul A 0 p (one A) x) x := by
  have h := MonObj.one_mul A.X
  rw [← tensorHom_id] at h
  have ht := congrArg (fun f => ((Element.one R).pair (Element.mk p x)).map f) h
  erw [Element.map_comp, Element.tensor, Element.map_id, unit_element, pair, Element.map_left] at ht
  exact (Element.mk.inj ht).2

theorem right_element (X : Ch) (x : Element X) :
    (x.pair (Element.one R)).map (ρ_ X).hom = x := by
  rw [Element.pair_eq x (Element.one R) (add_zero x.deg)]
  exact congrArg (Element.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_rightUnitor_hom_f X x.deg))
      (x.val ⊗ₜ[R] (1 : R))).trans (one_smul R x.val))

theorem right (p : ℤ) (x : A.X.X p) :
    HEq (mul A p 0 x (one A)) x := by
  have h := MonObj.mul_one A.X
  rw [← id_tensorHom] at h
  have ht := congrArg (fun f => ((Element.mk p x).pair (Element.one R)).map f) h
  erw [Element.map_comp, Element.tensor, Element.map_id, unit_element, pair, right_element] at ht
  exact (Element.mk.inj ht).2

end Masullo.Complete.EInfinity.OperatorConstant
