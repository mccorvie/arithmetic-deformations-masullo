module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Product

/-!
# Associativity and symmetry of the external product

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Read the commutative monoid axioms on homogeneous tensors with the Koszul sign.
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

theorem element_assoc (x y z : Element A.X) :
    (((x.pair y).map μ[A.X]).pair z).map μ[A.X] =
      (x.pair ((y.pair z).map μ[A.X])).map μ[A.X] := by
  have h := MonObj.mul_assoc A.X
  rw [← tensorHom_id, ← id_tensorHom] at h
  have ht := congrArg (fun f => ((x.pair y).pair z).map f) h
  rw [Element.map_comp, Element.tensor, Element.map_id, Element.map_comp,
    Element.map_assoc, Element.map_comp, Element.tensor, Element.map_id] at ht
  exact ht

theorem assoc (p q r : ℤ) (x : A.X.X p) (y : A.X.X q) (z : A.X.X r) :
    HEq (mul A (p+q) r (mul A p q x y) z)
      (mul A p (q+r) x (mul A q r y z)) :=
  (Element.mk.inj (element_assoc A ⟨p,x⟩ ⟨q,y⟩ ⟨r,z⟩)).2

theorem comm (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    HEq (mul A p q x y)
      ((if Even (p*q) then (1:ℤ) else -1) • mul A q p y x) := by
  have ht := congrArg (fun f => ((Element.mk p x).pair (Element.mk q y)).map f)
    (IsCommMonObj.mul_comm A.X).symm
  erw [pair, Element.map_comp, Element.map_swap, Element.map_sign, pair] at ht
  dsimp only [Element.sign] at ht
  rw [parity] at ht
  exact (Element.mk.inj ht).2

end Masullo.Complete.EInfinity.OperatorConstant
