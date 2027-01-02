module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Algebra

/-!
# Functoriality of the constant levels

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. A strict morphism gives a compatible map at every level.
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

variable {A B : CommMon (CochainComplex (ModuleCat.{0} R) ℤ)} (f : A ⟶ B)

theorem preserves_one : f.hom.hom.f 0 (one A) = one B := by
  have h := IsMonHom.one_hom f.hom.hom
  exact DFunLike.congr_fun (congrArg (fun g => (g.f 0).hom) h) (1 : R)

theorem preserves_mul (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    f.hom.hom.f _ (mul A p q x y) = mul B p q (f.hom.hom.f _ x) (f.hom.hom.f _ y) := by
  have h := congrArg (fun g => ((Element.mk p x).pair (Element.mk q y)).map g)
    (IsMonHom.mul_hom f.hom.hom)
  erw [Element.map_comp, Element.map_comp, Element.tensor] at h
  exact eq_of_heq (Element.mk.inj h).2

/-- The constant diagram on an algebra map. -/
@[expose] def map : obj A ⟶ obj B where
  app _ := f.hom.hom
  natural _ := (Category.id_comp _).trans (Category.comp_id _).symm
  unit := preserves_one f
  mul _ _ := preserves_mul f

/-- Regard strict commutative algebras as constant positive chain algebras. -/
@[expose] def constant (R : CommRingCat.{0}) : CommMon (CochainComplex (ModuleCat.{0} R) ℤ) ⥤ ChainAlgebra R where
  obj := obj
  map := map
  map_id _ := rfl
  map_comp _ _ := rfl

end Masullo.Complete.EInfinity.OperatorConstant
