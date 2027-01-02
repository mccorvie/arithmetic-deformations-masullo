module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDiscrete_Values

/-!
# The external products on the discrete diagrams

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The value identification sends all products to ordinary multiplication and the nullary operation to the unit.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDiscrete

open CategoryTheory HomologicalComplex Masullo.ADII.Higher Masullo.ADII.Scholze
open OperatorConstant DiscreteResolution InjectionBar SSet
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (A : CommAlgCat.{0} R)
theorem one_value :
    OperatorConstant.one ((discrete R).obj A) = (1 : A) :=
  eq_of_heq (Element.mk.inj (discrete_one A)).2

theorem mul_value (x y : A) :
    OperatorConstant.mul ((discrete R).obj A) 0 0 x y = x*y :=
  eq_of_heq (Element.mk.inj (discrete_mul A x y)).2

theorem unit :
    (read A (FintypeCat.of (Fin 0))).f 0 ((RelativeAlgebra.discrete R).embed.obj A).unit =
      (obj ((discrete R).obj A)).unit := by
  erw [read_zero]
  exact ((RelativeAlgebra.discrete R).unit_value A).trans (one_value A).symm

theorem product (I J : FintypeCat.{0}) (p q : ℤ) (x : (((RelativeAlgebra.discrete R).embed.obj A).level I).X p)
    (y : (((RelativeAlgebra.discrete R).embed.obj A).level J).X q) :
    (read A (FintypeCat.of (I ⊕ J))).f (p+q) (((RelativeAlgebra.discrete R).embed.obj A).mul I J p q x y) =
      OperatorConstant.mul ((discrete R).obj A) p q ((read A I).f p x) ((read A J).f q y) := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst p q
      change (read A _).f 0 _ = _
      erw [read_zero, read_zero, read_zero, mul_value, (RelativeAlgebra.discrete R).mul_value]
      rfl
    · have := ModuleCat.subsingleton_of_isZero ((RelativeAlgebra.discrete R).zero_off A J q hq)
      rw [Subsingleton.elim y 0, map_zero, map_zero, map_zero, map_zero]
  · have := ModuleCat.subsingleton_of_isZero ((RelativeAlgebra.discrete R).zero_off A I p hp)
    rw [Subsingleton.elim x 0, map_zero, map_zero, LinearMap.zero_apply,
      map_zero, map_zero, LinearMap.zero_apply]

end Masullo.Complete.EInfinity.OperatorDiscrete
