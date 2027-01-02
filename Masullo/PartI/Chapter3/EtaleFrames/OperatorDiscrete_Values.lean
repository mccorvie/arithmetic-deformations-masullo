module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra.Discrete
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Recovery
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraResolution

/-!
# The two discrete models agree on coefficients

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Compare the single complexes used in the original positive construction and the constant-algebra functor, respecting the specified degree-zero identifications.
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

/-- The chain map which reads the original degree-zero coefficient. -/
@[expose] def read (I : FintypeCat.{0}) :
    ((RelativeAlgebra.discrete R).embed.obj A).level I ⟶ ((discrete R).obj A).X :=
  (eqToHom (RelativeAlgebra.discrete_level R I)).app A

theorem read_zero (I : FintypeCat.{0}) :
    (read A I).f 0 = ((RelativeAlgebra.discrete R).value A I).hom :=
  RelativeAlgebra.discrete_level_zero R I A

theorem read_iso (I : FintypeCat.{0}) : IsIso (read A I) := by
  change IsIso ((eqToHom (RelativeAlgebra.discrete_level R I)).app A)
  infer_instance

theorem read_natural {I J : FintypeCat.{0}} (u : I ↪ J) :
    ((RelativeAlgebra.discrete R).embed.obj A).rename u ≫ read A J = read A I := by
  ext p : 1
  by_cases hp : p = 0
  · subst p
    rw [HomologicalComplex.comp_f, read_zero, read_zero]
    exact (RelativeAlgebra.discrete R).injection A u
  exact ((RelativeAlgebra.discrete R).zero_off A I p hp).eq_of_src _ _

theorem read_map {A B : CommAlgCat.{0} R} (f : A ⟶ B) (I : FintypeCat.{0}) :
    ((RelativeAlgebra.discrete R).embed.map f).app I ≫ read B I = read A I ≫ ((discrete R).map f).hom.hom := by
  ext p : 1
  by_cases hp : p = 0
  · subst p
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, read_zero, read_zero, discrete_map]
    exact (RelativeAlgebra.discrete R).map_value f I
  exact ((RelativeAlgebra.discrete R).zero_off A I p hp).eq_of_src _ _

end Masullo.Complete.EInfinity.OperatorDiscrete
