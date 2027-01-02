module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDiscrete_Products

/-!
# Comparison of the two discrete algebra diagrams

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The levelwise coefficient maps preserve renamings and external products and assemble to a natural transformation of positive algebras with invertible components on each level.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDiscrete

open CategoryTheory HomologicalComplex Masullo.ADII.Higher Masullo.ADII.Scholze
open OperatorConstant DiscreteResolution InjectionBar SSet
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

/-- Read the coefficients of the positive discrete algebra. -/
@[expose] def compare (A : CommAlgCat.{0} R) :
    (RelativeAlgebra.discrete R).embed.obj A ⟶ (discrete R ⋙ constant R).obj A where
  app := read A
  natural u := (read_natural A u).trans (Category.comp_id _).symm
  unit := unit A
  mul := product A

/-- Natural comparison, as algebras, on every commutative algebra. -/
@[expose] def transform (R : CommRingCat.{0}) :
    (RelativeAlgebra.discrete R).embed ⟶ discrete R ⋙ constant R where
  app := compare
  naturality _ _ f := ChainAlgebra.Hom.ext (funext (read_map f))

theorem transform_quasi (A : CommAlgCat.{0} R) :
    QuasiIso ((ChainAlgebra.evaluation R).map ((transform R).app A)) := by
  change QuasiIso (read A (FintypeCat.of (Fin 1)))
  have := read_iso A (FintypeCat.of (Fin 1))
  infer_instance

end Masullo.Complete.EInfinity.OperatorDiscrete
