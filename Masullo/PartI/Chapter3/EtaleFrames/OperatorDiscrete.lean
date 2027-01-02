module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDiscrete_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrict

/-!
# The actual discrete endpoint in the positive model

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Identify the discrete algebras of the relative weighted construction with the ordinary discrete functor, coherently in all homomorphisms.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDiscrete

open CategoryTheory HomologicalComplex Masullo.ADII.Higher Masullo.ADII.Scholze
open OperatorConstant DiscreteResolution InjectionBar SSet
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

open OperatorDescent

variable (R : CommRingCat.{0})

/-- Regard a discrete algebra in the relative weight model as a simplicial family. -/
@[expose] def embed : nerve (CommAlgCat.{0} R) ⟶ nerve (ChainAlgebra R) where
  app _ := ↾fun x => x ⋙ (RelativeAlgebra.discrete R).embed
  naturality _ _ _ := rfl

/-- Comparison on the entire diagram of discrete algebras. -/
theorem compare_ordinary :
    Equivalent (TotalLoc.derivedAlgebras R).obj (embed R ≫ OperatorRealization.algebras R)
      (ordinary R ≫ OperatorRealization.algebras R) := by
  let : Quasicategory (TotalLoc.derivedAlgebras R).obj :=
    inferInstanceAs (Quasicategory (inertSections (derivedArity R) : SSet))
  let t := Functor.whiskerLeft (ULiftHom.down : ULiftHom.{1} (CommAlgCat.{0} R) ⥤ CommAlgCat.{0} R) (transform R)
  have h := AlgebraRoof.Family.mapTransformation_equivalence (OperatorRealization.algebras R)
    t (fun s => OperatorSingleton.inverts R _ (transform_quasi (ULiftHom.down.obj s)))
  exact equivalent_pre ⟨_, h⟩ (raiseIndex (CommAlgCat.{0} R))

/-- Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103.
Realizing the discrete input of the relative weighted algebra agrees with the established
polynomial-resolution functor on the entire nerve of commutative algebras. -/
theorem discrete_equiv :
    Equivalent (TotalLoc.derivedAlgebras R).obj (embed R ≫ OperatorRealization.algebras R)
      (toCAlg R) := by
  let : Quasicategory (TotalLoc.derivedAlgebras R).obj :=
    inferInstanceAs (Quasicategory (inertSections (derivedArity R) : SSet))
  exact (compare_ordinary R).trans (Rigid.reverse (discrete_equivalence R))

end Masullo.Complete.EInfinity.OperatorDiscrete
