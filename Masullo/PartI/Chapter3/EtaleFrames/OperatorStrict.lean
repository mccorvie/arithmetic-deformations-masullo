module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrict_Resolution

/-!
# Comparison on all discrete commutative algebras

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The positive constant model of a discrete algebra is naturally equivalent to its established realization in the derived symmetric monoidal category via a polynomial resolution.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorConstant

open CategoryTheory MonoidalCategory Masullo.ADII.Higher
open OperatorLabels InjectionBar SSet OperatorDescent OperatorDescent.Series
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms
variable {R : CommRingCat.{0}}

open TauCeti CategoryOfOperators OperatorLevels OperatorTuples OperatorRestriction DiscreteResolution
open scoped CategoryTheory.Prod
attribute [local instance high] resolutionFlatBraided

local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

open OperatorRealization
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance high] originalBraiding

variable {S : Type 1} [SmallCategory S]
variable (G : S ⥤ CommMon (CochainComplex (ModuleCat.{0} R) ℤ))

variable (R : CommRingCat.{0})

/-- The ordinary algebra viewed as a positive diagram, with no resolution or flatness input. -/
@[expose] def ordinary : nerve (CommAlgCat.{0} R) ⟶ nerve (ChainAlgebra R) where
  app _ := ↾fun x => x ⋙ discrete R ⋙ constant R
  naturality _ _ _ := rfl

theorem ordinary_vertex (A : CommAlgCat.{0} R) :
    (ordinary R).app (.op ⦋0⦌) (nerveEquiv.symm A) =
      nerveEquiv.symm (obj ((discrete R).obj A)) := ComposableArrows.ext₀ rfl

theorem ordinary_edge {A B : CommAlgCat.{0} R} (f : A ⟶ B) :
    (ordinary R).app (.op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (map ((discrete R).map f)) :=
  (ComposableArrows.mk₁_hom (ComposableArrows.mk₁ f ⋙ discrete R ⋙ constant R)).symm

/-- Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103.
The named realization on all commutative algebras agrees, by a coherent natural equivalence,
with the realization of the constant positive diagram on the unmodified algebra in degree zero. -/
theorem discrete_equivalence :
    Equivalent (TotalLoc.derivedAlgebras R).obj (toCAlg R)
      (ordinary R ≫ OperatorRealization.algebras R) := by
  have h := (equivalent (resolved R)
    (fun s => ambientResolution_flat R (ULiftHom.down.obj s))).trans (resolve_equiv R)
  exact equivalent_pre h (raiseIndex (CommAlgCat.{0} R))

end Masullo.Complete.EInfinity.OperatorConstant
