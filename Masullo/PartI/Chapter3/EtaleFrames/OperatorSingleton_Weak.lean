module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Comparison

/-!
# Quasi-isomorphisms of positive algebras

A weak equivalence is tested on one positive level and reflected by the singleton fibre.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorSingleton

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet MonoidalClosed CartesianMonoidalCategory
open Series
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex one) : SSet)

local notation "point(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
open SSet.HomotopyCategory

/-- Natural equivalence in the strict arity-one fibre. -/
theorem singleton :
    ∃ e : Edge point(lower (ChainAlgebra.evaluation R) ≫ CAlgEndpoint.toSingleton R)
      point(underlying R), e.IsEquivalence := by
  obtain ⟨a⟩ := nonempty_iso_mk_iff.mpr (resolved_equiv R)
  obtain ⟨b⟩ := nonempty_iso_mk_iff.mpr (underlying_equiv R)
  exact nonempty_iso_mk_iff.mp ⟨a ≪≫ b⟩

/-- Singleton quasi-isomorphisms are inverted by the coherent algebra functor. -/
theorem inverts {A B : ChainAlgebra R} (f : A ⟶ B)
    (hf : QuasiIso ((ChainAlgebra.evaluation R).map f)) :
    ((nerve.edgeMk f).map (OperatorRealization.algebras R)).IsEquivalence := by
  apply (CAlgEndpoint.forget_detects R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2 _).mp
  obtain ⟨e,he⟩ := singleton R
  apply invert_transfer he (nerve.edgeMk f)
  have h := (CAlgEndpoint.toSingleton_localizes R (TotalLoc.endpoint R).2).isEquivalence_map _
    ⟨_,_,_,hf,rfl⟩
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := _) ?_).mpr h
  exact congrArg (fun a => (CAlgEndpoint.toSingleton R).app (.op ⦋1⦌) a)
    (lower_edge (ChainAlgebra.evaluation R) f)

end Masullo.Complete.EInfinity.OperatorSingleton
