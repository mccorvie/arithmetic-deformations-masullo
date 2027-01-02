module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Inert

/-!
# From families over Fin* to sections

The family over arity gives a simplicial functor to the quasicategory of coherent sections.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorRealization

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

open MonoidalClosed CartesianMonoidalCategory

/-- Pair the parameter and the arity in the order used in descent. -/
@[expose] def pair {S B : Type 1} [SmallCategory S] [SmallCategory B] :
    nerve B ⊗ nerve S ⟶ nerve (S × B) where
  app _ := ↾fun x => x.2.prod' x.1
  naturality _ _ _ := rfl

variable (R : CommRingCat.{0})

/-- Family of sections obtained from the relative extension. -/
def sections : nerve (ChainAlgebra R) ⟶ coherentSections (derivedArity R) :=
  ihomOver.homEquiv.symm
    ⟨pair ≫ realize R, by rw [Category.assoc, realize_over, Category.comp_id]; rfl⟩

theorem family_sections :
    (ihomOver.homEquiv (sections R)).val = pair ≫ realize R := by
  rw [sections, Equiv.apply_symm_apply]

theorem sections_inert (A : ChainAlgebra R)
    {x y : (nerve FinPointed.{1}) _⦋0⦌} (e : Edge x y) (h : FinPointed.inert e.edge.hom) :
    (e.map (ihomOver.obj₀Equiv ((sections R).app (.op ⦋0⦌)
      (nerveEquiv.symm A))).val).IsCoCartesian (derivedArity R) := by
  apply (inert A e.edge.hom h).of_edge_eq
  erw [ihomOver.obj₀Equiv_app_coe (sections R) (nerveEquiv.symm A), Edge.map_edge, Edge.map_edge,
    NatTrans.comp_app_apply, lift_id_const_app_one, ← nerve.edgeMk_id, nerve.edgeMk_edge,
    family_sections, NatTrans.comp_app_apply]
  exact congrArg (fun a => (realize R).app (.op ⦋1⦌) a)
    (ComposableArrows.mk₁_hom ((ComposableArrows.mk₁ (𝟙 A)).prod' e.edge))

end Masullo.Complete.EInfinity.OperatorRealization
