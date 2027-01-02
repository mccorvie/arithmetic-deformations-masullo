module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Parameter
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Sections
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization

/-!
# From an operator transformation to the algebra map

The comparison need not be invertible. The verticality retained
through both descents allows a lift to inert sections with exactly the
specified homotopy after forgetting to the operator diagram.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher OperatorDescent OperatorLabels OperatorTuples
open scoped Simplicial CategoryTheory.Prod

attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "L" => positive.FullSubcategory
local notation "B" => (FinPointed : Type 1)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]

open MonoidalClosed CartesianMonoidalCategory CAlgEndpoint Arity

section Lift

variable {X K : SSet.{1}} {q : X ⟶ nerve B}
  {f g : K ⟶ (inertSections q : SSet)}

/-- Lift a prescribed vertical comparison, keeping the whole homotopy. -/
theorem lift_operator_edge (e : OverIdentity q (run q f) (run q g)) :
    ∃ a : Edge pt(f) pt(g),
      (ihomEdgeEquiv f g a).h ≫ includeSections q =
        restrictedPath (𝟙 (nerve B ⊗ K)) e.val := by
  have hv : ((ihom (nerve B ⊗ K)).map q).app _ e.val.edge =
      (Edge.id pt(run q g ≫ q)).edge := by
    rw [e.over, Rigid.post_vertex, run_over, run_over]
  let v := restrictedPath (𝟙 (nerve B ⊗ K)) e.val
  have h₀ : ι₀ ≫ v = f ≫ includeSections q := by
    dsimp only [v]
    rw [restricted_zero, Category.id_comp, run_curry, includeSections]
  have h₁ : ι₁ ≫ v = g ≫ includeSections q := by
    dsimp only [v]
    rw [restricted_one, Category.id_comp, run_curry, includeSections]
  have hw : Subcomplex.range v ≤ coherentSections q := path_sections e.val hv
  obtain ⟨H, hH⟩ := lift_inert q f g v h₀ h₁ hw
  exact ⟨(ihomEdgeEquiv f g).symm H, by rw [Equiv.apply_symm_apply]; exact hH⟩

end Lift

variable (φ : R →+* S) (F : J ⥤ ChainAlgebra R) (G : J ⥤ ChainAlgebra S)
local notation "pr" => Union.withParam OperatorLabels.arity J

/-- The realized algebra family for a diagram of positive chain algebras. -/
@[expose] def paramAlgebra : nerve J ⟶ (TotalLoc.derivedAlgebras R).obj :=
  nerveMap F ≫ OperatorRealization.algebras R

theorem paramAlgebra_run :
    run (derivedArity R) (paramAlgebra F) = OperatorRealization.pair ≫ paramRealize F := by
  erw [run, paramAlgebra, Category.assoc, OperatorRealization.algebras_sections,
    ihomOver.homEquiv_comp_coe, OperatorRealization.family_sections]
  rfl

theorem paramAlgebra_extended :
    run (derivedArity S) (paramAlgebra F ≫ extend φ) =
      OperatorRealization.pair ≫ paramRealize F ≫ (descent φ).map := by
  have h (T : CommRingCat.{0}) (u : nerve J ⟶ (TotalLoc.derivedAlgebras T).obj) :
      run (derivedArity T) u = nerve B ◁ u ≫ evaluate (derivedArity T) := by
    erw [run, ← ihomOver.homEquiv_comp_coe]
    rfl
  rw [← Category.assoc, ← paramAlgebra_run, h R (paramAlgebra F)]
  erw [h S (paramAlgebra F ≫ extend φ), MonoidalCategory.whiskerLeft_comp, Category.assoc,
    extend_evaluate, Category.assoc]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar
