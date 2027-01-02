module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SingletonLift
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SingletonHomotopy

/-!
# Computing the prescribed inverse on simplex generators
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell


open CochainComplex

variable (B : CommRingCat.{0}) (o : Orders)

attribute [local instance] FintypeCat.fintype
local notation "K" => SimplexCategory ⥤ (ModuleCat B : Type 1)
local notation "Q" => HomotopyCategory.quotient (SimplexCategory ⥤ (ModuleCat B : Type 1)) (ComplexShape.up ℤ)

variable (I : FintypeCat.{0}) [Unique I]

/-- The original comparison and evaluation on generators induce the same
map in the homotopy category. -/
def singletonHomotopy :
    Homotopy ((diagram B o).simplexEquiv I inferInstance).inv (fromSimplex B (o I)) := by
  have h := IsKProjective.leftOrthogonal (simplexChains B)
  rw [← ObjectProperty.isColocal_trW, ← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  have he := h ((Q).map (weightAugmentation B (o I)))
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 (quasiIso_weightAugmentation B (o I)))
  apply HomotopyCategory.homotopyOfEq
  apply he.injective
  change _ ≫ _ = _ ≫ _
  erw [← (Q).map_comp, ← (Q).map_comp, fromSimplex_augmentation]
  exact congrArg (Q).map ((diagram B o).simplexEquiv_inv_ε I inferInstance)

/-- Evaluation on the simplex generators may be used for the particular
weight equivalence of the relative algebra. -/
theorem precomp_singleton (X : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {C : Type*} [Category* C] (F : CochainComplex (ModuleCat.{0} B) ℤ ⥤ C)
    (hF : ∀ {A A'} (f : A ⟶ A'), QuasiIso f → IsIso (F.map f)) :
    F.map ((precomp ((diagram B o).simplexEquiv I inferInstance).inv).app X) =
      F.map ((precomp (fromSimplex B (o I))).app X) :=
  precomp_homotopy X F hF (singletonHomotopy B o I)

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
