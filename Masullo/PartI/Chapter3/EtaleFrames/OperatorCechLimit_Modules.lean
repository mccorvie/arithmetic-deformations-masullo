module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Transfer

/-!
# Limits of strict diagrams of complexes in the singleton fibre

Paper: Complete I.3.5.3.1, pp. 102–103. Use the explicit replacement model of the derived limit. Transport the entire diagram to the fibre used by the algebra construction.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

theorem modules (G : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    Admits (nerveMap (D ⋙ G) ≫ toSingleton R) := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨h, hh, a, ha⟩ := (replaced_isLocalization (R := R)).exists_isCategoricalEquivalence
    (toSingleton_localizes R (TotalLoc.endpoint R).2)
  have hl := (isLimitCone_comp_iff_of_isCategoricalEquivalence hh _).2
    (Diagram.ofFunctor G).isLimitCone_cone
  have h₀ : Admits (nerveMap (D ⋙ G) ≫ replaced R ≫ h) := by
    refine ⟨_, ?_, hl⟩
    rw [← Category.assoc, Diagram.inr_cone_ofFunctor, Category.assoc]
    rfl
  exact h₀.transport ((alike_iff_exists.mpr ⟨a, ha⟩).pre _)

end Masullo.Complete.EInfinity.CechLimit
