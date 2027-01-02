module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodResidue_Realization
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodWeight_Positive

/-!
# The integral preimage for a normalized divisible comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The cosimplicial image quotient gives corrections in every positive degree. The arrow to the original algebra is a quasi-isomorphism.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Scholze Masullo.ADII.Higher

variable {A B : SimplexCategory ⥤ CommAlgCat.{0} R}
variable (μ : R) (f : A ⟶ B)

local notation "U" => RelativeAlgebra.modules R

local notation "bR" => CommRingCat.of R
local notation "F" => RelativeAlgebra.functor R
local notation "Real" => realizationBEFunctor (CommRingCat.of R)
local notation "Tot" => InjectionBar.realization (CommRingCat.of R)

theorem residue_detect (s : SimplexCategory) :
    Detect μ (((U).map f).app s) (((U).map (residueProjection μ f)).app s) :=
  residue_zero μ f s

/-- Normalized divisibility gives the corrections on the actual realization. -/
theorem correction_of_normal
    (h : ∀ m : ℕ, 0 < m → NormalDivisible (μ^m) f m) :
    Integral.Correction (R := bR) μ (((F) ⋙ Real).map f) := by
  apply correction
  intro n hn
  let r := μ^(n+1).toNat
  exact positive_of_quotient μ f (residueProjection r f) n hn
    (residue_detect r f) (residue_surjective r f)
    (residue_exact r f (n+1) (le_of_lt hn) (h _ (by omega)))

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The left leg of the integral
algebra comparison is invertible on cochains. -/
theorem integral_quasiIso
    (hμ : Regular (R := bR) μ (((F) ⋙ Real).obj B))
    (h : ∀ m : ℕ, 0 < m → NormalDivisible (μ^m) f m) :
    QuasiIso (Integral.forget hμ (((F) ⋙ Real).map f)).map :=
  Integral.forget_quasiIso hμ _ (correction_of_normal μ f h)
end Masullo.Complete.EInfinity.BEDecalage.Residue
