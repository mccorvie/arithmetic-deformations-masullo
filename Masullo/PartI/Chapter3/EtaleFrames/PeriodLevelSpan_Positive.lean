module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Residue

/-!
# The integral source is a positive diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The normalized divisibility test implies equivalence on every nonempty level by the residue argument.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Higher Masullo.ADII.Scholze
open BEDecalage.Residue

variable {R : Type} [CommRing R]
variable {A B : SimplexCategory ⥤ CommAlgCat.{0} R}
variable (μ : R) (f : A ⟶ B)

local notation "bR" => CommRingCat.of R
local notation "F" => RelativeAlgebra.functor R
local notation "pt" => FintypeCat.of (Fin 1)


theorem relative_incl_quasiIso
    (h : ∀ m : ℕ, 0 < m → NormalDivisible (μ^m) f m)
    (I : FintypeCat.{0}) (hI : Nonempty I) : QuasiIso ((source (R := bR) μ ((F).map f)).incl I) := by
  apply Family.incl_quasiIso
  apply source_adjust
  intro n hn x hx
  let r := μ^(n+1).toNat
  let π := (F).map (residueProjection r f)
  exact adjust_of_test (R := bR) μ ((F).map f) I hn (π.app I)
    (level_detect (residue_detect r f) I)
    (level_lift (residue_surjective r f) I n hn)
    (residue_level r f I hI (n+1) (le_of_lt hn) (h _ (by omega))) x hx

theorem relative_positive
    (h : ∀ m : ℕ, 0 < m → NormalDivisible (μ^m) f m) : (source (R := bR) μ ((F).map f)).Positive :=
  (source (R := bR) μ ((F).map f)).positive_of_incl (relative_incl_quasiIso μ f h)

end Masullo.Complete.EInfinity.Levels
