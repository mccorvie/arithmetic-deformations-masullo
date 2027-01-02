module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Level
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Universal

/-!
# Integral period comparison on an empty chart

Paper: Complete I.3.5.3.1, pp. 102–103. Include the prescribed zero evaluation among the allowable
arrows. Its integral comparison is a weak equivalence without any
assumptions on μ.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty

open CategoryTheory CategoryTheory.Limits Masullo.ADII.Higher HomologicalComplex

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

open Levels AlgebraRoof.Family
variable (μ : R)
local notation "nilA" => OperatorEmpty.terminal R
local notation "ev" => ChainAlgebra.evaluation R

theorem ready_blank : Ready μ (nilA) := by
  intro I
  refine ⟨fun j _ _ _ => ?_, fun j _ => blank_sub R j⟩
  exact show (_ : (blank R).X _) = _ from Subsingleton.elim _ _

theorem zero_forget (h : (source μ (𝟙 (nilA))).Positive) :
    QuasiIso ((ev).map (Levels.forget μ (𝟙 (nilA)) h)) := by
  have hi : IsIso ((ev).map (Levels.forget μ (𝟙 (nilA)) h)) :=
    incl_iso R (source μ (𝟙 (nilA))) (FintypeCat.of (Fin 1))
  infer_instance

theorem zero_lift (h : (source μ (𝟙 (nilA))).Positive) (w : Ready μ (nilA)) :
    QuasiIso ((ev).map (Levels.lift μ (𝟙 (nilA)) h w)) := by
  have hi : IsIso ((ev).map (Levels.lift μ (𝟙 (nilA)) h w)) :=
    zero_iso _ (sublevel_zero R (source μ (𝟙 (nilA))) (FintypeCat.of (Fin 1)))
      (sublevel_zero R (family μ (nilA)) (FintypeCat.of (Fin 1)))
  infer_instance

/-- The identity evaluation of the terminal algebra. -/
@[expose] def emptyInput : (allowed μ).FullSubcategory :=
  ⟨Arrow.mk (𝟙 (nilA)), ready_blank R μ, sublevel_positive R (source μ (𝟙 (nilA))),
    zero_forget R μ _⟩

end Masullo.Complete.EInfinity.OperatorEmpty
