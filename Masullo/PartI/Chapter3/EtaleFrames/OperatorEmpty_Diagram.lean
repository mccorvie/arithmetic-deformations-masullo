module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Verticals

/-!
# The integral edge for any system of allowed evaluations

Paper: Complete I.3.5.3.1, pp. 102–103. An edge on the full marked category, including empty charts, is
constructed by dividing the target before localization.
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

open AlgebraRoof SSet SSet.HomotopyCategory
open scoped Simplicial

variable {C : Type 1} [SmallCategory C] (F : C ⥤ (allowed μ).FullSubcategory)
local notation "Us" => F ⋙ sources μ
local notation "Ut" => F ⋙ targets μ
local notation "v" => Functor.whiskerLeft F (universal μ)
local notation "q" => fun X => ready μ (F.obj X)
local notation "p" => fun X => positive μ (F.obj X)
local notation "w" => fun X => weak μ (F.obj X)

/-- The divided target of the given evaluations. -/
@[expose] def target : C ⥤ ChainAlgebra R :=
  divided μ (B := Ut) (q)

/-- The comparison as a single edge on the entire diagram. -/
@[expose] def edge : Edge (point (Us)) (point (target R μ F)) :=
  divide μ (v) (p) (q) (w)

/-- The singleton test at one chart. -/
@[expose] def works (X : (allowed μ).FullSubcategory) : Prop :=
  QuasiIso ((ev).map (Levels.lift μ X.obj.hom (positive μ X) (ready μ X)))

theorem edge_iff : (edge R μ F).IsEquivalence ↔ ∀ X, works R μ (F.obj X) :=
  divide_equiv μ (v) (p) (q) (w)

theorem empty_works : works R μ (emptyInput R μ) :=
  zero_lift R μ (positive μ (emptyInput R μ)) (ready μ (emptyInput R μ))

theorem extend_iff :
    (edge R μ (extend R μ F)).IsEquivalence ↔ (edge R μ F).IsEquivalence := by
  rw [edge_iff, edge_iff]
  refine ⟨fun h X => h (.of X), fun h X => ?_⟩
  cases X with
  | of x => exact h x
  | star => exact empty_works R μ

end Masullo.Complete.EInfinity.OperatorEmpty
