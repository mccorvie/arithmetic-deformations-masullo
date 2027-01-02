module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Totals
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Constant

/-!
# Recovering the algebra on the base from the constant row

The terminal ordinal contracts the nerve of the cosimplicial indexing
category. The resulting equivalence is a comparison of limiting cones.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher Masullo.Complete.EInfinity CechLimit
open CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
variable {S : Type 1} [SmallCategory S] {W : Type} [Category.{0} W]
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable (A : S ⥤ ChainAlgebra R)
local notation "C" => CategoryTheory.Prod.fst S SimplexCategory ⋙ A
local notation "F" => nerveMap A ≫ OperatorRealization.algebras R

/-- The constant cone at the actual algebra functor. -/
@[expose] def baseCone : Total (C) where
  cone := SSet.const pt(F)
  along := by
    rw [comp_const, const_ihomObj₀Equiv_symm]
    rfl
  limits s := by
    have := (D₀).property
    have ht : Limits.IsTerminal (ULift.up.{1} (⦋0⦌ : SimplexCategory)) :=
      Limits.IsTerminal.ofUniqueHom (fun X => SimplexCategory.isTerminalZero.from X.down)
        fun _ _ => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [const_comp]
    exact isLimitCone_const_of_isTerminal.{1, 0} ht _

theorem baseCone_functor : (baseCone A).functor = F := by
  rw [Total.functor, baseCone, apex, comp_const, yonedaEquiv_const, Equiv.apply_symm_apply]

theorem base_equivalence (T : Total (C)) :
    Alike (F) T.functor := by
  have := (D₀).property
  obtain ⟨e, he, -⟩ := same_total (baseCone A) T
  rw [← baseCone_functor]
  exact alike_iff_exists.mpr ⟨e, he⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
