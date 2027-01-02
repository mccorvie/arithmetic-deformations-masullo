module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_RelativeMate
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_StepsFormula
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Relative

/-!
# The marked semilinear comparison for cosimplicial algebras
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory SSet SSet.HomotopyCategory
open Masullo.ADII.Higher Masullo.ADII.Scholze RelativeTotal RelativeAlgebra
open Masullo.ADIV.PrimeComparison OperatorSingleton
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Δ" => SimplexCategory
local notation "Alt" T:max => (affineCochains T ⋙
  ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat T : Type 1) ⋙ Q)
local notation "ResN" t:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras t)
local notation "Rel" T:max => RelativeAlgebra.functor T
local notation "Res" t:max => ModuleCat.restrictScalars t

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]
local notation "ev" T:max => ChainAlgebra.evaluation T
local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
variable (φ : R →+* S) (A : J ⥤ Δ ⥤ CommAlgCat.{0} R)


/-- One marking works for all targets, and the resulting algebra arrow
transposes to the prescribed map of alternating complexes. -/
theorem marked_relative : MarkedRelative φ A := by
  refine ⟨relativeMark φ A, ?_⟩
  intro B u
  obtain ⟨t, ht⟩ := relative φ u
  exact ⟨t.algebra, fun j => relative_mate φ A (steps_formula S) u t j (ht j)⟩

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
