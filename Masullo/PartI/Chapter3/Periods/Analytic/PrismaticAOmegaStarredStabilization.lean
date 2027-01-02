module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Stabilization
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrame
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Global regular equations for a stabilized very small chart

Paper: Complete, I.3.5.3.1, p. 102. The very small algebra is
standard smooth by its given étale chart. Keep the chosen frame labels,
adding only constant labels, to obtain a regular period presentation.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame

open CategoryTheory Masullo.ADII Masullo.ADII.Affine MvPolynomial
open Masullo.ADII.Scholze.ToricNerve
open scoped TensorProduct

variable {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "S" => Polynomial ℤ
local notation "r" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "R" => S ⊗[ℤ] E.obj

include F in
theorem chart_standard : Algebra.IsStandardSmooth ℤ E.obj := by
  let P := MvPolynomial (Fin F.d) ℤ
  have hx : F.x.IsStandardSmooth := by
    letI : Algebra P E.obj := F.x.toAlgebra
    have : Algebra.Etale P E.obj := F.etale
    have := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp this
    exact Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 0
  apply RingHom.isStandardSmooth_algebraMap.mp
  rw [RingHom.ext_int (algebraMap ℤ E.obj) (F.x.comp (algebraMap ℤ P))]
  exact hx.comp (RingHom.isStandardSmooth_algebraMap.mpr inferInstance)


/-- After adding finitely many labels equal to one, the original
labelled presentation admits relatively regular global equations. -/
theorem exists_stabilized :
    ∃ (e : ℕ) (T : ToricPresentation ((r)+e) R), Nonempty (Equations T) ∧
      (∀ i : Fin (r), T.ε (X (Fin.castAdd e i)) = (presentation F).ε (X i)) ∧
      (∀ j : Fin e, T.ε (X (Fin.natAdd (r) j)) = 1) := by
  have : Algebra.IsStandardSmooth ℤ E.obj := chart_standard F
  have hs : Algebra.IsStandardSmooth S R := inferInstance
  obtain ⟨e, U, ⟨q⟩⟩ := regularPresentation_of_standardSmooth R hs
  exact ⟨e, Stabilization.pad (presentation F) q⟩

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
