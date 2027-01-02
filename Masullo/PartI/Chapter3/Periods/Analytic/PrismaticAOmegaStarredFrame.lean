module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Frame
public import Masullo.PartI.Chapter1.DoubleComplex.PolynomialBlocks

/-!
# The Taylor presentation for a very small chart

Paper: Complete, I.3.2.4.1, p. 88, and I.3.5.3.1, p. 102.
The first labels are exactly the given coordinates. All other generators
of the frame are included independently, even for repeated units.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame

open CategoryTheory Masullo.ADII Masullo.ADII.Affine MvPolynomial
open scoped TensorProduct

local notation "S" => Polynomial ℤ
variable {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "d" => VerySmallFrame.d F
local notation "m" => Finset.card (VerySmallFrame.units F)
local notation "R" => S ⊗[ℤ] E.obj

/-- Integral generating list before base change and completion. -/
def labels : Fin (d+m) → E.objˣ :=
  Fin.append (fun i => (F.coord_mem i).choose) (fun i => (F.units.equivFin.symm i).val)

theorem labels_left (i : Fin d) : (labels F (Fin.castAdd m i)).val = F.x (X i) := by
  rw [labels, Fin.append_left]
  exact (F.coord_mem i).choose_spec.2

theorem labels_right (i : Fin m) :
    labels F (Fin.natAdd d i) = (F.units.equivFin.symm i).val :=
  Fin.append_right _ _ i

theorem labels_mem (i : Fin (d+m)) : labels F i ∈ F.units := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [labels, Fin.append_left]
    exact (F.coord_mem i).choose_spec.1
  · rw [labels_right]
    exact (F.units.equivFin.symm i).property

theorem labels_surj (x : E.objˣ) (hx : x ∈ F.units) : ∃ i, labels F i = x := by
  refine ⟨Fin.natAdd d (F.units.equivFin ⟨x, hx⟩), ?_⟩
  rw [labels_right, Equiv.symm_apply_apply]

/-- The Taylor presentation has precisely the specified polynomial map. -/
theorem exists_presentation : ∃ U : ToricPresentation (d+m) R,
    ∀ i : Fin (d+m), U.ε (X i) = (1 : S) ⊗ₜ[ℤ] (labels F i).val := by
  let ε : MvPolynomial (Fin (d+m)) S →ₐ[S] R :=
    aeval (fun i => (1 : S) ⊗ₜ[ℤ] (labels F i).val)
  have onto : Function.Surjective ε := by
    unfold ε
    rw [← AlgHom.range_eq_top, aeval_range]
    apply top_unique
    refine (F.scalar_generate S).ge.trans (Algebra.adjoin_mono ?_)
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := labels_surj F u hu
    exact ⟨i, rfl⟩
  have : Algebra.Smooth ℤ E.obj := E.property
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval (by infer_instance) ε onto
  refine ⟨U, fun i => ?_⟩
  rw [hU]
  exact aeval_X _ _

/-- Presentation used before adjoining roots of the completed labels. -/
def presentation : ToricPresentation (d+m) R := (exists_presentation F).choose

theorem presentation_X (i : Fin (d+m)) :
    (presentation F).ε (X i) = (1 : S) ⊗ₜ[ℤ] (labels F i).val :=
  (exists_presentation F).choose_spec i

/-- The given Jackson frame extended along the chosen generating list. -/
@[expose] def framed : FramedPresentation d m R :=
  ⟨JacksonLog.frame F, presentation F, fun i => by
    rw [presentation_X, labels_left, JacksonLog.frame_X]⟩

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
