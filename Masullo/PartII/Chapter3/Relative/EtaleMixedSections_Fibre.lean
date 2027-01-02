module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Labels
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Diagrams

/-!
# Label enlargement on ordinary forms
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open AlgebraicGeometry CategoryTheory Limits
open Masullo.PartII.Chapter2 (Chart chartScalars)
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
  {M L T : MixedChart g f}

open SmoothLift FullComparison

/-- The fibre component of the map adjoining the base generators. -/
@[expose] def addLabels (M : MixedChart g f) :
    M.fibre ⟶ (enlarged M).fibre :=
  ⟨𝟙 _, fun _ h ↦ (mem_labels _).mpr (.inl h)⟩

variable [Smooth g] [Smooth f] (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+)
    (s : ChartSection M.base a.len n)

/-- Ordinary forms depend on the affine chart, independently of the generators adjoined. -/
theorem forms_add :
    IsIso ((ordinary f M.base a n s).map (addLabels M)) := by
  have h : (ordinary f M.base a n s).map (addLabels M) =
      𝟙 ((ordinary f M.base a n s).obj M.fibre) := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (AmbientChange.fibreMap_apply f M.base a n s (addLabels M) x).trans
      (AmbientChange.ordinaryMap_id (M := M) a s x)
  rw [h]
  exact (inferInstance : IsIso (𝟙 ((ordinary f M.base a n s).obj M.fibre)))

end Masullo.PartII.Chapter3.EtaleMixed.Sections
