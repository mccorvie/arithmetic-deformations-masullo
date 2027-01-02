module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Fold
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Contraction

/-!
# Contracting the base simplex after adjoining the labels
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

variable (M) (b : SimplexCategory)

local notation "W" => enlarged M
local notation "absF" => Functor.obj (baseFrame (fibreStructure f M.base)) (MixedChart.fibre (enlarged M), b)
local notation "mix(" n ")" => MixedChart.frame (enlarged M) n (SimplexCategory.len b)

open SimplexCategory AlgebraicTopology

theorem insert_face :
    insert M b 0 ≫ (row M b).map (δ (0 : Fin 2)) =
      insert M b 0 ≫ (row M b).map (δ (1 : Fin 2)) :=
  Frame.hom_ext rfl

theorem insert_retract : insert M b 0 ≫ retract M b = 𝟙 _ :=
  Frame.hom_ext rfl

theorem first_face (n : ℕ) :
    (row M b).map (δ (0 : Fin (n+2))) ≫ collapse M b n = 𝟙 _ := by
  apply Frame.hom_ext
  funext x
  rcases x with (⟨i,v⟩|j) <;> rfl

theorem last_face :
    (row M b).map (δ (1 : Fin 2)) ≫ collapse M b 0 =
      retract M b ≫ insert M b 0 := by
  apply Frame.hom_ext
  funext x
  rcases x with (⟨i,v⟩|j)
  · change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · rfl

theorem other_face (n : ℕ) (i : Fin (n+2)) :
    (row M b).map (δ i.succ) ≫ collapse M b (n+1) =
      collapse M b n ≫ (row M b).map (δ i) := by
  apply Frame.hom_ext
  funext x
  rcases x with (⟨j,v⟩|k)
  · change lower M b (n+1) (Sum.inl (i.succ.succAbove j, v)) = _
    cases j using Fin.cases with
    | zero => erw [Fin.succ_succAbove_zero]; rfl
    | succ j => erw [Fin.succ_succAbove_succ]; rfl
  · rfl

/-- Paper: Complete II.3.5.2.3, p. 191. At fixed b the augmentation
on the enlarged charts is a quasi-isomorphism for every functor of
frames, in particular for the completed rings viewed as modules. -/
theorem insert_quasiIso {V : Type*} [Category* V] [Abelian V] (F : Frame G ⥤ V) :
    ∃ t : (CochainComplex.single₀ V).obj (F.obj absF) ⟶
        (alternatingCofaceMapComplex V).obj (row M b ⋙ F),
      QuasiIso t ∧ t.f 0 = F.map (insert M b 0) := by
  apply split_quasi (row M b ⋙ F) _ (F.map (insert M b 0)) (F.map (retract M b))
    (fun n ↦ F.map (collapse M b n))
  · exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (insert_face M b)).trans (F.map_comp _ _))
  · exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (insert_retract M b)).trans (F.map_id _))
  · intro n
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (first_face M b n)).trans (F.map_id _))
  · exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (last_face M b)).trans (F.map_comp _ _))
  · intro n i
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (other_face M b n i)).trans (F.map_comp _ _))

end Masullo.PartII.Chapter3.EtaleMixed.Sections
