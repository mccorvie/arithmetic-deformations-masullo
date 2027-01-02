module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Cover
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Adjoin

/-!
# The finite diagram of intersections on a scheme
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite AlgebraicGeometry ChartCech

universe u

variable {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)

local notation "Faces" => {I : Finset ι // I.Nonempty}

/-- The diagram of nonempty lists of opens, in restriction order. -/
@[expose] def faces : Faces ⥤ (X.Opens)ᵒᵖ where
  obj I := op (⨅ i ∈ I.val, U i)
  map {I J} t := (homOfLE (show (⨅ i ∈ J.val, U i) ≤ ⨅ i ∈ I.val, U i from
    le_iInf₂ fun i hi ↦ iInf₂_le i ((show I.val ⊆ J.val from t.le) hi))).op

/-- Membership in an intersection. -/
theorem mem_face (I : Faces) (x : X) :
    x ∈ ((faces U).obj I).unop ↔ ∀ i ∈ I.val, x ∈ U i := by
  have e : ((faces U).obj I).unop = ⨅ i : I.val, U i.val := by rw [iInf_subtype]; rfl
  rw [e, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.iInter_subtype]
  simp only [Set.mem_iInter, SetLike.mem_coe]

/-- These opens are closed under intersections by taking the union of labels. -/
theorem faces_intersections : Intersections (faces U) := by
  classical
  intro i j
  let k : Faces := ⟨i.val ∪ j.val, i.property.mono Finset.subset_union_left⟩
  refine ⟨k, Finset.subset_union_left, Finset.subset_union_right, ?_⟩
  intro x hx
  apply (mem_face U k x).mpr
  intro a ha
  rcases Finset.mem_union.mp ha with hi | hj
  · exact (mem_face U i x).mp hx.1 a hi
  · exact (mem_face U j x).mp hx.2 a hj

/-- The singleton labels already cover. -/
theorem faces_cover (hc : (⨆ i, U i) = ⊤) : (⨆ i, ((faces U).obj i).unop) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have hx : x ∈ (⨆ i, U i) := by rw [hc]; exact Set.mem_univ _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨vertex i, (mem_face U _ _).mpr ?_⟩
  intro j hj
  rwa [Finset.mem_singleton.mp hj]

/-- Over an affine base, a separated scheme has affine absolute diagonal. -/
theorem affine_diagonal {A : CommRingCat.{u}} (q : X ⟶ Spec A) [IsSeparated q] :
    IsAffineHom (pullback.diagonal (terminal.from X)) := by
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from q]
    infer_instance
  infer_instance

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
