module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexEquivalence
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsAlgebras

/-!
# Limits with specified vertex and base diagram

Paper: Complete I.2.1.2.1, pp. 55–56. The comparison of the bar algebras specifies
the vertex, even when the diagram is changed by an equivalence.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.SectionLimit.Reindex

open CategoryTheory SSet Simplicial MonoidalClosed Opposite
open scoped Simplicial

universe u
variable {K L X Y : SSet.{u}}


open HomotopyCategory AlgebraTotalization

variable [Quasicategory Y]

theorem limit_vertex {q : K ⟶ Y} {c : join Δ[0] K ⟶ Y}
    (hc : IsLimitCone c) (h : join.inr _ _ ≫ c = q)
    (x : Y _⦋0⦌) (hx : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk (apex c))) :
    ∃ d : join Δ[0] K ⟶ Y, join.inr _ _ ≫ d = q ∧ apex d = x ∧ IsLimitCone d := by
  obtain ⟨v, hv, he⟩ := (isLimitCone_iff_exists h).mp hc
  have h₀ : (slice.π q).app _ v = apex c := by rw [slice.π_app, he, apex]
  rw [← h₀] at hx
  obtain ⟨e, hi⟩ := nonempty_iso_mk_iff.mp hx
  have := (rightFibration_iff_hasLiftingProperty (slice.π q)).mp inferInstance (1 : Fin 2) (by decide)
  obtain ⟨g, hg, hq⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ (slice.π q) v e.edge e.tgt_eq
  let w := (slice q).δ 1 g
  let b : Edge w v := Edge.mk g rfl hg
  have heq : (b.map (slice.π q)).edge = e.edge := hq
  have hb : b.IsEquivalence :=
    (Edge.isEquivalence_map_iff_of_rightFibration (slice.π q) _).mp
      ((Edge.isEquivalence_iff_of_edge_eq heq).mpr hi)
  have hw : slice.IsLimit q w := (slice.isLimit_iff _).mpr
    (isTerminalVertex_of_isEquivalence b hb ((slice.isLimit_iff _).mp hv))
  refine ⟨(slice.objEquiv w).val, (slice.objEquiv w).property, ?_,
    (isLimitCone_objEquiv w).mpr hw⟩
  rw [apex, ← slice.π_app, ← (b.map (slice.π q)).src_eq, heq, e.src_eq]

theorem limit_with_base {q : K ⟶ Y} {c : join Δ[0] K ⟶ Y}
    (hc : IsLimitCone c) (h : Alike (join.inr _ _ ≫ c) q)
    (x : Y _⦋0⦌) (hx : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk (apex c))) :
    ∃ d : join Δ[0] K ⟶ Y, join.inr _ _ ≫ d = q ∧ apex d = x ∧ IsLimitCone d := by
  obtain ⟨t, ht⟩ := h.exists_comparison
  obtain ⟨e, he, s, hl, hu, -⟩ := ht.exists_isLimitCone hc
  apply limit_vertex hl he
  have hm : IsIso (s (joinApex K)) := hu.isIso _
  rw [apex, SSet.yonedaEquiv_comp] at hx ⊢
  exact ⟨hx.some ≪≫ @asIso _ _ _ _ _ hm⟩

end Masullo.Complete.EInfinity.SectionLimit.Reindex
