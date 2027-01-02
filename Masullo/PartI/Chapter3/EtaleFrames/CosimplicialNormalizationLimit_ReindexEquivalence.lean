module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexLimit

/-!
# Equivalent ordinary indexing categories

Paper: Complete I.2.1.2.1, pp. 55–56. Restriction along an ordinary equivalence
preserves the higher limit cone.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.SectionLimit.Reindex

open CategoryTheory SSet Simplicial MonoidalClosed Opposite
open scoped Simplicial

universe u
variable {K L X Y : SSet.{u}}


variable {A B : Type u} [Category.{0} A] [Category.{0} B]

theorem alike_nerve (F G : A ⥤ B) (t : F ≅ G) :
    Alike (nerveMap F) (nerveMap G) := by
  have h := alike_of_transformation t.hom (𝟙 (nerve B)) (fun i => by
    refine (Edge.isEquivalence_iff_of_edge_eq (e' := nerve.edgeMk (t.hom.app i)) ?_).mpr
      ((nerve.isEquivalence_edgeMk_iff _).mpr inferInstance)
    rfl)
  simpa only [Category.comp_id] using h

theorem nerve_limit [Quasicategory Y] (e : A ≌ B) (c : join Δ[0] (nerve B) ⟶ Y)
    (hc : IsLimitCone c) : IsLimitCone (join.map (𝟙 Δ[0]) (nerveMap e.functor) ≫ c) :=
  limit (nerveMap e.functor) (nerveMap e.inverse)
    (alike_nerve _ _ e.unitIso.symm) (alike_nerve _ _ e.counitIso) c hc

end Masullo.Complete.EInfinity.SectionLimit.Reindex
