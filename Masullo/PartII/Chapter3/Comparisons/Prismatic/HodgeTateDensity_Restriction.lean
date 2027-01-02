module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDensity_Universal
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Extending the chart isomorphism to the full site

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Test the two inverse equations on induced charts. This needs cover density and local fullness, with no topology or sheafification on the category of indices.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  {K : GrothendieckTopology D} {P : Dᵒᵖ ⥤ A} {S T : Sheaf K A}

variable (G : C ⥤ D) [G.IsCoverDense K] [G.IsLocallyFull K]

/-- A restricted isomorphism with a presheaf determines a unique
isomorphism with its sheafification. The equation specifies its map
on the sections of every induced chart. -/
theorem dense_classes [HasWeakSheafify K A] (v : P ⟶ T.obj)
    (hv : IsIso (((sheafificationAdjunction K A).homEquiv _ _).symm v))
    (e : G.op ⋙ S.obj ≅ G.op ⋙ P) :
    ∃! z : S ≅ T, Functor.whiskerLeft G.op z.hom.hom =
      e.hom ≫ Functor.whiskerLeft G.op v := by
  let R := (Functor.whiskeringLeft _ _ A).obj G.op
  have hr (Z : Dᵒᵖ ⥤ A) (Y : Sheaf K A) :
      Function.Bijective (R.map : (Z ⟶ Y.obj) → _) :=
    G.whiskerLeft_obj_map_bijective_of_isCoverDense (K := K) Z _ Y.property
  obtain ⟨f, hf⟩ := (hr S.obj T).surjective (e.hom ≫ R.map v)
  obtain ⟨g, hg⟩ := (hr P S).surjective e.inv
  obtain ⟨w,hw⟩ := (classes_universal v hv S).surjective g
  change v ≫ w.hom = g at hw
  have h₁ : f ≫ w.hom = 𝟙 _ := by
    apply (hr _ S).injective
    rw [R.map_comp, hf, Category.assoc, ← R.map_comp, hw, hg, e.hom_inv_id, R.map_id]
    rfl
  let a : S ⟶ T := ⟨f⟩
  have h₂ : w ≫ a = 𝟙 _ := by
    apply (classes_universal v hv T).injective
    change v ≫ w.hom ≫ f = v ≫ 𝟙 _
    rw [← Category.assoc, hw, Category.comp_id]
    apply (hr P T).injective
    rw [R.map_comp, hf, hg, e.inv_hom_id_assoc]
  let z : S ≅ T := ⟨a, w, Sheaf.hom_ext h₁, h₂⟩
  refine ⟨z, hf, ?_⟩
  intro z' hz
  apply Iso.ext
  apply Sheaf.hom_ext
  exact (hr S.obj T).injective (hz.trans hf.symm)

end Masullo.ADIV.PrimeComparison.HodgeTateChart
