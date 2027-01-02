module

public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Functions on the image of an affine open immersion

Track both the action of the affine base and restriction of functions.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u
variable {A B C : CommRingCat.{u}} {X : Scheme.{u}}
  {W V : X.Opens} (v : Spec B ⟶ X) [IsOpenImmersion v]

theorem top_le (hv : Set.range v = W) : ⊤ ≤ v ⁻¹ᵁ W := fun x _ ↦
  show v x ∈ (W : Set X) from hv ▸ Set.mem_range_self x

theorem app_invertible (hv : Set.range v = W) : IsIso (v.appLE W ⊤ (top_le v hv)) := by
  have e : v ''ᵁ ⊤ = W := v.image_top_eq_opensRange.trans (SetLike.ext' hv)
  subst W
  rw [← v.appIso_hom']
  infer_instance

/-- Evaluation of functions on an affine open chart. -/
@[expose] def functionsIso (hv : Set.range v = W) : Γ(X, W) ≅ B :=
  @asIso _ _ _ _ _ (app_invertible v hv) ≪≫ Scheme.ΓSpecIso B

section

private theorem appTop_eq {Y Z : Scheme.{u}} (p : Y ⟶ Z) :
    p.appLE ⊤ ⊤ le_top = p.appTop :=
  Scheme.Hom.appLE_eq_app p

end

/-- Functions respect the structural action of the base. -/
theorem functions_base (hv : Set.range v = W) (q : X ⟶ Spec A) (b : A ⟶ B) (h : v ≫ q = Spec.map b) :
    b ≫ (functionsIso v hv).inv =
      (Scheme.ΓSpecIso A).inv ≫ q.appLE ⊤ W le_top := by
  rw [← cancel_mono (functionsIso v hv).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  change _ = _ ≫ _ ≫ v.appLE W ⊤ (top_le v hv) ≫ (Scheme.ΓSpecIso B).hom
  erw [← Category.assoc (q.appLE _ _ _), Scheme.Hom.appLE_comp_appLE,
    appTop_eq, h, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- A chart morphism over the same space acts by restriction of functions. -/
theorem functions_restrict (hv : Set.range v = W) (w : Spec C ⟶ X) [IsOpenImmersion w] (hw : Set.range w = V)
    (b : B ⟶ C) (h : Spec.map b ≫ v = w) (e : V ≤ W) :
    (functionsIso v hv).inv ≫ X.presheaf.map (homOfLE e).op = b ≫ (functionsIso w hw).inv := by
  rw [← cancel_mono (functionsIso w hw).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_comp_eq]
  change _ ≫ w.appLE V ⊤ (top_le w hw) ≫ (Scheme.ΓSpecIso C).hom =
      (v.appLE W ⊤ (top_le v hv) ≫ (Scheme.ΓSpecIso B).hom) ≫ b
  rw [← Category.assoc, Scheme.Hom.map_appLE, Category.assoc, ← Scheme.ΓSpecIso_naturality,
    ← appTop_eq, ← Category.assoc]
  subst w
  erw [Scheme.Hom.appLE_comp_appLE (Spec.map b) v]

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
