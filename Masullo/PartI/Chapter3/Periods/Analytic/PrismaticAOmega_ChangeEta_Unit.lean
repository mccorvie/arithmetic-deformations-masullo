module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Paste

/-!
# Sections and the unit of sheafification

Paper: Complete I.3.5.3.1, p. 102. Apply the mate equation before evaluating at the terminal object.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory
variable {D₁ D₂ P₁ P₂ M : Type*} [Category* D₁] [Category* D₂]
    [Category* P₁] [Category* P₂] [Category* M]
    {F₁ : P₁ ⥤ D₁} {T₁ : D₁ ⥤ P₁} {F₂ : P₂ ⥤ D₂} {T₂ : D₂ ⥤ P₂}
    (j₁ : F₁ ⊣ T₁) (j₂ : F₂ ⊣ T₂)
    {U : D₂ ⥤ D₁} {R : P₂ ⥤ P₁} (a : U ⋙ T₁ ≅ T₂ ⋙ R)
    {E₁ : P₁ ⥤ P₁} {E₂ : P₂ ⥤ P₂} (b : R ⋙ E₁ ≅ E₂ ⋙ R)
    {V : P₁ ⥤ M} {W : P₂ ⥤ M} (p : W ⟶ R ⋙ V)
    {L : M ⥤ M} (d₁ : E₁ ⋙ V ≅ V ⋙ L) (d₂ : E₂ ⋙ W ≅ W ⋙ L)
    {G₁ : D₁ ⥤ M} {G₂ : D₂ ⥤ M}
    (α : G₁ ≅ T₁ ⋙ V) (β : G₂ ≅ T₂ ⋙ W) (c : G₂ ⟶ U ⋙ G₁)

theorem pushAt_unit (X : D₂) :
    j₁.unit.app (E₁.obj (T₁.obj (U.obj X))) ≫ T₁.map (pushAt j₁ j₂ a b X) ≫
        a.hom.app (F₂.obj (E₂.obj (T₂.obj X))) =
      E₁.map (a.hom.app X) ≫ b.hom.app (T₂.obj X) ≫ R.map (j₂.unit.app (E₂.obj (T₂.obj X))) := by
  have hn := j₁.unit.naturality (E₁.map (a.hom.app X) ≫ b.hom.app (T₂.obj X))
  have hu := mate_unit j₁ j₂ a (E₂.obj (T₂.obj X))
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hn hu ⊢
  rw [pushAt, T₁.map_comp, Category.assoc, ← reassoc_of% hn, reassoc_of% hu]
  erw [Iso.inv_hom_id_app, Category.comp_id]

theorem evaluated_inverse (h : ∀ Y, d₂.hom.app Y ≫ L.map (p.app Y) =
      p.app (E₂.obj Y) ≫ V.map (b.inv.app Y) ≫ d₁.hom.app (R.obj Y)) (Y : P₂) :
    d₂.inv.app Y ≫ p.app (E₂.obj Y) =
      L.map (p.app Y) ≫ d₁.inv.app (R.obj Y) ≫ V.map (b.hom.app Y) := by
  erw [← cancel_epi (d₂.hom.app Y), Iso.hom_inv_id_app_assoc, ← Category.assoc (d₂.hom.app Y),
    h Y, Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc, ← V.map_comp,
    b.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
