module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Unit

/-!
# Evaluating the change of coefficients

Paper: Complete I.3.5.3.1, p. 102. Compare the two paths after projection to the terminal object, using the naturality of the unit and the mate.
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

theorem evaluated_push (h : ∀ Y, d₂.hom.app Y ≫ L.map (p.app Y) =
      p.app (E₂.obj Y) ≫ V.map (b.inv.app Y) ≫ d₁.hom.app (R.obj Y))
    (k : ∀ X, c.app X ≫ α.hom.app (U.obj X) ≫ V.map (a.hom.app X) =
      β.hom.app X ≫ p.app (T₂.obj X)) (X : D₂) :
    L.map (c.app X) ≫ L.map (α.hom.app (U.obj X)) ≫ d₁.inv.app (T₁.obj (U.obj X)) ≫
        V.map (j₁.unit.app (E₁.obj (T₁.obj (U.obj X)))) ≫
        V.map (T₁.map (pushAt j₁ j₂ a b X)) ≫ V.map (a.hom.app (F₂.obj (E₂.obj (T₂.obj X)))) =
      L.map (β.hom.app X) ≫ d₂.inv.app (T₂.obj X) ≫
        W.map (j₂.unit.app (E₂.obj (T₂.obj X))) ≫ p.app (T₂.obj (F₂.obj (E₂.obj (T₂.obj X)))) := by
  have hn := p.naturality (j₂.unit.app (E₂.obj (T₂.obj X)))
  have ha := d₁.inv.naturality (a.hom.app X)
  have hh := evaluated_inverse b p d₁ d₂ h (T₂.obj X)
  have hk := pushAt_unit j₁ j₂ a b X
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hn ha hh ⊢
  rw [← V.map_comp, ← V.map_comp, hk, V.map_comp, V.map_comp, ← reassoc_of% ha,
    ← L.map_comp_assoc, ← L.map_comp_assoc, Category.assoc (c.app X), k, L.map_comp, Category.assoc,
    hn, reassoc_of% hh]

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
