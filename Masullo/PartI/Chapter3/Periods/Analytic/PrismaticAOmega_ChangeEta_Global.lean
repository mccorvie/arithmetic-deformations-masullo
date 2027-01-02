module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Paste

/-!
# Comparing global sections under direct image

Paper: Complete I.3.5.3.1, p. 102. The evaluation calculation determines the two paths on sections since the chosen terminal projections are isomorphisms.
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

theorem global_push (h : ∀ Y, d₂.hom.app Y ≫ L.map (p.app Y) =
      p.app (E₂.obj Y) ≫ V.map (b.inv.app Y) ≫ d₁.hom.app (R.obj Y))
    (k : ∀ X, c.app X ≫ α.hom.app (U.obj X) ≫ V.map (a.hom.app X) =
      β.hom.app X ≫ p.app (T₂.obj X)) (X : D₂) :
    L.map (c.app X) ≫
        (L.map (α.hom.app (U.obj X)) ≫ d₁.inv.app (T₁.obj (U.obj X)) ≫
          V.map (j₁.unit.app (E₁.obj (T₁.obj (U.obj X)))) ≫
          α.inv.app (F₁.obj (E₁.obj (T₁.obj (U.obj X))))) ≫ G₁.map (pushAt j₁ j₂ a b X) =
      (L.map (β.hom.app X) ≫ d₂.inv.app (T₂.obj X) ≫
        W.map (j₂.unit.app (E₂.obj (T₂.obj X))) ≫ β.inv.app (F₂.obj (E₂.obj (T₂.obj X)))) ≫
        c.app (F₂.obj (E₂.obj (T₂.obj X))) := by
  let Y := F₂.obj (E₂.obj (T₂.obj X))
  have hn := α.hom.naturality (pushAt j₁ j₂ a b X)
  dsimp only [Functor.comp_map] at hn
  apply (cancel_mono (α.hom.app (U.obj Y))).mp
  apply (cancel_mono (V.map (a.hom.app Y))).mp
  simp only [Category.assoc]
  rw [reassoc_of% hn, Iso.inv_hom_id_app_assoc, k Y, Iso.inv_hom_id_app_assoc]
  exact evaluated_push j₁ j₂ a b p d₁ d₂ α β c h k X

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
