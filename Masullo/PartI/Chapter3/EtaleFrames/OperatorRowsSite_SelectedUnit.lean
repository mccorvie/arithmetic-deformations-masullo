module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Unit

/-!
# Sheafification after restricting to a diagram of formal opens

Paper: Complete I.3.5.3.1, pp. 102–103. Use the mate for direct image on the sites. Restriction on the indexing diagram can be a non-invertible map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory
open FormalLeg.PushComposition


namespace PointwiseEta

variable {D₁ D₂ P₁ P₂ M : Type*} [Category* D₁] [Category* D₂]
    [Category* P₁] [Category* P₂] [Category* M]
    {F₁ : P₁ ⥤ D₁} {T₁ : D₁ ⥤ P₁} {F₂ : P₂ ⥤ D₂} {T₂ : D₂ ⥤ P₂}
    (j₁ : F₁ ⊣ T₁) (j₂ : F₂ ⊣ T₂)
    {U : D₂ ⥤ D₁} {R : P₂ ⥤ P₁} (a : U ⋙ T₁ ≅ T₂ ⋙ R)
    {E₁ : P₁ ⥤ P₁} {E₂ : P₂ ⥤ P₂} (b : R ⋙ E₁ ≅ E₂ ⋙ R)
    {V : P₁ ⥤ M} {W : P₂ ⥤ M} (p : R ⋙ V ⟶ W)
    {L : M ⥤ M} (d₁ : E₁ ⋙ V ≅ V ⋙ L) (d₂ : E₂ ⋙ W ≅ W ⋙ L)
    {X : D₁} {Y : D₂} (f : X ⟶ U.obj Y)

/-- Pull sections of a sheaf across the pair of sites and the given family of opens. -/
@[expose] def across : V.obj (T₁.obj X) ⟶ W.obj (T₂.obj Y) :=
  V.map (T₁.map f ≫ a.hom.app Y) ≫ p.app (T₂.obj Y)

theorem unit_across :
    j₁.unit.app (E₁.obj (T₁.obj X)) ≫
      T₁.map (F₁.map (E₁.map (T₁.map f)) ≫ pushAt j₁ j₂ a b Y) ≫
      a.hom.app (F₂.obj (E₂.obj (T₂.obj Y))) =
    E₁.map (T₁.map f ≫ a.hom.app Y) ≫ b.hom.app (T₂.obj Y) ≫
      R.map (j₂.unit.app (E₂.obj (T₂.obj Y))) := by
  have hn := j₁.unit.naturality (E₁.map (T₁.map f))
  dsimp only [Functor.comp_map, Functor.id_map] at hn
  rw [T₁.map_comp, Category.assoc, ← reassoc_of% hn, pushAt_unit, E₁.map_comp, Category.assoc]

theorem selected_unit_across
    (h : ∀ Z, d₁.hom.app (R.obj Z) ≫ L.map (p.app Z) =
      V.map (b.hom.app Z) ≫ p.app (E₂.obj Z) ≫ d₂.hom.app Z) :
    L.map (across a p f) ≫ d₂.inv.app (T₂.obj Y) ≫
        W.map (j₂.unit.app (E₂.obj (T₂.obj Y))) =
      d₁.inv.app (T₁.obj X) ≫ V.map (j₁.unit.app (E₁.obj (T₁.obj X))) ≫
        across a p (F₁.map (E₁.map (T₁.map f)) ≫ pushAt j₁ j₂ a b Y) := by
  have hn := p.naturality (j₂.unit.app (E₂.obj (T₂.obj Y)))
  have ha := d₁.hom.naturality (T₁.map f ≫ a.hom.app Y)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hn ha
  rw [← cancel_epi (d₁.hom.app (T₁.obj X)), Iso.hom_inv_id_app_assoc,
    across, across, L.map_comp, Category.assoc, ← reassoc_of% ha,
    reassoc_of% h, Iso.hom_inv_id_app_assoc, ← V.map_comp_assoc (j₁.unit.app _), unit_across,
    V.map_comp, V.map_comp, Category.assoc, Category.assoc, hn]

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
