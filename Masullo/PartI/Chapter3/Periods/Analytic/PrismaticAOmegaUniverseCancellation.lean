module

public import Mathlib.CategoryTheory.NatIso

/-!
# Cancelling a change of coefficient category

Paper: Complete, I.3.5.3.1, p. 102. When décalage is transported
between coefficient categories, the two scalar changes cancel under
the very same natural isomorphism used to remove décalage.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open CategoryTheory

variable {C D E G : Type*} [Category* C] [Category* D] [Category* E] [Category* G]
    (U : C ⥤ D) (M : D ⥤ E) (N : E ⥤ D) (R : C ⥤ E)
    (e : U ⋙ M ≅ R) (c : M ⋙ N ≅ 𝟭 D)

/-- Compare the two ways of changing coefficients. -/
def lower (X : C) : N.obj (R.obj X) ≅ U.obj X :=
  N.mapIso (e.app X).symm ≪≫ c.app (U.obj X)

theorem lower_natural {X Y : C} (g : X ⟶ Y) :
    N.map (R.map g) ≫ (lower U M N R e c Y).hom =
      (lower U M N R e c X).hom ≫ U.map g := by
  have he : R.map g ≫ e.inv.app Y = e.inv.app X ≫ M.map (U.map g) := e.inv.naturality g
  have hc : N.map (M.map (U.map g)) ≫ c.hom.app (U.obj Y) =
      c.hom.app (U.obj X) ≫ U.map g := c.hom.naturality (U.map g)
  change N.map (R.map g) ≫ N.map (e.inv.app Y) ≫ c.hom.app (U.obj Y) =
    (N.map (e.inv.app X) ≫ c.hom.app (U.obj X)) ≫ U.map g
  rw [← Category.assoc, ← N.map_comp, he, N.map_comp, Category.assoc, hc, Category.assoc]

variable (H : D ⥤ D) (L : D ⥤ G)

private theorem reduce {X Y : C} (f : U.obj Y ⟶ H.obj (U.obj X)) :
    N.map (e.inv.app Y ≫ M.map f ≫ M.map (H.map (c.inv.app (U.obj X))) ≫
      M.map (H.map (N.map (e.hom.app X)))) ≫ c.hom.app (H.obj (N.obj (R.obj X))) =
    (lower U M N R e c Y).hom ≫ f ≫ H.map (lower U M N R e c X).inv := by
  let g := f ≫ H.map (c.inv.app (U.obj X)) ≫ H.map (N.map (e.hom.app X))
  have hc : N.map (M.map g) ≫ c.hom.app _ = c.hom.app _ ≫ g := c.hom.naturality g
  rw [← M.map_comp, ← M.map_comp, N.map_comp, Category.assoc, hc]
  change _ ≫ _ ≫ g = (N.map (e.inv.app Y) ≫ c.hom.app (U.obj Y)) ≫
    f ≫ H.map (c.inv.app (U.obj X) ≫ N.map (e.hom.app X))
  rw [H.map_comp, Category.assoc]

theorem remove (h : H ⋙ L ≅ L) {X Y : C} (f : U.obj Y ⟶ H.obj (U.obj X)) :
    L.map (N.map (e.inv.app Y ≫ M.map f ≫ M.map (H.map (c.inv.app (U.obj X))) ≫
        M.map (H.map (N.map (e.hom.app X))))) ≫
      L.map (c.hom.app (H.obj (N.obj (R.obj X)))) ≫ h.hom.app (N.obj (R.obj X)) ≫
        L.map (lower U M N R e c X).hom =
      L.map (lower U M N R e c Y).hom ≫ L.map f ≫ h.hom.app (U.obj X) := by
  have hh : L.map (H.map (lower U M N R e c X).inv) ≫ h.hom.app (N.obj (R.obj X)) =
      h.hom.app (U.obj X) ≫ L.map (lower U M N R e c X).inv := h.hom.naturality _
  rw [← Category.assoc, ← L.map_comp, reduce U M N R e c H f, L.map_comp, L.map_comp,
    Category.assoc, Category.assoc, ← Category.assoc (L.map (H.map _)), hh, Category.assoc,
    ← L.map_comp, Iso.inv_hom_id, L.map_id, Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
