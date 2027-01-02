module

public import Mathlib.CategoryTheory.Functor.Basic

/-!
# Pasting the integral and localized comparisons

Paper: Complete I.3.5.3.1, p. 102. The common map to the labelled
tower can be computed either before or after change of scalars.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open CategoryTheory

theorem paste {C D T : Type*} [Category* C] [Category* D] [Category* T]
    (H : C ⥤ D) (I : D ⥤ T) {A B K W F : C} {X Y M J : D}
    (j : A ⟶ B) (k : K ⟶ B) (w : B ⟶ W) (z : F ⟶ W)
    (a : X ⟶ Y) (b : Y ⟶ H.obj A) (u : H.obj A ⟶ M) (d : M ⟶ J)
    (r : I.obj J ⟶ I.obj (H.obj K)) (s : X ⟶ H.obj F)
    (hj : I.map (u ≫ d) ≫ r ≫ (H ⋙ I).map k = (H ⋙ I).map j)
    (hs : a ≫ b ≫ H.map (j ≫ w) = s ≫ H.map z) :
    (I.map ((a ≫ b ≫ u) ≫ d) ≫ r) ≫ (H ⋙ I).map (k ≫ w) =
      I.map s ≫ (H ⋙ I).map z := by
  simp only [Category.assoc]
  rw [I.map_comp a, I.map_comp b, Category.assoc, Category.assoc, (H ⋙ I).map_comp,
    ← Category.assoc r, ← Category.assoc _ (r ≫ _), hj, ← (H ⋙ I).map_comp]
  simp only [Functor.comp_map, ← I.map_comp, hs]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
