module

public import Mathlib.CategoryTheory.NatIso

/-!
# Transport of a strict calculation between two derived functors

Paper: Complete, I.3.5.3.1, p. 102. These identities keep track of
the canonical isomorphisms used when passing the pair calculation
through the derived functors for localization and universe change.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

theorem strict_transport (Q : C ⥤ D) (L : D ⥤ E) (P : C ⥤ E) (a : Q ⋙ L ≅ P)
    {X Y Z : C} {B : D} (m : B ≅ Q.obj Y) (f : X ⟶ Y) (g : X ⟶ Z)
    (l : P.obj Y ⟶ P.obj Z) (d : L.obj B ⟶ L.obj (Q.obj Z))
    (he : P.map f ≫ l = P.map g) (hd : d = L.map m.hom ≫ a.hom.app Y ≫ l ≫ a.inv.app Z) :
    L.map (Q.map f) ≫ L.map m.inv ≫ d = L.map (Q.map g) := by
  have hn {V W : C} (k : V ⟶ W) :
      L.map (Q.map k) ≫ a.hom.app W = a.hom.app V ≫ P.map k := a.hom.naturality k
  rw [hd, ← Category.assoc (L.map m.inv), ← L.map_comp, m.inv_hom_id, L.map_id,
    Category.id_comp, ← Category.assoc, hn f, Category.assoc, ← Category.assoc (P.map f),
    he, ← Category.assoc, ← hn g, Category.assoc, a.hom_inv_id_app]
  exact Category.comp_id _

theorem pair_transport (H : D ⥤ D) (L : D ⥤ E) (h : H ⋙ L ≅ L)
    {A A' B B' C₀ C₁ C' T : D} (a : A ≅ A') (b : B ≅ B') (c : C₁ ≅ C')
    (m : H.obj B' ≅ T) (u : A ⟶ C₀) (d : C₀ ⟶ C₁) (k : C' ⟶ T)
    (f : A' ⟶ T) (g₀ : A ⟶ B) (g : A' ⟶ B')
    (hu : u ≫ d ≫ c.hom ≫ k = a.hom ≫ f)
    (hg : g₀ ≫ b.hom = a.hom ≫ g)
    (he : L.map f ≫ L.map m.inv ≫ h.hom.app B' = L.map g) :
    L.map u ≫ L.map (d ≫ c.hom ≫ k ≫ m.inv ≫ H.map b.inv) ≫ h.hom.app B =
      L.map g₀ := by
  have hn : L.map (H.map b.inv) ≫ h.hom.app B = h.hom.app B' ≫ L.map b.inv :=
    h.hom.naturality _
  have hu' : u ≫ d ≫ c.hom ≫ k ≫ m.inv ≫ H.map b.inv =
      (a.hom ≫ f) ≫ m.inv ≫ H.map b.inv := by rw [← hu]; simp only [Category.assoc]
  rw [← Category.assoc, ← L.map_comp, hu', L.map_comp, L.map_comp, L.map_comp,
    Category.assoc, Category.assoc, Category.assoc, hn, ← Category.assoc _ _ (L.map b.inv),
    ← Category.assoc _ _ (L.map b.inv), he, ← Category.assoc,
    ← L.map_comp, ← hg, L.map_comp, Category.assoc, ← L.map_comp b.hom, b.hom_inv_id,
    L.map_id, Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
