module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Compose

/-!
# Transport of morphisms between diagrams

Paper: Complete I.3.5.5.1, pp. 107–108. Write both functorial actions on arrows of the homotopy category with the prescribed endpoints.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


variable {x y z : X _⦋0⦌} {a b c : Y _⦋0⦌}

def moveArrow (u : X ⟶ Y) (ha : u.app _ x = a) (hb : u.app _ y = b)
    (f : hm x ⟶ hm y) : hm a ⟶ hm b :=
  eqToHom (congrArg HomotopyCategory.mk ha).symm ≫
    (mapHomotopyCategory u).map f ≫ eqToHom (congrArg HomotopyCategory.mk hb)

lemma moveArrow_edge (u : X ⟶ Y) (ha : u.app _ x = a) (hb : u.app _ y = b)
    (f : Edge x y) (g : Edge a b) (h : g.edge = u.app _ f.edge) :
    moveArrow u ha hb (homMk f) = homMk g := by
  subst a b
  have hg : g = f.map u := Edge.ext h
  erw [hg, moveArrow, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    mapHomotopyCategory_map_homMk]

lemma moveArrow_id (u : X ⟶ Y) (ha : u.app _ x = a) :
    moveArrow u ha ha (𝟙 (hm x)) = 𝟙 (hm a) := by
  subst a
  erw [moveArrow, eqToHom_refl, Category.id_comp, Category.comp_id,
    CategoryTheory.Functor.map_id]
  rfl

lemma moveArrow_comp (u : X ⟶ Y) (ha : u.app _ x = a) (hb : u.app _ y = b)
    (hc : u.app _ z = c) (f : hm x ⟶ hm y) (g : hm y ⟶ hm z) :
    moveArrow u ha hc (f ≫ g) = moveArrow u ha hb f ≫ moveArrow u hb hc g := by
  subst a b c
  unfold moveArrow
  erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id,
    CategoryTheory.Functor.map_comp]
  rfl

theorem moveArrow_natural [X.Quasicategory] [Y.Quasicategory] {Z : SSet.{1}}
    {z₀ z₁ : Z _⦋0⦌} (w : X ⊗ Y ⟶ Z)
    (u v : X ⟶ Z) (r s : Y ⟶ Z)
    (hu : ∀ e : X _⦋1⦌, u.app _ e = w.app _ (e, (Edge.id a).edge))
    (hv : ∀ e : X _⦋1⦌, v.app _ e = w.app _ (e, (Edge.id b).edge))
    (hr : ∀ e : Y _⦋1⦌, r.app _ e = w.app _ ((Edge.id x).edge, e))
    (hs : ∀ e : Y _⦋1⦌, s.app _ e = w.app _ ((Edge.id y).edge, e))
    {z₂ z₃ : Z _⦋0⦌}
    (u₀ : u.app _ x = z₀) (u₁ : u.app _ y = z₁)
    (v₀ : v.app _ x = z₂) (v₁ : v.app _ y = z₃)
    (r₀ : r.app _ a = z₀) (r₁ : r.app _ b = z₂)
    (s₀ : s.app _ a = z₁) (s₁ : s.app _ b = z₃)
    (f : hm x ⟶ hm y) (g : hm a ⟶ hm b) :
    moveArrow u u₀ u₁ f ≫ moveArrow s s₀ s₁ g =
      moveArrow r r₀ r₁ g ≫ moveArrow v v₀ v₁ f := by
  obtain ⟨f, rfl⟩ := homMk_surjective f
  obtain ⟨g, rfl⟩ := homMk_surjective g
  rw [moveArrow_edge u _ _ _ ((f.map u).ofEq u₀ u₁) rfl,
    moveArrow_edge s _ _ _ ((g.map s).ofEq s₀ s₁) rfl,
    moveArrow_edge r _ _ _ ((g.map r).ofEq r₀ r₁) rfl,
    moveArrow_edge v _ _ _ ((f.map v).ofEq v₀ v₁) rfl]
  exact square_of_edges w f g _ _ _ _ (hu _) (hv _) (hr _) (hs _)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
