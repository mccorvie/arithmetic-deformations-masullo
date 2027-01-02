module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Action

/-!
# Combining diagrams over the same base

The two inclusions detect the identity and composition laws of the resulting diagram.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (s : Addition P)

variable {J : Type} [SmallCategory J] {F G : J ⥤ C}

theorem same_map (e : F ⋙ P = G ⋙ P) {i j : J} (a : i ⟶ j) :
    P.map (F.map a) = eqToHom (CategoryTheory.Functor.congr_obj e i) ≫
      P.map (G.map a) ≫ eqToHom (CategoryTheory.Functor.congr_obj e.symm j) :=
  CategoryTheory.Functor.congr_hom e a

/-- Combine two diagrams with identical projections, object by object. -/
@[expose] def together (e : F ⋙ P = G ⋙ P) : J ⥤ C where
  obj i := (s.pair (CategoryTheory.Functor.congr_obj e i)).obj
  map {i j} a := combine P s (CategoryTheory.Functor.congr_obj e i)
    (CategoryTheory.Functor.congr_obj e j) (F.map a) (G.map a) (same_map P e a)
  map_id i := by
    apply (s.pair (CategoryTheory.Functor.congr_obj e i)).joint
    · rw [combine_l,F.map_id,Category.id_comp,Category.comp_id]
    · rw [combine_r,G.map_id,Category.id_comp,Category.comp_id]
  map_comp {i j k} a b := by
    apply (s.pair (CategoryTheory.Functor.congr_obj e i)).joint
    · rw [combine_l,← Category.assoc,combine_l,Category.assoc,combine_l,F.map_comp,
        Category.assoc]
    · rw [combine_r,← Category.assoc,combine_r,Category.assoc,combine_r,G.map_comp,
        Category.assoc]

end Masullo.Complete.EInfinity.OperatorDescent.Union
