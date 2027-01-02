module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Pair

/-!
# Associating the external product

The two bracketings of a triple of arrows agree up to the associators.
-/

public section
noncomputable section

universe u v u' v' w w'

namespace Masullo.Complete.EInfinity.OperatorLax

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {I : Type w} {J : Type w'}

variable (F : C ⥤ D) [F.LaxMonoidal]
variable {X Y Z : C} {U V W : D}

theorem associate (a : U ⟶ F.obj X) (b : V ⟶ F.obj Y) (c : W ⟶ F.obj Z) :
    pair F a (pair F b c) ≫ F.map (α_ X Y Z).inv =
      (α_ U V W).inv ≫ pair F (pair F a b) c := by
  have h := associativity_inv F X Y Z
  rw [← id_tensorHom, ← tensorHom_id] at h
  have e := congrArg ((a ⊗ₘ (b ⊗ₘ c)) ≫ ·) h
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
    ← Category.assoc (a ⊗ₘ (b ⊗ₘ c)), associator_inv_naturality, Category.assoc,
    ← Category.assoc ((a ⊗ₘ b) ⊗ₘ c), tensorHom_comp_tensorHom, Category.comp_id] at e
  simp only [pair,Category.assoc]
  exact e

theorem associate_hom (a : U ⟶ F.obj X) (b : V ⟶ F.obj Y) (c : W ⟶ F.obj Z) :
    pair F (pair F a b) c ≫ F.map (α_ X Y Z).hom =
      (α_ U V W).hom ≫ pair F a (pair F b c) := by
  rw [← Iso.inv_comp_eq,← Category.assoc,← associate,Category.assoc,← F.map_comp,
    Iso.inv_hom_id,F.map_id,Category.comp_id]

end Masullo.Complete.EInfinity.OperatorLax
