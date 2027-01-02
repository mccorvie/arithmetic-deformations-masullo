module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Association

/-!
# Pairing with the empty product

Both unitors agree with the external product using the specified unit map.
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

theorem left_empty (a : U ⟶ F.obj X) :
    a ≫ F.map (λ_ X).inv = (λ_ U).inv ≫ pair F (ε F) a := by
  rw [← left_unitality_inv, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    ← id_tensorHom,← tensorHom_id,← Category.assoc _ _ (μ _ _ _),
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rfl

theorem right_empty (X : C) :
    pair F (𝟙 (F.obj X)) (ε F) ≫ F.map (ρ_ X).hom = (ρ_ (F.obj X)).hom := by
  rw [pair,id_tensorHom,Category.assoc,← right_unitality]

end Masullo.Complete.EInfinity.OperatorLax
