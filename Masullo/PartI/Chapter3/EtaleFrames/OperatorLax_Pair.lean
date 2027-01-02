module

public import TauCeti.CategoryTheory.CategoryOfOperators.SymmetricMonoidal

/-!
# Combining two arrows into a lax monoidal functor

The output of the two arrows is combined using the given tensorator. No invertibility of the latter is needed.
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

/-- External tensor of two maps into the values of a lax monoidal functor. -/
@[expose] def pair (a : U ⟶ F.obj X) (b : V ⟶ F.obj Y) : U ⊗ V ⟶ F.obj (X ⊗ Y) :=
  (a ⊗ₘ b) ≫ μ F X Y

theorem pair_pre {U' V' : D} (f : U' ⟶ U) (g : V' ⟶ V)
    (a : U ⟶ F.obj X) (b : V ⟶ F.obj Y) :
    (f ⊗ₘ g) ≫ pair F a b = pair F (f ≫ a) (g ≫ b) := by
  rw [pair,← Category.assoc,tensorHom_comp_tensorHom,pair]

theorem pair_post (a : U ⟶ F.obj X) (b : V ⟶ F.obj Y) {X' Y' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    pair F a b ≫ F.map (f ⊗ₘ g) = pair F (a ≫ F.map f) (b ≫ F.map g) := by
  rw [pair,Category.assoc,← μ_natural]
  exact pair_pre F a b _ _

theorem pair_whisker (a : U ⟶ F.obj X) (b : V ⟶ F.obj Y) (f : Y ⟶ Z) :
    pair F a b ≫ F.map (X ◁ f) = pair F a (b ≫ F.map f) := by
  rw [← id_tensorHom,pair_post,F.map_id,Category.comp_id]

theorem whisker_pair {V' : D} (g : V' ⟶ V) (a : U ⟶ F.obj X) (b : V ⟶ F.obj Y) :
    U ◁ g ≫ pair F a b = pair F a (g ≫ b) := by
  rw [← id_tensorHom,pair_pre,Category.id_comp]

end Masullo.Complete.EInfinity.OperatorLax
