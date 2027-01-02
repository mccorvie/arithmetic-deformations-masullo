module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEquivalence_Descent

/-!
# Strings of operators with vertical morphisms

Fix a projection P. The objects are arbitrary strings in its domain. A morphism lies over the identity at each vertex.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

/-- A vertical arrow, allowing propositionally equal endpoint images. -/
@[expose] def OverId {x y : C} (f : x ⟶ y) : Prop :=
  ∃ e : P.obj x = P.obj y, P.map f = eqToHom e

theorem overId_identity (x : C) : OverId P (𝟙 x) := ⟨rfl,P.map_id _⟩

theorem overId_comp {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    (hf : OverId P f) (hg : OverId P g) : OverId P (f ≫ g) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨a,ha⟩ := hg
  exact ⟨e.trans a,by rw [P.map_comp,he,ha,eqToHom_trans]⟩

/-- A composable string in the total category over P. -/
structure Strings (P : C ⥤ D) (n : ℕ) where
  seq : ComposableArrows C n

namespace Strings

variable {P} {n : ℕ}

/-- Natural transformations inducing the identity transformation in the base. -/
@[ext] structure Hom (x y : Strings P n) where
  map : x.seq ⟶ y.seq
  over (j : Fin (n+1)) : OverId P (map.app j)

instance instCategoryStrings : SmallCategory (Strings P n) where
  Hom := Hom
  id x := ⟨𝟙 x.seq,fun _ => overId_identity P _⟩
  comp f g := ⟨f.map ≫ g.map,fun j => overId_comp P (f.over j) (g.over j)⟩
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)

/-- The original string and its maps. -/
@[expose] def forget (P : C ⥤ D) (n : ℕ) : Strings P n ⥤ ComposableArrows C n where
  obj x := x.seq
  map a := a.map

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
