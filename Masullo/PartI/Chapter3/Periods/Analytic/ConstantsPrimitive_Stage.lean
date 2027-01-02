module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DerivedTower

/-!
# Finite projections of a tower

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The first two stages are the zeroth entries of the first
and second tails. The original tower starts at exponent zero.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow TiltedCech

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    (P : D ⥤ C) {X : ℕᵒᵖ ⥤ C} {Y : ℕᵒᵖ ⥤ D}

local notation "σ" => successor
local notation "K" => Functor.const ℕᵒᵖ


/-- Projection to the zeroth stage as a map to the corresponding
constant tower. -/
@[expose] def start (Z : ℕᵒᵖ ⥤ C) : Z ⟶ (K).obj (Z.obj (op 0)) where
  app n := Z.map (homOfLE (Nat.zero_le n.unop)).op
  naturality := by
    intro n m a
    erw [Functor.const_obj_map, Category.comp_id, ← Z.map_comp]
    congr 1

/-- The tail of an arrow into a levelwise direct image. -/
@[expose] def tailMap (a : X ⟶ (levelwise P).obj Y) :
    σ ⋙ X ⟶ (levelwise P).obj (σ ⋙ Y) :=
  Functor.whiskerLeft σ a

/-- The constant diagram of the zeroth component. -/
@[expose] def constantMap (a : X ⟶ (levelwise P).obj Y) :
    (K).obj (X.obj (op 0)) ⟶ (levelwise P).obj ((K).obj (Y.obj (op 0))) where
  app _ := a.app (op 0)
  naturality := by
    intro n m b
    change 𝟙 _ ≫ _ = _ ≫ P.map (𝟙 _)
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

theorem transition_square (a : X ⟶ (levelwise P).obj Y) :
    transition X ≫ a = tailMap P a ≫ (levelwise P).map (transition Y) :=
  NatTrans.ext <| funext fun n => a.naturality (homOfLE (Nat.le_succ n.unop)).op

theorem start_square (a : X ⟶ (levelwise P).obj Y) :
    start X ≫ constantMap P a = a ≫ (levelwise P).map (start Y) :=
  NatTrans.ext <| funext fun n => a.naturality (homOfLE (Nat.zero_le n.unop)).op

/-- Transition on the zeroth components. -/
@[expose] def down (Z : ℕᵒᵖ ⥤ C) :
    (K).obj ((σ ⋙ Z).obj (op 0)) ⟶ (K).obj (Z.obj (op 0)) :=
  (K).map ((transition Z).app (op 0))

theorem start_down (Z : ℕᵒᵖ ⥤ C) :
    start (σ ⋙ Z) ≫ down Z = transition Z ≫ start Z := by
  apply NatTrans.ext
  funext n
  exact ((transition Z).naturality (homOfLE (Nat.zero_le n.unop)).op)

theorem down_square (a : X ⟶ (levelwise P).obj Y) :
    down X ≫ constantMap P a = constantMap P (tailMap P a) ≫ (levelwise P).map (down Y) :=
  NatTrans.ext <| funext fun _ => a.naturality (homOfLE (Nat.le_succ 0)).op

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
