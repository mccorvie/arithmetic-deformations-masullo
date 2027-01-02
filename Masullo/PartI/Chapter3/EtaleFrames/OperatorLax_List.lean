module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Unit

/-!
# Ordered products under a lax monoidal functor

The empty product uses the given unit. On a singleton the right unitor removes this unit.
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

/-- Multiply the images in the prescribed order, including the final unit. -/
@[expose] def collect (X : I → C) :
    (t : List I) → listTensor (fun i => F.obj (X i)) t ⟶ F.obj (listTensor X t)
  | [] => ε F
  | a :: t => pair F (𝟙 (F.obj (X a))) (collect X t)

theorem collect_nil (X : I → C) :
    collect F X [] = ε F := rfl

theorem collect_cons (X : I → C) (a : I) (t : List I) :
    collect F X (a :: t) = pair F (𝟙 (F.obj (X a))) (collect F X t) := rfl

theorem collect_single (X : I → C) (i : I) :
    collect F X [i] ≫ F.map (ρ_ (X i)).hom = (ρ_ (F.obj (X i))).hom :=
  right_empty F (X i)

end Masullo.Complete.EInfinity.OperatorLax
