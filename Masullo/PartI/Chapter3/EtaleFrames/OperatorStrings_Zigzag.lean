module

import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrings_Marks

/-!
# Zigzags of natural transformations

The intermediate nerves need not be Kan complexes. Test the zigzag by mapping into a Kan complex.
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


/-- A zigzag of natural transformations between functors, in either direction. -/
@[expose] def Linked (F G : C ⥤ D) : Prop :=
  Relation.EqvGen (fun A B : C ⥤ D => Nonempty (A ⟶ B)) F G

namespace Linked

variable {F G H : C ⥤ D}

theorem of_arrow (a : F ⟶ G) : Linked F G := Relation.EqvGen.rel F G ⟨a⟩

theorem refl (F : C ⥤ D) : Linked F F := Relation.EqvGen.refl F

theorem symm (a : Linked F G) : Linked G F := Relation.EqvGen.symm F G a

theorem trans (a : Linked F G) (b : Linked G H) : Linked F H :=
  Relation.EqvGen.trans F G H a b

theorem homotopy (a : Linked F G) {Z : SSet.{u}} [KanComplex Z] (k : nerve D ⟶ Z) :
    Nonempty (SSet.Homotopy (nerveMap F ≫ k) (nerveMap G ≫ k)) := by
  unfold Linked at a
  induction a with
  | rel x y h =>
    obtain ⟨t⟩ := h
    exact ⟨t.nerveHomotopy.postcomp k⟩
  | refl x => exact ⟨(NatTrans.nerveHomotopy (𝟙 x)).postcomp k⟩
  | symm x y h ih => exact ih.some.nonempty_symm
  | trans x y z h g ih ig => exact ih.some.nonempty_trans ig.some

end Linked


end Masullo.Complete.EInfinity.OperatorDescent
