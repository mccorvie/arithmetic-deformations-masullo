module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTuples_Characterization

/-!
# An equality test for the pointed maps

A vertical commutative square has the same pointed operator along the two horizontal sides.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {m n : FinPointed.{1}}

variable {X X' X'' : Fin m.len → CochainComplex (ModuleCat.{0} R) ℤ}
variable {Y Y' Y'' : Fin n.len → CochainComplex (ModuleCat.{0} R) ℤ}

theorem same_base {u v : m ⟶ n} (a : Inputs R u X Y) (b : Inputs R v X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : op R u a ≫ (ι Ch n).map g = (ι Ch m).map f ≫ op R v b) : u = v := by
  have he := congrArg (fun z : (ι Ch m).obj X ⟶ (ι Ch n).obj Y' => z.base) h
  change u ≫ 𝟙 n = 𝟙 m ≫ v at he
  rw [Category.comp_id,Category.id_comp] at he
  exact he

theorem eq_op (a : (ι Ch m).obj X ⟶ (ι Ch n).obj Y) :
    a = op R (X := X) (Y := Y) a.base a.app := rfl

end Masullo.Complete.EInfinity.OperatorTuples
