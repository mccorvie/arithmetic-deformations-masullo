module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Target

/-!
# Identity action on the intermediate tuples

The identity tuple map induces identities on all ordered tensors, so each relative cone receives its identity map.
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


theorem components_id (u : m ⟶ n) (a : Inputs R u X Y)
    (h : op R u a ≫ (ι Ch n).map (𝟙 Y) = (ι Ch m).map (𝟙 X) ≫ op R u a) :
    components R u a a (𝟙 X) (𝟙 Y) h = 𝟙 _ := by
  funext j
  change RelativeFlat.square R (a j) (a j)
      (listTensorMap (fun i => 𝟙 (X i)) (u.fiber j)) (𝟙 (Y j)) _ = 𝟙 _
  simp only [listTensorMap_id,RelativeFlat.square_id]

theorem graph_id {A B : CategoryOfOperators.{1} Ch} (a : A ⟶ B) :
    Graph R a a (𝟙 A) (𝟙 B) (𝟙 (resolved R a)) := by
  obtain ⟨m,X⟩ := A
  obtain ⟨n,Y⟩ := B
  obtain ⟨u,a⟩ := a
  change m ⟶ n at u
  change Inputs R u X Y at a
  have h : op R u a ≫ (ι Ch n).map (𝟙 Y) = (ι Ch m).map (𝟙 X) ≫ op R u a := by
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,
      Category.comp_id,Category.id_comp]
  have ht := Graph.mk (R := R) u a a (𝟙 X) (𝟙 Y) h
  rw [onSquare,components_id,(ι Ch m).map_id X,(ι Ch n).map_id Y] at ht
  erw [(ι Ch n).map_id (resolved R (op R u a)).obj] at ht
  exact ht

end Masullo.Complete.EInfinity.OperatorTuples
