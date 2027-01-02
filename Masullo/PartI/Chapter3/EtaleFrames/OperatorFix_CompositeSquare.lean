module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Composition

/-!
# Composing resolved vertical squares

The two presentations of the intermediate arrow agree. Resolution respects composition of the maps of its fibres.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {X X' X'' Y Y' Y'' : CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ)}

theorem graph_comp {a : X ⟶ Y} {b : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {z : resolved R a ⟶ resolved R b} (h : Graph R a b f g z)
    {c : X'' ⟶ Y''} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}
    {z' : resolved R b ⟶ resolved R c} (h' : Graph R b c f' g' z') :
    Graph R a c (f ≫ f') (g ≫ g') (z ≫ z') := by
  cases h with
  | @mk m n X X' Y Y' u a b φ ψ h =>
    cases h' with
    | @mk _ _ _ X'' _ Y'' _ _ c φ' ψ' h' =>
      have hc : op R u a ≫ (ι Ch n).map (ψ ≫ ψ') =
          (ι Ch m).map (φ ≫ φ') ≫ op R u c := by
        rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
          ← Category.assoc,h,Category.assoc,h',Category.assoc]
      have ht := Graph.mk (R := R) u a c (φ ≫ φ') (ψ ≫ ψ') hc
      rw [onSquare,← components_comp R u a b φ ψ h c φ' ψ' h' hc,
        (ι Ch m).map_comp φ φ',(ι Ch n).map_comp ψ ψ'] at ht
      erw [(ι Ch n).map_comp (components R u a b φ ψ h) (components R u b c φ' ψ' h')] at ht
      exact ht

end Masullo.Complete.EInfinity.OperatorTuples
