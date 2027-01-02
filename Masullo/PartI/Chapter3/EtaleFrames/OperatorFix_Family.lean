module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_CompositeSquare

/-!
# Functorial resolution of a family of operators

The graph description of the induced tuple map resolves the naturality squares. Its uniqueness gives both functor laws.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {J : Type 1} [SmallCategory J]
  {L A : J ⥤ CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ)}

/-- Resolve every output tuple relative to its prescribed incoming operator. -/
@[expose] def fixFamily (t : L ⟶ A) (hL : Series.Family (project R) L)
    (hA : Series.Family (project R) A) : J ⥤ CategoryOfOperators.{1} Ch where
  obj j := resolved R (t.app j)
  map {j k} f := lift R (t.app j) (t.app k) (L.map f) (A.map f)
    (hL f) (hA f) (t.naturality f).symm
  map_id j :=
    unique_graph R (lift_graph R _ _ _ _ (hL _) (hA _) _) (graph_id R (t.app j))
      (L.map_id j) (A.map_id j)
  map_comp f g :=
    unique_graph R (lift_graph R _ _ _ _ (hL _) (hA _) _)
      (graph_comp R (lift_graph R _ _ _ _ (hL f) (hA f) _)
        (lift_graph R _ _ _ _ (hL g) (hA g) _)) (L.map_comp f g) (A.map_comp f g)

theorem family_graph (t : L ⟶ A) (hL : Series.Family (project R) L)
    (hA : Series.Family (project R) A) {j k : J} (f : j ⟶ k) :
    Graph R (t.app j) (t.app k) (L.map f) (A.map f) ((fixFamily R t hL hA).map f) :=
  lift_graph R _ _ _ _ (hL f) (hA f) (t.naturality f).symm

end Masullo.Complete.EInfinity.OperatorTuples
