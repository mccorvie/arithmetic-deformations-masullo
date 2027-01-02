module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Flat

/-!
# Resolving one operator

Replace each output of an operator by the functorial relative factorization of the map from the tensor of its inputs.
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

/-- The resolved tuple over the output arity. -/
@[expose] def resolved (f : X ⟶ Y) : CategoryOfOperators.{1} Ch :=
  ⟨Y.base,fun j => RelativeFlat.object R (f.app j)⟩

/-- The original tensor inputs map to their respective resolutions. -/
@[expose] def first (f : X ⟶ Y) : X ⟶ resolved R f :=
  ⟨f.base,fun j => RelativeFlat.left R (f.app j)⟩

/-- The outputwise quasi-isomorphism. -/
@[expose] def last (f : X ⟶ Y) : resolved R f ⟶ Y :=
  (ι Ch Y.base).map (fun j => RelativeFlat.proj R (f.app j) :
    (resolved R f).obj ⟶ Y.obj)

theorem resolved_flat (f : X ⟶ Y) (hX : flat R X) : flat R (resolved R f) :=
  fun j => RelativeFlat.object_flat R (f.app j)
    (flat_list R (m := X.base) X.obj hX (f.base.fiber j))

theorem last_weak (f : X ⟶ Y) : weak R (last R f) :=
  IsWeak.tuple _ (fun j => RelativeFlat.proj_quasi R (f.app j))

end Masullo.Complete.EInfinity.OperatorTuples
