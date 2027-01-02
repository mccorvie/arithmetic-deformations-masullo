module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras

/-!
# The zero commutative chain algebra

Paper: Complete I.3.5.3.1, pp. 102–103. An empty completed chart contributes the terminal algebra. We use a
constant zero module so that even the heterogeneous product identities
hold in a single subsingleton type.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty

open CategoryTheory CategoryTheory.Limits Masullo.ADII.Higher HomologicalComplex

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

/-- The zero complex used in every arity. -/
@[expose] def blank : Ch where
  X _ := ModuleCat.of R (Fin 0 → R)
  d _ _ := 0

instance blank_sub (i : ℤ) : Subsingleton ((blank R).X i) :=
  inferInstanceAs (Subsingleton (Fin 0 → R))

/-- The unique algebra structure on a zero complex in every arity. -/
@[expose] def terminal : ChainAlgebra R where
  level _ := blank R
  rename _ := 𝟙 _
  rename_id _ := rfl
  rename_comp _ _ := (Category.id_comp _).symm
  positive _ _ := inferInstance
  unit := 0
  mul _ _ _ _ := 0
  laws := {
    unit_closed := Subsingleton.elim _ _
    natural := fun _ _ _ _ _ _ => Subsingleton.elim _ _
    left_unit := fun _ _ _ => heq_of_eq (Subsingleton.elim _ _)
    right_unit := fun _ _ _ => heq_of_eq (Subsingleton.elim _ _)
    assoc := fun _ _ _ _ _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _)
    comm := fun _ _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _)
    leibniz := fun _ _ _ _ _ _ => Subsingleton.elim _ _ }

end Masullo.Complete.EInfinity.OperatorEmpty
