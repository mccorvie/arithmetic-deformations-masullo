module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Algebra

/-!
# Terminality in positive commutative chain algebras

Paper: Complete I.3.5.3.1, pp. 102–103. Every map into an empty completed chart is uniquely determined
before passage to the localization.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty

open CategoryTheory CategoryTheory.Limits Masullo.ADII.Higher HomologicalComplex

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

theorem blank_zero : IsZero (blank R) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  exact HomologicalComplex.Hom.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext
    fun _ => Subsingleton.elim _ _))

/-- The unique map to the algebra of the empty chart. -/
@[expose] def kill (A : ChainAlgebra R) : A ⟶ terminal R where
  app _ := 0
  natural _ := by rw [comp_zero, zero_comp]
  unit := rfl
  mul _ _ _ _ _ _ := show (_ : (blank R).X _) = _ from Subsingleton.elim _ _

theorem kill_unique {A : ChainAlgebra R} (f g : A ⟶ terminal R) : f = g := by
  apply ChainAlgebra.Hom.ext
  exact funext fun _ => (blank_zero R).eq_of_tgt _ _

/-- A terminal object in the category used before inverting weak equivalences. -/
def terminal_universal : IsTerminal (terminal R) :=
  IsTerminal.ofUniqueHom (kill R) (fun _ _ => kill_unique R _ _)

end Masullo.Complete.EInfinity.OperatorEmpty
