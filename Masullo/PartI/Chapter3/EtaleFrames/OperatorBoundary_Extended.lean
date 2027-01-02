module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Restriction

/-!
# The zero extension to an adjoined terminal chart

Paper: Complete I.3.5.3.1, pp. 102–103. The underlying q-crystalline and formal diagrams are extended
by the zero object of the derived category.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty.Boundary

open CategoryTheory CategoryTheory.Limits WithTerminal

variable {C : Type*} [Category* C] {E : Type*} [Category* E]
  {F G : WithTerminal C ⥤ E}

variable [HasZeroObject E]

/-- Extension of the diagram taking the value zero at the additional chart. -/
@[expose] def padded (H : C ⥤ E) : WithTerminal C ⥤ E :=
  liftToTerminal H (isZero_zero E).isTerminal

theorem padded_zero (H : C ⥤ E) : IsZero ((padded H).obj .star) := isZero_zero E

theorem padded_incl (H : C ⥤ E) : incl ⋙ padded H = H := rfl

/-- The unique extension of a given map by zero. -/
@[expose] def pad {H K : C ⥤ E} (f : H ⟶ K) : padded H ⟶ padded K :=
  fill (padded_zero K) f

theorem pad_restrict {H K : C ⥤ E} (f : H ⟶ K) :
    Functor.whiskerLeft incl (pad f) = f := rfl

end Masullo.Complete.EInfinity.OperatorEmpty.Boundary
