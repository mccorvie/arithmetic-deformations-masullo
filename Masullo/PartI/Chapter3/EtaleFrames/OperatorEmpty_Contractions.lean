module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Union
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Criterion

/-!
# Descent and its inversion test including empty charts

Paper: Complete I.3.5.3.1, pp. 102–103. Strings still contract after adjoining the empty chart. Only
the new identity map needs to be checked for inversion.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory WithTerminal
universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
local notation "W" => WithTerminal.map P

theorem terminal_contractions (r : Reach P) (a : Addition P) (n : ℕ) :
    Nonempty (Strings.Contraction (W) n) :=
  contractions _ (terminal_reach P r) (terminal_addition P a) n

theorem terminal_test (H : ∀ {x y : WithTerminal C}, (x ⟶ y) → Prop)
    (h : ∀ {x y : C} (f : x ⟶ y), OverId P f → H (incl.map f))
    (hs : H (𝟙 WithTerminal.star)) {x y : WithTerminal C} (f : x ⟶ y)
    (hf : OverId (W) f) : H f := by
  cases x <;> cases y
  · exact h (down f) ((terminal_over P).mp hf)
  · obtain ⟨e,_⟩ := hf
    contradiction
  · exact (false_of_from_star f).elim
  · exact (Subsingleton.elim (𝟙 WithTerminal.star) f) ▸ hs

end Masullo.Complete.EInfinity.OperatorDescent.Union
