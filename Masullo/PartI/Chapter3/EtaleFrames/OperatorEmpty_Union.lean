module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Pairs

/-!
# Unions for markings with an empty chart

Paper: Complete I.3.5.3.1, pp. 102–103. Adding the terminal input preserves the two-sided comparison
of markings over a fixed arrow.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory WithTerminal
universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
local notation "W" => WithTerminal.map P

theorem base_square {x y x' y' : C}
    (e : (W).obj (of x) = (W).obj (of y)) (e' : (W).obj (of x') = (W).obj (of y'))
    (f : of x ⟶ of x') (g : of y ⟶ of y')
    (h : (W).map f = eqToHom e ≫ (W).map g ≫ eqToHom e'.symm) :
    P.map (down f) = eqToHom (of.inj e) ≫ P.map (down g) ≫ eqToHom (of.inj e').symm := by
  apply incl.map_injective
  rw [incl.map_comp, incl.map_comp, eqToHom_map, eqToHom_map]
  exact h

/-- Union of markings also works for maps whose target has empty completion. -/
@[expose] def terminal_addition (a : Addition P) : Addition (W) where
  pair := terminal_pair P a
  lift {x y x' y'} e e' f g h := by
    cases x <;> cases y <;> cases x' <;> cases y' <;> try contradiction
    · obtain ⟨k, hl, hr⟩ := a.lift (of.inj e) (of.inj e') (down f) (down g)
        (base_square P e e' f g h)
      exact ⟨incl.map k, hl, hr⟩
    · exact ⟨(starTerminal (C := C)).from (terminal_pair P a e).obj,
        (starTerminal (C := C)).hom_ext _ _, (starTerminal (C := C)).hom_ext _ _⟩
    · exact ⟨(starTerminal (C := C)).from (terminal_pair P a e).obj,
        (starTerminal (C := C)).hom_ext _ _, (starTerminal (C := C)).hom_ext _ _⟩

end Masullo.Complete.EInfinity.OperatorDescent.Union
