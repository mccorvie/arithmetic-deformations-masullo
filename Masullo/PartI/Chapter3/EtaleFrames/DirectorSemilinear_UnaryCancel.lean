module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ArrowEquality

/-!
# Cancellation of the end comparisons
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher Holim.OrdinalResolution
open scoped Simplicial CategoryTheory.Prod

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk (pt(f))
variable {K X Y Z : SSet.{1}}

namespace Matches

variable {a b c d e f g i j k : K ⟶ X}
variable {l : H(a) ⟶ H(b)} {w : H(b) ⟶ H(c)} {r : H(c) ⟶ H(d)}
variable {l' : H(e) ⟶ H(f)} {x : H(f) ⟶ H(g)} {t : H(g) ⟶ H(d)}
variable {y : H(i) ⟶ H(j)} {r' : H(j) ⟶ H(k)}

/-- Cancel the end comparisons while retaining the strict match of
the two inner factors, even when their common diagram is presented in
two different ways. -/
theorem middle [IsIso l] [IsIso r]
    (p : Matches l l') (q : Matches r r')
    (h : Matches (l ≫ w ≫ r) ((l' ≫ x) ≫ t)) (s : Matches t (y ≫ r')) :
    ∃ z : H(g) ⟶ H(c), Matches w (x ≫ z) ∧ Matches z y := by
  obtain ⟨rfl, rfl, p⟩ := p
  obtain ⟨rfl, rfl, q⟩ := q
  obtain ⟨rfl, _, s⟩ := s
  obtain ⟨_, _, h⟩ := h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at p q s h
  refine ⟨y, of_eq ?_, of_eq rfl⟩
  rw [p, ← s, q, Category.assoc] at h
  exact ((cancel_mono r).mp (by
    rw [Category.assoc]
    exact (cancel_epi l).mp h.symm))

end Matches

end Masullo.Complete.EInfinity.AlgebraScalar
