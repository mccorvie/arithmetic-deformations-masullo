module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ArrowTransports

/-!
# Compare two decompositions of a composite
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
variable {a b c i j w x y z : K ⟶ X}
  {f : H(a) ⟶ H(b)} {g : H(b) ⟶ H(c)}
  {h : H(i) ⟶ H(j)} {l : H(j) ⟶ H(w)}
  {u : H(x) ⟶ H(y)} {v : H(y) ⟶ H(z)}

/-- Reassociate through two different descriptions of an intermediate
diagram. The remaining arrow is retained up to equality of its ends. -/
theorem split_left (p : Matches f h) (q : Matches g (u ≫ v)) (r : Matches u l) :
    ∃ m : H(w) ⟶ H(c), Matches (f ≫ g) ((h ≫ l) ≫ m) ∧ Matches m v := by
  obtain ⟨rfl, rfl, p⟩ := p
  obtain ⟨rfl, rfl, q⟩ := q
  obtain ⟨_, rfl, r⟩ := r
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at p q r
  exact ⟨v, of_eq (by rw [p, r, Category.assoc, q]), of_eq rfl⟩

end Matches

end Masullo.Complete.EInfinity.AlgebraScalar
