module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ArrowWhisker

/-!
# Join arrows along an equality of their middle diagrams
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

section

variable {a b c d e v : K ⟶ X} {f : H(a) ⟶ H(b)} {g : H(c) ⟶ H(d)}
  {i : H(e) ⟶ H(v)}

theorem Matches.join {k : K ⟶ X} {j : H(d) ⟶ H(k)}
    (p : b = e) (h : Matches f g) (r : Matches i j) :
    Matches (f ≫ eqToHom (congrArg (fun q => H(q)) p) ≫ i) (g ≫ j) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact h.comp r

theorem Matches.cast (p : c = a) (q : b = d) :
    Matches (eqToHom (congrArg (fun k => H(k)) p) ≫ f ≫ eqToHom (congrArg (fun k => H(k)) q)) f := by
  subst c d
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact of_eq rfl

theorem Matches.before (p : c = a) :
    Matches (eqToHom (congrArg (fun k => H(k)) p) ≫ f) f := by
  subst c
  rw [eqToHom_refl, Category.id_comp]
  exact of_eq rfl

theorem Matches.after (p : b = d) :
    Matches (f ≫ eqToHom (congrArg (fun k => H(k)) p)) f := by
  subst d
  rw [eqToHom_refl, Category.comp_id]
  exact of_eq rfl

end

end Masullo.Complete.EInfinity.AlgebraScalar
