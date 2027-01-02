module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Lines

/-!
# Reading arrows across equalities of diagrams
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

/-- Equality of arrows while permitting propositionally equal diagrams at
the two ends. The identification is by equality, without an arbitrary
conjugating automorphism of either endpoint. -/
@[expose] def Matches {a b c d : K ⟶ X}
    (f : H(a) ⟶ H(b)) (g : H(c) ⟶ H(d)) : Prop :=
  ∃ h : a = c, ∃ i : b = d, eqToHom (congrArg (fun p => H(p)) h) ≫ g =
    f ≫ eqToHom (congrArg (fun p => H(p)) i)

namespace Matches

variable {a b c d e k : K ⟶ X}
variable {f : H(a) ⟶ H(b)} {g : H(c) ⟶ H(d)} {h : H(e) ⟶ H(k)}

theorem of_eq {g' : H(a) ⟶ H(b)} (w : f = g') : Matches f g' := by
  subst g'
  exact ⟨rfl, rfl, by rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]⟩

theorem eq {g' : H(a) ⟶ H(b)} (w : Matches f g') : f = g' := by
  obtain ⟨_, _, e'⟩ := w
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at e'
  exact e'.symm

theorem symm (w : Matches f g) : Matches g f := by
  obtain ⟨rfl, rfl, w⟩ := w
  exact ⟨rfl, rfl, by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at w ⊢
    exact w.symm⟩

theorem trans (w : Matches f g) (v : Matches g h) : Matches f h := by
  obtain ⟨rfl, rfl, w⟩ := w
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at w
  exact w ▸ v

theorem comp {i : H(b) ⟶ H(e)} {j : H(d) ⟶ H(k)}
    (w : Matches f g) (v : Matches i j) : Matches (f ≫ i) (g ≫ j) := by
  obtain ⟨rfl, rfl, w⟩ := w
  obtain ⟨_, rfl, v⟩ := v
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at w v
  exact of_eq (by rw [w, v])

theorem of_edge (u : Edge pt(a) pt(b)) (v : Edge pt(c) pt(d))
    (w : u.edge = v.edge) : Matches (homMk u) (homMk v) := by
  have p : a = c := (ihomObj₀Equiv K X).symm.injective
    (u.src_eq.symm.trans ((congrArg _ w).trans v.src_eq))
  have q : b = d := (ihomObj₀Equiv K X).symm.injective
    (u.tgt_eq.symm.trans ((congrArg _ w).trans v.tgt_eq))
  subst c d
  exact of_eq (congrArg homMk (Edge.ext w))

end Matches

end Masullo.Complete.EInfinity.AlgebraScalar
