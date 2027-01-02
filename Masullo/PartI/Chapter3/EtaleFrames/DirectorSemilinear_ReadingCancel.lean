module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Reading

/-!
# Equality of evaluated arrows and cancellation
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

namespace Reads

section Arrows

variable {B C : Type*} [Category* B] [Category* C]
variable {a b c i j k : B} {f : a ⟶ b} {g : b ⟶ c} {u : i ⟶ j} {w : j ⟶ k}

theorem map (F : B ⥤ C) (p : Arrow.mk f = Arrow.mk u) :
    Arrow.mk (F.map f) = Arrow.mk (F.map u) := by
  obtain ⟨rfl, rfl, e⟩ := (Arrow.mk_eq_mk_iff _ _).mp p
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at e
  rw [e]

theorem trans (p : Arrow.mk f = Arrow.mk u) (q : Arrow.mk g = Arrow.mk w) :
    Arrow.mk (f ≫ g) = Arrow.mk (u ≫ w) := by
  obtain ⟨rfl, rfl, p⟩ := (Arrow.mk_eq_mk_iff _ _).mp p
  obtain ⟨_, rfl, q⟩ := (Arrow.mk_eq_mk_iff _ _).mp q
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at p q
  rw [p, q]

theorem invert [IsIso f] [IsIso u] (p : Arrow.mk f = Arrow.mk u) :
    Arrow.mk (inv f) = Arrow.mk (inv u) := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp p
  obtain rfl := Arrow.mk_injective _ _ p
  rfl

theorem cancel [IsIso w] (p : Arrow.mk (f ≫ g) = Arrow.mk (u ≫ w)) (q : Arrow.mk g = Arrow.mk w) :
    Arrow.mk f = Arrow.mk u := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp q
  obtain rfl := Arrow.mk_injective _ _ q
  obtain ⟨rfl, _, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp p
  exact congrArg Arrow.mk ((cancel_mono g).mp (Arrow.mk_injective _ _ p))

end Arrows

theorem cancel_right {a b c : K ⟶ X} {f : H(a) ⟶ H(b)} {g : H(b) ⟶ H(c)}
    {v : K _⦋0⦌} {i j k : X.HomotopyCategory} {u : i ⟶ j} {w : j ⟶ k} [IsIso w]
    (p : Reads v (f ≫ g) (u ≫ w)) (h : Reads v g w) : Reads v f u := by
  unfold Reads at p
  rw [Functor.map_comp] at p
  exact cancel p h

end Reads

end Masullo.Complete.EInfinity.AlgebraScalar
