module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Invariant

/-!
# Homotopy retractions over the indexing category

Paper: Complete I.3.5.3.1, pp. 102–103. A section and a contraction within each fibre
suffice to preserve unbounded derived limits.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction

variable (R : Type) [CommRing R]
  {I J L : Type} [SmallCategory I] [SmallCategory J] [SmallCategory L]

local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "q(" I ")" => HomotopyCategory.quotient (I ⥤ (ModuleCat R : Type 2)) (ComplexShape.up ℤ)
local notation "T(" I ")" => coverDerivedLimit I R

private theorem left_iso {C : Type*} [Category* C] {A B E F : C}
    (f : A ⟶ B) (g : B ⟶ E) (l : E ⟶ F) (h : IsIso (f ≫ g)) (k : IsIso (g ≫ l)) :
    IsIso f := by
  let a := inv (f ≫ g) ≫ f
  let b := l ≫ inv (g ≫ l)
  have he : a ≫ g = 𝟙 E := by dsimp [a]; rw [Category.assoc, IsIso.inv_hom_id]
  have hf : g ≫ b = 𝟙 B := by dsimp [b]; rw [← Category.assoc, IsIso.hom_inv_id]
  have hab : a = b := by
    calc
      a = a ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = a ≫ g ≫ b := congrArg (a ≫ ·) hf.symm
      _ = b := by rw [← Category.assoc, he, Category.id_comp]
  have : IsIso g := ⟨⟨a, (congrArg (g ≫ ·) hab).trans hf, he⟩⟩
  exact IsIso.of_isIso_comp_right f g

theorem pull_of_section (w : J ⥤ I) (v : I ⥤ J) (K : CochainComplex (I ⥤ N) ℤ)
    (h : IsIso (pull R (v ⋙ w) K))
    (k : IsIso (pull R (w ⋙ v) ((along R w).obj K))) : IsIso (pull R w K) := by
  apply left_iso (pull R w K) (pull R v ((along R w).obj K))
    (pull R w ((along R v).obj ((along R w).obj K)))
  · rw [pull_comp]
    exact h
  · rw [pull_comp]
    exact k

end Restriction

end Masullo.Complete.EInfinity.CechLimit
