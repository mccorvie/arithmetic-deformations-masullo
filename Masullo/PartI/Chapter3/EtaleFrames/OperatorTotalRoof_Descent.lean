module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Equation

/-!
# Descent of a coherent fraction to the base

Paper: Complete I.3.5.3.1, pp. 102–103. Keep both legs and the equation in the homotopy category of coherent diagrams. A single equivalence of arrows descends the source, target and comparison together.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {S : Type 1} [SmallCategory S]
local notation "I" => (ULift J : Type 1)
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "Al" => OperatorRealization.algebras R


open AlgebraTotalization DiscreteResolution

open OperatorSingleton
attribute [local instance] HasDerivedCategory.standard

namespace Rows

open OperatorDescent OperatorDescent.Strings AlgebraRoof.Family
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {W : Type} [Category.{0} W]

variable {K : Type 1} [SmallCategory K] (P : S ⥤ K)
variable {V : W ⥤ S × J ⥤ ChainAlgebra R} (T : Total (together V))
variable {x y z : W} (l : x ⟶ y) (r : x ⟶ z)

/-- Data remembering the original span through coherent descent. -/
structure Descent where
  comparison : Edge pt(row T y) pt(row T z)
  triangle : homMk (move T l) ≫ homMk comparison = homMk (move T r)
  source : nerve K ⟶ (TotalLoc.derivedAlgebras R).obj
  target : nerve K ⟶ (TotalLoc.derivedAlgebras R).obj
  arrow : Edge pt(source) pt(target)
  along : Equivalent _ (Strings.arrows comparison) (nerveMap P ≫ Strings.arrows arrow)
  invertible : arrow.IsEquivalence

theorem descend (hc : ∀ n : ℕ, Nonempty (Strings.Contraction P n))
    (hp : ∀ Y, ∃ X, P.obj X = Y) (hs : Stable (V.obj y) P) (hl : Good (V.map l))
    (hr : Good (V.map r)) : Nonempty (Descent P T l r) := by
  have := (TotalLoc.derivedAlgebras R).property
  obtain ⟨t,ht,i⟩ := fraction T l r hl
  have hi := i hr
  have h₁ : Strings.Inverts P (row T y) :=
    fun _ _ g hg => row_invert T y g ((stable_iff _ P).mp hs g hg)
  have h₂ : Strings.Inverts P (row T z) :=
    fun _ _ g hg => invert_transfer (F := row T y) (H := row T z) (d := t)
      hi (nerve.edgeMk g) (h₁ g hg)
  obtain ⟨F,G,e,he⟩ := Strings.descend_comparison P hc t h₁ h₂
  exact ⟨⟨t, ht, F, G, e, he, Strings.reflect_arrow P hp hi he⟩⟩

end Rows

end Masullo.Complete.EInfinity.CechLimit
