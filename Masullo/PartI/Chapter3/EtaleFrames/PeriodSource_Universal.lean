module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Fill

/-!
# Inputs from the universal property of a completed algebra

We only need existence of a factorization of an algebra arrow through
the structural unit into a complete target. This is implied by the
usual mapping-space universal property. All tests of completeness use
arity one.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher Masullo.Complete.EInfinity CechLimit
open CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
variable {S : Type 1} [SmallCategory S] {W : Type} [Category.{0} W]
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

open DerivedCompletion OperatorSingleton
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {n : ℕ} (b : Fin n → R)
local notation "U" => AlgebraRoof.forget R

@[expose] def CompleteValues (X : nerve S ⟶ (D₀).obj) : Prop :=
  ∀ i, IsDerivedComplete (Ideal.span (Set.range b)) ((read X ⋙ U).obj i)

/-- The part of the algebra reflection used in comparing to another
construction. Both the unit and the factorization are coherent. -/
@[expose] def Factors {X Y : nerve S ⟶ (D₀).obj} (e : Edge pt(X) pt(Y)) : Prop :=
  ∀ (Z : nerve S ⟶ (D₀).obj), CompleteValues b Z →
    ∀ g : Edge pt(X) pt(Z), ∃ k : Edge pt(Y) pt(Z), Nonempty (e.CompStruct k g)

variable {b}

theorem Completes.complete {X Y : nerve S ⟶ (D₀).obj}
    {e : Edge pt(X) pt(Y)} (h : Completes b e) : CompleteValues b Y := by
  intro i
  obtain ⟨m, _⟩ := h i
  exact DerivedCompleteRecurrence.isDerivedComplete_of_iso m
    ((derivedCompletion_isReflection R b).1 _)

theorem factors_of_surjective {X Y : nerve S ⟶ (D₀).obj} (e : Edge pt(X) pt(Y))
    (h : ∀ (Z : nerve S ⟶ (D₀).obj), CompleteValues b Z →
      Function.Surjective (fun f : HomotopyCategory.mk pt(Y) ⟶ HomotopyCategory.mk pt(Z) =>
        homMk e ≫ f)) : Factors b e := by
  have := (D₀).property
  intro Z hz g
  obtain ⟨f, hf⟩ := h Z hz (homMk g)
  obtain ⟨k, rfl⟩ := homMk_surjective f
  exact ⟨k, filler e k g hf⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
