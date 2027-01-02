module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FiniteLimit
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PlainTest

/-!
# Finite tests before derived reduction

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use ordinary cohomology of the two constantly extended finite
coefficient arrows, retaining the named maps and scalar adjunction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers levelLex levelRex
attribute [local instance] ConstantsArrow.enoughTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj) (f : ULift.{1} ℤ_[p] →+* A)

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "G" => global S R
local notation "H" => (directImage S A ⋙ global S A)
local notation "P" => push S f
local notation "M(" i ")" => (DerivedCategory.Plus.singleFunctor _ 0 ⋙ extendedSectionsH G f p i)
local notation "N(" i ")" => (DerivedCategory.Plus.singleFunctor _ 0 ⋙ reducedSections H p i)
local notation "K" => Functor.const ℕᵒᵖ
local notation "X(" k ")" => Functor.obj (constantSheaf (EtaleSite S) (ModuleCat R : Type 2))
  (via (modPower p k))
local notation "Y(" k ")" => periodTrunc p F a b k


local notation "U" => DerivedCategory.Plus.singleFunctor _ 0
local notation "L(" n ")" => (DerivedCategory.homologyFunctor (ModuleCat R : Type 2) n)
local notation "T(" n ")" => (DerivedCategory.homologyFunctor (ModuleCat A : Type 2) n)

/-- The unmodified arrow on derived sections of a constant finite tower. -/
@[expose] def finiteRestricted (hf : f.Flat) (k : ℕ) :
    (towerLimit G).obj ((U).obj ((K).obj X(k))) ⟶
      (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj
        ((towerLimit H).obj ((U).obj ((K).obj Y(k)))) := by
  have := pushInj S f hf
  exact restrictedComparison f P G H (𝟙 _) hf (acyclicImage_inj _ _)
    (fixedArrow P (restrictedFinite S p F a b f k))

/-- Scalar extension on ordinary cohomology at a fixed precision. -/
@[expose] def plainFinite (hf : f.Flat) (i : ℤ) (k : ℕ) :
    (ModuleCat.extendScalars.{1,1,1} f).obj
        ((L(i)).obj ((towerLimit G).obj ((U).obj ((K).obj X(k))))) ⟶
      (T(i)).obj ((towerLimit H).obj ((U).obj ((K).obj Y(k)))) :=
  plainTranspose f i (finiteRestricted S p F a b f hf k)

/-- It suffices to kill both defects at these two finite levels
before reduction. The source and target are still formed by passing
to constant towers. -/
theorem finiteCriterion_of_plain (hf : f.Flat)
    (I : Set A) (hI : ∀ x ∈ I, ∃ y ∈ I, ∃ z ∈ I, x = y * z)
    (h : ∀ k : ℕ, k = 1 ∨ k = 2 →
      ∀ i : ℤ, ∀ x ∈ I, killsDefect x (plainFinite S p F a b f hf i k))
    (i : ℤ) (x : A) (hx : x ∈ I) : finiteCriterion S p F a b f hf i x := by
  have hh (k : ℕ) (hk : k = 1 ∨ k = 2) : killsDefect x (finiteTest S p F a b f hf i k) :=
    from_plainTranspose f hf p (finiteRestricted S p F a b f hf k) I hI (h k hk) i x hx
  exact ⟨(hh 1 (Or.inl rfl)).1, (hh 2 (Or.inr rfl)).2⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
