module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySections
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PlainFinite

/-!
# Finite coefficients without derived limits

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply ordinary sections to the map from constant coefficients
modulo a prime power to the corresponding truncated periods.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers levelLex levelRex
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers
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


theorem plainFinite_of_ordinary (hf : f.Flat)
    (i : ℤ) (k : ℕ) (x : A) (h : killsDefect x
      (ordinarySections S f hf (restrictedFinite S p F a b f k) i)) :
    killsDefect x (plainFinite S p F a b f hf i k) :=
  ordinarySections_suffice S f hf (restrictedFinite S p F a b f k) i x h

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
