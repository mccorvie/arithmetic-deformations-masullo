module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryMiddle
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ModSquare

/-!
# The length-two comparison from prime coefficients

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply the short exact coefficient theorem to the named maps
of constant étale sheaves into the restricted analytic Witt sheaves.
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

local notation "K" => constantSheaf (EtaleSite S) (ModuleCat R : Type 2)
local notation "J(" k ")" => restrictedFinite S p F a b f k

/-- Given repeated factorization of the candidate annihilators, the
first finite comparison implies the second. -/
theorem ordinary_square (hf : f.Flat) (hF : ∀ V, PerfectRing (F.obj.obj V) p)
    (I : Set A) (hI : ∀ x ∈ I, ∃ y ∈ I, ∃ z ∈ I, x = y * z)
    (h : ∀ i : ℤ, ∀ x ∈ I, killsDefect x (ordinarySections S f hf J(1) i)) :
    ∀ i : ℤ, ∀ x ∈ I, killsDefect x (ordinarySections S f hf J(2) i) := by
  obtain ⟨w,hw⟩ := constant_modSquare p S
  obtain ⟨z,hz⟩ := witt_modSquare S p F a b hF
  let T := ShortComplex.mk ((K).map (Finite.raise p 1)) ((K).map (reduce p 1)) w
  let U := ShortComplex.mk (Trunc.liftOne p F a b hF 1) (periodTruncation p F a b 1) z
  let m : T ⟶ U.map P :=
    ShortComplex.homMk J(1) J(2) J(1)
      (restrictedFinite_lift S p F a b f hF) (restrictedFinite_reduce S p F a b f 1).symm
  exact ordinarySections_middle S f hf I hI hw hz m h h

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
