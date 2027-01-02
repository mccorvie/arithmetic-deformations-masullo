module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantUnit
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerOnGroups

/-!
# Constants inside the length-one Witt sheaf

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Take the adjoint of the same restricted section map on the
pro-étale site. This is the untwisted inclusion of constants.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow TiltedCech

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj)
    (f : ULift.{1} ℤ_[p] →+* A)

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "W" => periodTrunc p F a b 1

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers enoughModuleTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "φ" => firstFrobenius S p F a b f
local notation "H" => (directImage S A ⋙ global S A)
local notation "K" => constantSheaf (EtaleSite S) (ModuleCat R : Type 2)


local notation "L" => constantSheaf (ProEtaleSite S) (ModuleCat R : Type 2)
local notation "P" => directImage S R
local notation "B" => sheafCompose (ProEtaleSite S) (ModuleCat.restrictScalars f :
  (ModuleCat A : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "adj" => constantSheafAdj (EtaleSite S) (ModuleCat R : Type 2)
  (terminalIsTerminal (C := C))
local notation "adp" => constantSheafAdj (ProEtaleSite S) (ModuleCat R : Type 2)
  (terminal_image S)
local notation "U" => op (Functor.obj (ν S) (⊤_ C))
local notation "M" => via (modPower p 1)
local notation "η" => constantUnit S M


/-- The inclusion on the pro-étale site, before multiplication by
the chosen denominator. -/
@[expose] def primeEntry : (L).obj M ⟶ (B).obj W :=
  ((adp).homEquiv _ _).symm (restrictedSections p F a b f 1 U)

theorem primeEntry_unit :
    restrictedFinite S p F a b f 1 = η ≫ (P).map (primeEntry S p F a b f) := by
  apply ((adj).homEquiv _ _).injective
  erw [constantUnit_post, restrictedFinite, primeEntry, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

theorem primeEntry_fixed : primeEntry S p F a b f ≫ φ = primeEntry S p F a b f := by
  apply ((adp).homEquiv _ _).injective
  erw [(adp).homEquiv_naturality_right, primeEntry, Equiv.apply_symm_apply]
  apply ConcreteCategory.hom_ext
  intro x
  exact onePower_finiteScalar p (a U) x

theorem primeEntry_smul (r : ℕ → A) (h : ∀ n, r (n*p) = r n ^ p) (n : ℕ) :
    (B).map (r n • 𝟙 W) ≫ φ = φ ≫ (B).map (r (n*p) • 𝟙 W) := by
  ext V x
  let y : TruncatedWittVector p 1 (F.obj.obj V) := x
  change (periodAction p F b 1 V (r n) * y) ^ p =
    periodAction p F b 1 V (r (n*p)) * y ^ p
  rw [h, map_pow, mul_pow]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
