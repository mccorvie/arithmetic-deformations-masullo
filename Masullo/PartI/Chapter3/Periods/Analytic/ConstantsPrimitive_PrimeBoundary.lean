module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TwistBoundary
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeEntry
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralTest

/-!
# The prime comparison from the sheaf sequences

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Pass from short exact sequences on the actual length-one Witt
sheaf to the boundary test for the ordinary prime comparison.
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


local notation "v" => primeEntry S p F a b f
local notation "β(" r ")" => CategoryTheory.Functor.map B ((r : A) • 𝟙 W)
local notation "G" => global S R
local notation "π" => acyclic_projection S


/-- The integral Artin–Schreier sheaf sequences at the powers of t. -/
@[expose] def primeExact (t : A) : Prop :=
  ∀ n : ℕ, ∀ h : (v ≫ β(t ^ n)) ≫ (φ - β(t ^ (n * (p - 1)))) = 0,
    (ShortComplex.mk _ _ h).ShortExact

theorem prime_boundary (hf : f.Flat)
    (hj : ∀ i, IsIso (ordinarySite P G π η i)) (t : A)
    (he : primeExact S p F a b f t) :
    integralTest p f (primeArrow S p F a b f hf) (cohomologyPower S p F a b f hf)
      (fun n => t ^ n) := by
  have h₁ := primeEntry_unit S p F a b f
  have h₂ := primeEntry_fixed S p F a b f
  have h₃ := primeEntry_smul S p F a b f (fun n => t ^ n) (fun _ => pow_mul t _ p)
  exact twist_boundary S f hf p η hj v (restrictedFinite S p F a b f 1) h₁ φ
    (fun n => t ^ n) (pow_add t) h₂ h₃ he

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
