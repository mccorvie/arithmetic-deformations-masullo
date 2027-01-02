module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeBoundary

/-!
# The actual integral Artin–Schreier complexes

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
In degree n of the system, multiply the constant inclusion by the
n-th power of the parameter. The second map subtracts its (p−1)-st
power from Frobenius.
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


theorem primeEntry_zero (t : A) (n : ℕ) :
    (v ≫ β(t ^ n)) ≫ (φ - β(t ^ (n * (p-1)))) = 0 := by
  have h := restricted_smul_add S f W (fun i => t ^ i) (pow_add t)
  have hu := primeEntry_smul S p F a b f (fun i => t ^ i) (fun _ => pow_mul t _ p)
  exact twist_zero v φ (fun i => β(t ^ i)) p h (primeEntry_fixed S p F a b f) hu n

/-- Integral Artin–Schreier complex at level n on the pro-étale site. -/
@[expose] def artinComplex (t : A) (n : ℕ) :
    ShortComplex (Sheaf (ProEtaleSite S) (ModuleCat R : Type 2)) :=
  ShortComplex.mk _ _ (primeEntry_zero S p F a b f t n)

theorem primeExact_iff (t : A) : primeExact S p F a b f t ↔
    ∀ n, (artinComplex S p F a b f t n).ShortExact :=
  ⟨fun h n => h n (primeEntry_zero S p F a b f t n), fun h n _ => h n⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
