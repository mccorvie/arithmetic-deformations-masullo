module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OneConstants
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantSerreClass

/-!
# Injectivity of the twisted constant inclusion

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Reduce injectivity on all sections to detection of integer residues
on objects where the empty sieve does not cover.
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
local notation "U₀" => op (Functor.obj (ν S) (⊤_ C))
local notation "M" => via (modPower p 1)
local notation "η" => constantUnit S M


open TruncatedWittVector

local notation "Q" => (Functor.obj B W)
local notation "E" => ObjectProperty.FullSubcategory (objects S)
local notation "j" => primeEntry S p F a b f
local notation "k(" V ")" => oneSection S p F a b f V
local notation "T(" t "," V ")" => factorSection S p F b t V
local notation "D(" t "," n ")" => artinComplex S p F a b f t n


private theorem int_representative (x : ULift.{1} (ZMod (p ^ 1))) :
    ∃ z : ℤ, (z : ULift.{1} (ZMod (p ^ 1))) = x := by
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective x.down
  exact ⟨z, ULift.ext hz⟩

private theorem int_zero {z : ℤ} (hz : (z : ZMod p) = 0) :
    (z : ULift.{1} (ZMod (p ^ 1))) = 0 := by
  apply ULift.ext
  change (z : ZMod (p ^ 1)) = 0
  rwa [pow_one]

theorem oneSection_mono (t : A) (n : ℕ)
    (hi : ∀ (V : E) (z : ℤ), T(t,op V) ^ n * z = 0 →
      (z : ZMod p) = 0 ∨ (⊥ : Sieve V) ∈ ProEtaleSite S V)
    (U : E) : Function.Injective ((D(t,n)).f.hom.app (op U)) := by
  have : (ProEtaleSite S).WEqualsLocallyBijective (ModuleCat.{1} R) :=
    Stacks.ConstantSheaf.wEqualsLocallyBijective_moduleCat.{0,1,1} (ProEtaleSite S) R
  refine constant_injective (X := M) (F := Q) (D(t,n)).f ?_ U
  intro V x h
  obtain ⟨z,rfl⟩ := int_representative p x
  have hz := congrArg (k(op V)) h
  erw [oneSection_first, map_zero] at hz
  exact (hi V z hz).imp_left (fun h' => int_zero p h')

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
