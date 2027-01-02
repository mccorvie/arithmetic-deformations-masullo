module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ArtinComplex

/-!
# Coordinates on the length-one Witt sheaf

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Take the zeroth Witt coefficient on each object. This identifies
the actual additive section groups with the corresponding groups
of sections of the integral tilt.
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

/-- Length-one coordinates, including the scalar restriction. -/
@[expose] def oneSection (V : (E)ᵒᵖ) :
    (Q).obj.obj V ≃+ F.obj.obj V :=
  (oneEquiv p (F.obj.obj V)).toAddEquiv

/-- The scalar action read in the zeroth coordinate. -/
@[expose] def factorSection (t : A) (V : (E)ᵒᵖ) : F.obj.obj V :=
  oneEquiv p _ (periodAction p F b 1 V t)

theorem oneSection_map {V V' : (E)ᵒᵖ} (g : V ⟶ V') (x : (Q).obj.obj V) :
    oneSection S p F a b f V' ((Q).obj.map g x) =
      (F.obj.map g).hom (oneSection S p F a b f V x) := by
  let y : TruncatedWittVector p 1 (F.obj.obj V) := x
  change oneEquiv p _ (TruncatedWittVector.map 1 (F.obj.map g).hom y) =
    (F.obj.map g).hom (oneEquiv p _ y)
  rw [oneEquiv_apply, oneEquiv_apply, TruncatedWittVector.map_coeff]

theorem oneSection_second (t : A) (n : ℕ) (V : (E)ᵒᵖ) (x : (Q).obj.obj V) :
    oneSection S p F a b f V ((artinComplex S p F a b f t n).g.hom.app V x) =
      oneSection S p F a b f V x ^ p - factorSection S p F b t V ^ (n * (p-1)) *
        oneSection S p F a b f V x := by
  let y : TruncatedWittVector p 1 (F.obj.obj V) := x
  let r := periodAction p F b 1 V
  change oneEquiv p _ (y ^ p - r (t ^ (n * (p-1))) * y) =
    oneEquiv p _ y ^ p - oneEquiv p _ (r t) ^ (n * (p-1)) * oneEquiv p _ y
  rw [map_sub, map_pow, map_mul, map_pow, map_pow]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
