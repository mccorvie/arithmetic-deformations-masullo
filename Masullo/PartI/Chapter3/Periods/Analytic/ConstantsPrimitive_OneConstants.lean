module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OneSections
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_EntryEvaluation

/-!
# Coordinates of the inclusion of constants

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The canonical constant section maps to the corresponding integer
in the coordinate ring. Twisting multiplies that integer by exactly
the prescribed denominator.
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


theorem oneSection_entry (V : E) (z : ℤ) :
    k(op V) ((j).hom.app (op V) (constSection (ProEtaleSite S) M V
      (z : ULift.{1} (ZMod (p ^ 1))))) = (z : F.obj.obj (op V)) := by
  have h := constSection_comp (terminal_image S) j V
  erw [primeEntry, Equiv.apply_symm_apply] at h
  let x := (z : ULift.{1} (ZMod (p ^ 1)))
  have h' : (j).hom.app (op V) (constSection (ProEtaleSite S) M V x) =
      (Q).obj.map ((terminal_image S).from V).op (restrictedSections p F a b f 1 U₀ x) :=
    ConcreteCategory.congr_hom h x
  rw [h', oneSection_map]
  change (F.obj.map ((terminal_image S).from V).op).hom
    (oneEquiv p _ (finiteScalar p 1 (a U₀) (z : ULift.{1} (ZMod (p ^ 1))))) = _
  rw [map_intCast, map_intCast, map_intCast]

theorem oneSection_first (t : A) (n : ℕ) (V : E) (z : ℤ) :
    k(op V) ((D(t,n)).f.hom.app (op V) (constSection (ProEtaleSite S) M V
      (z : ULift.{1} (ZMod (p ^ 1))))) = T(t,op V) ^ n * z := by
  let x := (j).hom.app (op V) (constSection (ProEtaleSite S) M V
    (z : ULift.{1} (ZMod (p ^ 1))))
  let y : TruncatedWittVector p 1 (F.obj.obj (op V)) := x
  let r := periodAction p F b 1 (op V)
  have h : oneEquiv p _ y = z := oneSection_entry S p F a b f V z
  change oneEquiv p _ (r (t ^ n) * y) = oneEquiv p _ (r t) ^ n * z
  rw [map_mul, map_pow, map_pow, h]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
