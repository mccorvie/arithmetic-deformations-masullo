module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TwistMono
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_LocalExact

/-!
# The local criterion in tilt coordinates

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The three section tests give exactness of the actual complex, with
the prescribed comparison on the first term.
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


theorem twist_exact (t : A) (n : ℕ)
    (hi : ∀ (V : E) (z : ℤ), T(t,op V) ^ n * z = 0 →
      (z : ZMod p) = 0 ∨ (⊥ : Sieve V) ∈ ProEtaleSite S V)
    (hg : ∀ (U : E) (y : F.obj.obj (op U)), ∃ R' ∈ ProEtaleSite S U,
      ∀ ⦃V : E⦄ (g : V ⟶ U), R' g → ∃ x : F.obj.obj (op V),
        x ^ p - T(t,op V) ^ (n * (p-1)) * x = (F.obj.map g.op).hom y)
    (hk : ∀ (U : E) (x : F.obj.obj (op U)), x ^ p - T(t,op U) ^ (n * (p-1)) * x = 0 →
      ∃ R' ∈ ProEtaleSite S U, ∀ ⦃V : E⦄ (g : V ⟶ U), R' g →
        ∃ z : ℤ, T(t,op V) ^ n * z = (F.obj.map g.op).hom x) :
    (D(t,n)).ShortExact := by
  refine short_of_local _ (oneSection_mono S p F a b f t n hi) ?_ ?_
  · intro U y
    obtain ⟨R',hR,hl⟩ := hg U (k(op U) y)
    refine ⟨R',hR,?_⟩
    intro V g h
    obtain ⟨x,hx⟩ := hl g h
    refine ⟨(k(op V)).symm x, (k(op V)).injective ?_⟩
    erw [oneSection_second, AddEquiv.apply_symm_apply, oneSection_map]
    exact hx
  · intro U x hx
    have h := congrArg (k(op U)) hx
    erw [oneSection_second, map_zero] at h
    obtain ⟨R',hR,hl⟩ := hk U (k(op U) x) h
    refine ⟨R',hR,?_⟩
    intro V g h'
    obtain ⟨z,hz⟩ := hl g h'
    refine ⟨constSection (ProEtaleSite S) M V (z : ULift.{1} (ZMod (p ^ 1))),
      (k(op V)).injective ?_⟩
    erw [oneSection_first, oneSection_map]
    exact hz

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
