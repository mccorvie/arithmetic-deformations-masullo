module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FiniteTest

/-!
# The finite test before choosing an analytic model

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply the finite criterion before substituting the analytic site of
an individual model.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow ProEtale DerivedCategory.Plus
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

/-- The two conditions on constantly extended finite levels. -/
@[expose] def finiteCriterion (hf : f.Flat) (i : ℤ) (x : A) : Prop :=
  (∀ m, finiteTest S p F a b f hf i 1 m = 0 → x • m = 0) ∧
    ∀ n, ∃ m, finiteTest S p F a b f hf i 2 m = x • n

/-- The same conclusion presented directly over the arrow on sections. -/
theorem finiteCriterion_suffices (hf : f.Flat) (hF : ∀ V, PerfectRing (F.obj.obj V) p)
    (i : ℤ) (x : A) (h : finiteCriterion S p F a b f hf i x) :
    killsDefect x
      (((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).symm
        (reducedLinearMap f p i
          (ι.map ((RlimModules R).map (sectionsArrow S p F a b f hf) ≫
            (restrictLimit f hf).hom.app _)))) :=
  finiteTest_suffices S p F a b f hf hF i x h.1 h.2

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
