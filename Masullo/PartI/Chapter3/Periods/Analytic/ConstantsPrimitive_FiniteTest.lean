module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Passage
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Injectives
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantPair
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittFirst

/-!
# The finite-level annihilator test

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Project the actual comparison to the constant diagrams of its
first two coefficient maps, keeping the change of site and scalar map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow ProEtale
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
local notation "M(" i ")" => (DerivedCategory.Plus.singleFunctor _ 0 ⋙ extendedSectionsH G f p i)
local notation "N(" i ")" => (DerivedCategory.Plus.singleFunctor _ 0 ⋙ reducedSections H p i)
local notation "K" => Functor.const ℕᵒᵖ
local notation "X(" k ")" => Functor.obj (constantSheaf (EtaleSite S) (ModuleCat R : Type 2))
  (via (modPower p k))
local notation "Y(" k ")" => periodTrunc p F a b k


/-- A single coefficient map extended constantly in the tower direction. -/
@[expose] def fixedArrow {B D : Type 2} [Category.{1} B] [Category.{1} D]
    [Abelian B] [Abelian D] (J : D ⥤ B) {U : B} {V : D} (u : U ⟶ J.obj V) :
    (K).obj U ⟶ (levelwise J).obj ((K).obj V) where
  app _ := u
  naturality := by
    intro n m _
    change 𝟙 U ≫ u = u ≫ J.map (𝟙 V)
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The transpose on reduced cohomology for the finite constant-to-Witt
map at precision k, with the same functors on both sides. -/
@[expose] def finiteTest (hf : f.Flat) (i : ℤ) (k : ℕ) :
    (M(i)).obj ((K).obj X(k)) ⟶ (N(i)).obj ((K).obj Y(k)) := by
  have := pushInj S f hf
  exact towerMap f p i P G H (𝟙 _) hf (acyclicImage_inj _ _)
    (fixedArrow P (restrictedFinite S p F a b f k))

/-- On towers of the actual coefficient sheaves it suffices to test the
kernel at exponent one and cokernel at exponent two. -/
theorem finiteTest_suffices (hf : f.Flat) (hF : ∀ V, PerfectRing (F.obj.obj V) p)
    (i : ℤ) (x : A)
    (h₁ : ∀ m, finiteTest S p F a b f hf i 1 m = 0 → x • m = 0)
    (h₂ : ∀ n, ∃ m, finiteTest S p F a b f hf i 2 m = x • n) :
    have := pushInj S f hf
    killsDefect x (towerMap f p i P G H (𝟙 _) hf (acyclicImage_inj _ _)
      (restrictedTower S p F a b f)) := by
  have := pushInj S f hf
  have := levelGlobal_injective S R
  have := levelDirect_injective S A
  exact towerMap_of_finite f p i P G H (𝟙 _) hf (acyclicImage_inj _ _)
    (restrictedTower S p F a b f) (Finite.constantTower_pair p S)
    (Trunc.periodTower_first S p F a b hF) x h₁ h₂

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
