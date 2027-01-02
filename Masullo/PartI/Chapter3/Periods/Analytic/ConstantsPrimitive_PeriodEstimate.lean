module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TowerEstimate
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerOnGroups
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Injectives
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittFirst

/-!
# First-level estimate for Witt sheaves

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply the tower argument to the actual Witt transition and derived
global sections on the pro-étale site.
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
      (wittSheaf p F).obj)

attribute [local instance] ConstantsArrow.enoughSheaves
local notation "W" => periodTower S p F a b
local notation "G" => (directImage S A ⋙ global S A)
local notation "H(" i ")" => DerivedCategory.homologyFunctor (ModuleCat A : Type 2) i


theorem period_estimate (hF : ∀ V, PerfectRing (F.obj.obj V) p)
    (t : A) (B : ℤ → ModuleCat.{1} A)
    (h : ∀ i, powerFactor t ((H(i)).obj (DerivedCategory.Plus.ι.obj
          ((RlimModules A).obj ((derivedSections (levelwise G)).obj W)))) (B i))
    (hf : ∀ i, finitePair (p : A) (B i)) (i : ℤ) :
    finiteApproximation t (periodPrimeGroup S p F a b i) := by
  have := levelDirect_injective S A
  exact tower_first_bound G W p t (Trunc.periodTower_first S p F a b hF) i
    (finiteApproximation_of_factor _ (h i) (hf i).1)
    (torsionApproximation_of_factor _ _ (h (i+1)) (hf (i+1)).2)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
