module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DerivedTower
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactIdentityComparison

/-!
# Derived inverse limit of a constant diagram

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Take the two right derived functors in sequence. The ordinary
adjunction unit identifies their composite with the identity.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Δ(" C ")" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)

local notation "M(" R ")" => (ModuleCat R : Type 2)

/-- The derived inverse limit eliminates a constant complex of modules,
naturally on the bounded below derived category. -/
def constantLimitIso (R : Type 1) [CommRing R] :
    (Δ(M(R))).mapDerivedCategoryPlus ⋙ RlimModules R ≅ 𝟭 _ := by
  let L : (ℕᵒᵖ ⥤ M(R)) ⥤ M(R) := lim
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  have : (Δ(M(R))).PreservesInjectiveObjects := const_preserves_injectives M(R)
  have : PreservesFiniteLimits Δ(M(R)) := ⟨by intros; infer_instance⟩
  have : PreservesFiniteColimits Δ(M(R)) := ⟨by intros; infer_instance⟩
  let e : Δ(M(R)) ⋙ L ≅ 𝟭 M(R) := (asIso constLimAdj.unit).symm
  exact Functor.isoWhiskerRight
    (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus (Δ(M(R)))).symm L.rightDerivedFunctorPlus ≪≫
    (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (Δ(M(R))) L
      (fun I h => Functor.rightAcyclic_obj_of_preservesInjectiveObjects _ _ I h)).symm ≪≫
    Functor.rightDerivedFunctorPlusIdIsoOf _ e

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
