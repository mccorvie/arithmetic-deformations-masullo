module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TowerGroups
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TailSequence

/-!
# An integral estimate at the first level of a tower

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The transition from the shifted tower is invertible on derived limits.
Only the designated first exact sequence of the tower is required.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open ConstantsArrow TiltedCech Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
    {R : Type 1} [CommRing R] (G : C ⥤ ModuleCat.{1} R) [G.Additive]

local notation "T" => (ℕᵒᵖ ⥤ C)
local notation "I" => Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "H(" i ")" => homologyFunctor (ModuleCat R : Type 2) i
local notation "limR" => (lim : (ℕᵒᵖ ⥤ (ModuleCat R : Type 2)) ⥤ (ModuleCat R : Type 2))



variable [EnoughInjectives C]

/-- Cohomology of a tower concentrated in degree zero. -/
@[expose] def integralTowerGroup (X : ℕᵒᵖ ⥤ C) (i : ℤ) : ModuleCat.{1} R :=
  (I ⋙ towerGroups G i).obj X

/-- Approximate the first level from the cohomology of the whole tower. -/
theorem tower_first_bound [(levelwise G).PreservesInjectiveObjects]
    (X : ℕᵒᵖ ⥤ C) (p : ℕ) (t : R) (h : exactFirst p X) (i : ℤ)
    (hf : finiteApproximation t (integralTowerGroup G X i))
    (ht : torsionApproximation t (p : R) (integralTowerGroup G X (i+1))) :
    finiteApproximation t ((ordinaryGroups G i).obj (X.obj (op 1))) := by
  rcases h with ⟨a,ha,he,hv⟩
  have := towerGroups_transition G i X
  have := towerGroups_transition G (i+1) X
  have := towerGroups_homological G i
  have := towerGroups_homological G (i+1)
  refine finiteApproximation_iso t (towerGroups_fixed G i (X.obj (op 1))) ?_
  exact boundary_estimate (towerGroups G i) (towerGroups G (i+1)) (towerGroupsShift G i)
    (S := ShortComplex.mk a _ ha) t p (transition X) he hv hf ht

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
