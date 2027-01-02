module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_SingleMap
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_GroupsLinear
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantTest

/-!
# The comparison through the unit on cohomology

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The cochain calculation recovers the precise ordinary cohomology map
after the scalar adjunction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Pretriangulated ConstantsArrow DerivedCategory.Plus
open Stacks.DerivedIndexing
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D] (P : D ⥤ C) [P.Additive]
local notation "I(" C ")" => DerivedCategory.Plus.singleFunctor C 0

variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} S) [H.Additive]

local notation "MR" => (ModuleCat R : Type 2)
local notation "MS" => (ModuleCat S : Type 2)
local notation "L" => (ModuleCat.extendScalars f : MR ⥤ MS)
local notation "W" => (ModuleCat.restrictScalars f : MS ⥤ MR)

variable (i : ℤ)
local notation "V" => (Q ⋙ groups H i)
local notation "T" => (P.mapCochainComplexPlus ⋙ Q ⋙ groups G i)
local notation "B" => (ι ⋙ DerivedCategory.homologyFunctor MR i)

variable {X : C} {Y : D}

theorem ordinary_on_groups (e : P ⋙ G ≅ H ⋙ W) (h : AcyclicImage P G) (a : X ⟶ P.obj Y) :
    plainTranspose f i (ordinaryComparison f P G H e h a) =
      ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).symm
        ((groups G i).map (Q.map (singleMap P a)) ≫
          (scalarOnGroups P f G H i e h).app ((inDegreeZero D).obj Y)) := by
  unfold plainTranspose ordinaryComparison scalarArrow
  erw [ι.map_comp, (DerivedCategory.homologyFunctor MR i).map_comp, Category.assoc]
  rfl

theorem unit_on_groups (d : P.rightDerivedFunctorPlus ⋙ groups G i ≅ groups H i ⋙ W)
    (a : X ⟶ P.obj Y) :
    onModules f P.rightDerivedFunctorPlus (groups G i) (groups H i) d (directToDerived P a) =
      ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).symm
        ((groups G i).map (Q.map (singleMap P a)) ≫
          (unitOnGroups P f G H i d).app ((inDegreeZero D).obj Y)) := by
  unfold onModules
  erw [directToDerived_eq, (groups G i).map_comp, Category.assoc]
  rfl

/-- The two cohomology maps have the same source and agree after an
automorphism of their common target over S. -/
theorem ordinary_unit_iso [Linear S D] [H.Linear S] (e : P ⋙ G ≅ H ⋙ W)
    (h : AcyclicImage P G) (d : P.rightDerivedFunctorPlus ⋙ groups G i ≅ groups H i ⋙ W)
    (a : X ⟶ P.obj Y) :
    ∃ u : (groups H i).obj ((I(D)).obj Y) ≅ (groups H i).obj ((I(D)).obj Y),
      plainTranspose f i (ordinaryComparison f P G H e h a) ≫ u.hom =
        onModules f P.rightDerivedFunctorPlus (groups G i) (groups H i) d (directToDerived P a) := by
  obtain ⟨u,hu⟩ := transfers_iso P f G H i e h d ((inDegreeZero D).obj Y)
  refine ⟨u, ?_⟩
  erw [ordinary_on_groups, unit_on_groups, ← Adjunction.homEquiv_naturality_right_symm,
    Category.assoc, hu]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
