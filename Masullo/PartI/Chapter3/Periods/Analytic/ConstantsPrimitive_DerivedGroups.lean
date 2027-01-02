module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_UnitTriangle

/-!
# Comparisons at all cohomological degrees

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Pass through a shift by transporting the choice of comparison
isomorphism and changing the degree of both cohomological functors.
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

/-- Cohomology of the bounded below derived functor. -/
@[expose] def groups (i : ℤ) : DerivedCategory.Plus C ⥤ ModuleCat.{1} R :=
  G.rightDerivedFunctorPlus ⋙ ι ⋙ DerivedCategory.homologyFunctor MR i

theorem groups_homological (i : ℤ) : (groups G i).IsHomological := by
  unfold groups
  infer_instance

theorem extension_homological (hf : f.Flat) (i : ℤ) : (groups G i ⋙ L).IsHomological := by
  let E := ModuleCat.extendScalars.{1,1,1} f
  have : E.Additive := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).left_adjoint_additive
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).isLeftAdjoint
  have : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have := groups_homological G i
  exact { exact := fun T hT => ((groups G i).map_distinguished_exact T hT).map E }

/-- Shift in the argument of the right derived functor. -/
def groupsShift (n i : ℤ) :
    shiftFunctor (DerivedCategory.Plus C) n ⋙ groups G i ≅ groups G (i+n) :=
  Functor.isoWhiskerRight ((G.rightDerivedFunctorPlus ⋙ ι).commShiftIso n)
    (DerivedCategory.homologyFunctor MR i) ≪≫
  Functor.isoWhiskerLeft (G.rightDerivedFunctorPlus ⋙ ι)
    ((DerivedCategory.homologyFunctor MR 0).shiftIso n i (i+n) (add_comm _ _))

/-- The annihilator property is stable under shifting the arrow, with
the target compared to the derived direct image of the shift. -/
theorem groups_shift_test (I : Set S)
    {X : DerivedCategory.Plus C} {Y : DerivedCategory.Plus D}
    (a : X ⟶ P.rightDerivedFunctorPlus.obj Y)
    (h : ∀ i : ℤ, almostAt f P.rightDerivedFunctorPlus (groups G i) (groups H i) I a)
    (n i : ℤ) :
    almostAt f P.rightDerivedFunctorPlus (groups G i) (groups H i) I
      (a⟦n⟧' ≫ (P.rightDerivedFunctorPlus.commShiftIso n).inv.app Y) :=
  almostAt_shift f P.rightDerivedFunctorPlus (groups G i) (groups H i)
    (shiftFunctor _ n) (shiftFunctor _ n) (groups G (i+n)) (groups H (i+n))
    (P.rightDerivedFunctorPlus.commShiftIso n).symm (groupsShift G n i)
    (groupsShift H n i) I a (h (i+n))

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
