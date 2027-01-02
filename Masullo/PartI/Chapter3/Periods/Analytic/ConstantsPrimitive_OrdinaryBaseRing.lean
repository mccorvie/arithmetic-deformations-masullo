module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryRestriction

/-!
# Restriction of scalars for ordinary cohomology

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the natural comparison on the identity of each underlying
coefficient object. Multiplication by a scalar in the larger ring
is a morphism of coefficient objects.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)
    (P : D ⥤ C) [P.Additive]
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} A) [H.Additive]

local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat A : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "L(" i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
local notation "T(" i ")" => DerivedCategory.homologyFunctor (ModuleCat A : Type 2) i

variable [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (e : P ⋙ G ≅ H ⋙ ModuleCat.restrictScalars.{1} f)


/-- The cohomology isomorphism for restriction of scalars. -/
@[expose] def ordinaryBaseIso (h : AcyclicImage P G) (Y : D) (i : ℤ)
    :
    (ordinaryGroups G i).obj (P.obj Y) ≅ (W).obj ((ordinaryGroups H i).obj Y) := by
  have := ordinaryMap_iso f P G H e h (Y := Y) (𝟙 (P.obj Y)) i
  exact asIso (ordinaryMap f P G H e h (Y := Y) (𝟙 _) i)

theorem ordinaryBaseIso_natural (h : AcyclicImage P G) (Y : D) (i : ℤ)
    {Z : D} (v : Y ⟶ Z) :
    (ordinaryGroups G i).map (P.map v) ≫ (ordinaryBaseIso f P G H e h Z i).hom =
      (ordinaryBaseIso f P G H e h Y i).hom ≫ (W).map ((ordinaryGroups H i).map v) :=
  ordinaryMap_square f P G H e h (𝟙 _) (𝟙 _) (P.map v) v
    (by rw [Category.comp_id, Category.id_comp]) i

theorem ordinaryBaseIso_smul (h : AcyclicImage P G) (Y : D) (i : ℤ)
    [Linear A D] [H.Linear A] (a : A) :
    (ordinaryGroups G i).map (P.map (a • 𝟙 Y)) ≫ (ordinaryBaseIso f P G H e h Y i).hom =
      (ordinaryBaseIso f P G H e h Y i).hom ≫ (W).map (a • 𝟙 ((ordinaryGroups H i).obj Y)) := by
  have := ordinaryGroups_linear H i
  rw [ordinaryBaseIso_natural, Functor.map_smul, CategoryTheory.Functor.map_id]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
