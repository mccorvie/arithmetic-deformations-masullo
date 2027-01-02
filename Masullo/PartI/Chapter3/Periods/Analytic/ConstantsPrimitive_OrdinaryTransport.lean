module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryBaseRing

/-!
# Transporting an endomorphism over the smaller ring

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A map on the restricted sheaf can act on the underlying additive group
of the cohomology of the original sheaf without being linear over the
larger ring.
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



/-- The endomorphism on the restricted cohomology module. -/
@[expose] def ordinaryUnderlying (h : AcyclicImage P G) (Y : D) (i : ℤ)
    (u : P.obj Y ⟶ P.obj Y) : (W).obj ((ordinaryGroups H i).obj Y) ⟶ (W).obj ((ordinaryGroups H i).obj Y) :=
  (ordinaryBaseIso f P G H e h Y i).inv ≫ (ordinaryGroups G i).map u ≫ (ordinaryBaseIso f P G H e h Y i).hom

theorem ordinaryUnderlying_eq (h : AcyclicImage P G) (Y : D) (i : ℤ)
    (u : P.obj Y ⟶ P.obj Y) :
    (ordinaryBaseIso f P G H e h Y i).hom ≫ ordinaryUnderlying f P G H e h Y i u = (ordinaryGroups G i).map u ≫ (ordinaryBaseIso f P G H e h Y i).hom := by
  rw [ordinaryUnderlying, Iso.hom_inv_id_assoc]

theorem ordinaryUnderlying_iso (h : AcyclicImage P G) (Y : D) (i : ℤ)
    (u : P.obj Y ⟶ P.obj Y) [IsIso u] :
    IsIso (ordinaryUnderlying f P G H e h Y i u) := by
  unfold ordinaryUnderlying
  infer_instance

/-- The induced additive operation on the original cohomology module. -/
@[expose] def ordinaryAction (h : AcyclicImage P G) (Y : D) (i : ℤ)
    (u : P.obj Y ⟶ P.obj Y) : ((ordinaryGroups H i).obj Y) →+ ((ordinaryGroups H i).obj Y) :=
  (ordinaryUnderlying f P G H e h Y i u).hom.toAddMonoidHom

theorem ordinaryAction_hom (h : AcyclicImage P G) (Y : D) (i : ℤ)
    (u : P.obj Y ⟶ P.obj Y) (x : (ordinaryGroups G i).obj (P.obj Y)) :
    ordinaryAction f P G H e h Y i u ((ordinaryBaseIso f P G H e h Y i).hom x) = (ordinaryBaseIso f P G H e h Y i).hom ((ordinaryGroups G i).map u x) :=
  ConcreteCategory.congr_hom (ordinaryUnderlying_eq f P G H e h Y i u) x

theorem ordinaryAction_injective (h : AcyclicImage P G) (Y : D) (i : ℤ)
    (u : P.obj Y ⟶ P.obj Y) [IsIso u] :
    Function.Injective (ordinaryAction f P G H e h Y i u) := by
  have := ordinaryUnderlying_iso f P G H e h Y i u
  exact (ConcreteCategory.bijective_of_isIso (ordinaryUnderlying f P G H e h Y i u)).1

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
