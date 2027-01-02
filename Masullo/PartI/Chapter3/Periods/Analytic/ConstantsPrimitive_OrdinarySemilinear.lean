module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryTransport

/-!
# Semilinearity on ordinary cohomology

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Check the scalar law on the coefficient object. Naturality for scalar
endomorphisms gives the law for cohomology after transport.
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



variable [Linear A D] [H.Linear A]

theorem ordinaryBaseIso_smul_apply (h : AcyclicImage P G) (Y : D) (i : ℤ)
    (a : A) (x : (ordinaryGroups G i).obj (P.obj Y)) :
    ((ordinaryBaseIso f P G H e h Y i).hom ((ordinaryGroups G i).map (P.map (a • 𝟙 Y)) x) : ((ordinaryGroups H i).obj Y)) = a • ((ordinaryBaseIso f P G H e h Y i).hom x : ((ordinaryGroups H i).obj Y)) :=
  ConcreteCategory.congr_hom (ordinaryBaseIso_smul f P G H e h Y i a) x

theorem ordinaryAction_smul (h : AcyclicImage P G) (Y : D) (i : ℤ)
    (u : P.obj Y ⟶ P.obj Y) (σ : A →+* A)
    (hu : ∀ a : A, P.map (a • 𝟙 Y) ≫ u = u ≫ P.map (σ a • 𝟙 Y))
    (a : A) (y : ((ordinaryGroups H i).obj Y)) :
    ordinaryAction f P G H e h Y i u (a • y) =
      σ a • ordinaryAction f P G H e h Y i u y := by
  obtain ⟨x,hx⟩ := (ConcreteCategory.bijective_of_isIso (ordinaryBaseIso f P G H e h Y i).hom).2 y
  have hx' : ((ordinaryBaseIso f P G H e h Y i).hom x : ((ordinaryGroups H i).obj Y)) = y := hx
  erw [← hx', ← ordinaryBaseIso_smul_apply f P G H e h Y i a x,
    ordinaryAction_hom, ordinaryAction_hom, ← ordinaryBaseIso_smul_apply]
  have ht := congrArg (ordinaryGroups G i).map (hu a)
  rw [Functor.map_comp, Functor.map_comp] at ht
  exact congrArg (ordinaryBaseIso f P G H e h Y i).hom (ConcreteCategory.congr_hom ht x)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
