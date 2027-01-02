module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySiteNaturality
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryTransport

/-!
# Constants are fixed after transporting an endomorphism

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the direct image comparison over the smaller coefficient ring
to prove fixedness on the original comparison, including its chosen
change of coefficients.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D E : Type 2} [Category.{1} E] [Abelian E] [EnoughInjectives E]
    [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)
    (P : E ⥤ C) [P.Additive] (B : D ⥤ E) [B.Additive]
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} A) [H.Additive]

local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat A : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "L(" i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
local notation "T(" i ")" => DerivedCategory.homologyFunctor (ModuleCat A : Type 2) i

variable [PreservesFiniteLimits B] [PreservesFiniteColimits B]
    (e : B ⋙ P ⋙ G ≅ H ⋙ ModuleCat.restrictScalars.{1} f)




theorem ordinaryMap_base
    (hp : AcyclicImage (B ⋙ P) G) (hP : AcyclicImage P G) (hB : AcyclicImage B (P ⋙ G))
    {X : C} {Y : D} (a : X ⟶ P.obj (B.obj Y)) (i : ℤ) :
    ordinaryMap f (B ⋙ P) G H e hp a i = ordinarySite P G hP a i ≫ (ordinaryBaseIso f B (P ⋙ G) H e hB Y i).hom :=
  ordinaryMap_comp f P B G H e hp hP hB a i

theorem ordinaryMap_fixed
    (hp : AcyclicImage (B ⋙ P) G) (hP : AcyclicImage P G) (hB : AcyclicImage B (P ⋙ G))
    {X : C} {Y : D} (a : X ⟶ P.obj (B.obj Y)) (i : ℤ) (u : B.obj Y ⟶ B.obj Y) (hu : a ≫ P.map u = a)
    (x : (ordinaryGroups G i).obj X) :
    ordinaryAction f B (P ⋙ G) H e hB Y i u (ordinaryMap f (B ⋙ P) G H e hp a i x) =
      (ordinaryMap f (B ⋙ P) G H e hp a i x : (ordinaryGroups H i).obj Y) := by
  have hh := ordinarySite_post P G hP a u i
  rw [hu] at hh
  erw [ordinaryMap_base f P B G H e hp hP hB, ConcreteCategory.comp_apply,
    ordinaryAction_hom]
  exact congrArg (ordinaryBaseIso f B (P ⋙ G) H e hB Y i).hom (ConcreteCategory.congr_hom hh.symm x)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
