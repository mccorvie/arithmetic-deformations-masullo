module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ArrowComposite
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryRestriction

/-!
# Direct image in the ordinary comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The direct image of the coefficient map is formed over the smaller
coefficient ring before changing scalars.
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


/-- Change the site without changing the coefficient ring. -/
@[expose] def ordinarySite (hP : AcyclicImage P G) {X : C} {Y : E}
    (a : X ⟶ P.obj Y) (i : ℤ) :
    (ordinaryGroups G i).obj X ⟶ (ordinaryGroups (P ⋙ G) i).obj Y :=
  (L(i)).map (ι.map (siteArrow P G (P ⋙ G) (𝟙 _) hP a))

theorem ordinaryMap_comp (e : B ⋙ P ⋙ G ≅ H ⋙ W)
    (hp : AcyclicImage (B ⋙ P) G) (hP : AcyclicImage P G) (hB : AcyclicImage B (P ⋙ G))
    {X : C} {Y : D} (a : X ⟶ P.obj (B.obj Y)) (i : ℤ) :
    ordinaryMap f (B ⋙ P) G H e hp a i = ordinarySite P G hP a i ≫
      ordinaryMap f B (P ⋙ G) H e hB (Y := Y) (𝟙 _) i := by
  unfold ordinaryMap ordinarySite
  erw [scalarArrow_comp P B G H W e.hom hp hP hB, ι.map_comp, Functor.map_comp, Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
