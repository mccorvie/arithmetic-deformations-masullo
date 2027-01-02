module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySite

/-!
# Naturality for the direct image comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Allow a morphism over the smaller ring alone. In particular the
coefficient endomorphism can be semilinear over the larger ring.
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


private theorem single_post {X : C} {Y Z : E} (a : X ⟶ P.obj Y) (v : Y ⟶ Z) :
    singleMap P (a ≫ P.map v) = singleMap P a ≫ P.mapCochainComplexPlus.map
      ((inDegreeZero E).map v) := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : j = 0
  · subst j
    change (singleMap P (a ≫ P.map v)).hom.f 0 =
      (singleMap P a).hom.f 0 ≫ P.map (((HomologicalComplex.single E (.up ℤ) 0).map v).f 0)
    rw [singleMap_zero, singleMap_zero, HomologicalComplex.single_map_f_self]
    change a ≫ P.map v = a ≫ P.map (𝟙 Y ≫ v ≫ 𝟙 Z)
    rw [Category.id_comp, Category.comp_id]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X j hj).eq_of_src _ _

theorem ordinarySite_post (hP : AcyclicImage P G) {X : C} {Y Z : E}
    (a : X ⟶ P.obj Y) (v : Y ⟶ Z) (i : ℤ) :
    ordinarySite P G hP (a ≫ P.map v) i =
      ordinarySite P G hP a i ≫ (ordinaryGroups (P ⋙ G) i).map v := by
  have hn := (siteTransfer P G (P ⋙ G) (𝟙 _) hP).naturality ((inDegreeZero E).map v)
  simp only [Functor.comp_map] at hn
  unfold ordinarySite siteArrow
  erw [single_post, Q.map_comp, G.rightDerivedFunctorPlus.map_comp, Category.assoc, hn,
    ← Category.assoc, ι.map_comp, Functor.map_comp]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
