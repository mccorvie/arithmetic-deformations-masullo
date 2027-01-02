module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantSections
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FiniteTest

/-!
# The change of diagram in complexes

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Pass the comparison between constant diagrams through the degree
zero complex and the choice of injective resolution.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Δ(" C ")" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)

variable {C : Type 2} {D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D]

/-- An isomorphism applied in each term of the complex. -/
@[expose] def changeComplex {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapCochainComplexPlus ≅ G.mapCochainComplexPlus where
  hom := e.hom.mapCochainComplexPlus
  inv := e.inv.mapCochainComplexPlus
  hom_inv_id := by rw [← NatTrans.mapCochainComplexPlus_comp, Iso.hom_inv_id]; simp
  inv_hom_id := by rw [← NatTrans.mapCochainComplexPlus_comp, Iso.inv_hom_id]; simp

/-- The degree zero insertion is compatible with any additive functor. -/
def singleInsert (F : C ⥤ D) [F.Additive] (X : C) :
    (inDegreeZero D).obj (F.obj X) ≅ F.mapCochainComplexPlus.obj ((inDegreeZero C).obj X) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).symm.app X)

theorem singleInsert_zero (F : C ⥤ D) [F.Additive] (X : C) :
    (singleInsert F X).hom.hom.f 0 = 𝟙 (F.obj X) := by
  change ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X).f 0 = _
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  change 𝟙 _ ≫ F.map (𝟙 X) = _
  rw [F.map_id, Category.id_comp]

variable (P : D ⥤ C) [P.Additive]

/-- Diagram change on bounded below complexes. -/
def swapComplex :
    P.mapCochainComplexPlus ⋙ (Δ(C)).mapCochainComplexPlus ≅
      (Δ(D)).mapCochainComplexPlus ⋙ (levelwise P).mapCochainComplexPlus :=
  changeComplex (constantSwap P)

variable [EnoughInjectives C] [EnoughInjectives D]
    [EnoughInjectives (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ D)]

/-- The two ways of putting a map of coefficients into the constant
diagram give the same map of complexes. -/
theorem single_swap {X : C} {Y : D} (a : X ⟶ P.obj Y) :
    (singleInsert Δ(C) X).hom ≫ (Δ(C)).mapCochainComplexPlus.map (singleMap P a) ≫
      (swapComplex P).hom.app ((inDegreeZero D).obj Y) =
    singleMap (levelwise P) (fixedArrow P a) ≫
      (levelwise P).mapCochainComplexPlus.map (singleInsert Δ(D) Y).hom := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : j = 0
  · subst j
    change (singleInsert Δ(C) X).hom.hom.f 0 ≫
        (Δ(C)).map ((singleMap P a).hom.f 0) ≫ (constantSwap P).hom.app Y =
      (singleMap (levelwise P) (fixedArrow P a)).hom.f 0 ≫
        (levelwise P).map ((singleInsert Δ(D) Y).hom.hom.f 0)
    rw [singleInsert_zero, singleMap_zero, singleMap_zero, singleInsert_zero]
    change 𝟙 _ ≫ (Δ(C)).map a ≫ (constantSwap P).hom.app Y =
      fixedArrow P a ≫ (levelwise P).map (𝟙 ((Δ(D)).obj Y))
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    apply NatTrans.ext
    funext n
    exact Category.comp_id a
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 ((Δ(C)).obj X) j hj).eq_of_src _ _

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
