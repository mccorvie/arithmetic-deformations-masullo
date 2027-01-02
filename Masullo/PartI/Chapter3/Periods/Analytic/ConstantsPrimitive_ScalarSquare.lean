module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Transfer

/-!
# Naturality of the scalar comparison on objects

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Towers, tails and finite constant towers all use this square.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable
  {C : Type 2} {D : Type 2} {M : Type 2} {N : Type 2}
  [Category.{1} C] [Category.{1} D] [Category.{1} M] [Category.{1} N]
  [Abelian C] [Abelian D] [Abelian M] [Abelian N]
  [EnoughInjectives C] [EnoughInjectives D]
  (P : D ⥤ C) [P.Additive] (G : C ⥤ M) [G.Additive]
  (H : D ⥤ N) [H.Additive] (W : N ⥤ M) [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]


private theorem single_square {X X' : C} {Y Y' : D} (a : X ⟶ P.obj Y)
    (b : X' ⟶ P.obj Y') (u : X ⟶ X') (v : Y ⟶ Y')
    (w : u ≫ b = a ≫ P.map v) :
    (inDegreeZero C).map u ≫ singleMap P b =
      singleMap P a ≫ P.mapCochainComplexPlus.map ((inDegreeZero D).map v) := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : j = 0
  · subst j
    change ((HomologicalComplex.single C (.up ℤ) 0).map u).f 0 ≫ (singleMap P b).hom.f 0 =
      (singleMap P a).hom.f 0 ≫ P.map (((HomologicalComplex.single D (.up ℤ) 0).map v).f 0)
    rw [HomologicalComplex.single_map_f_self, HomologicalComplex.single_map_f_self,
      singleMap_zero, singleMap_zero]
    change (𝟙 X ≫ u ≫ 𝟙 X') ≫ b = a ≫ P.map (𝟙 Y ≫ v ≫ 𝟙 Y')
    rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id, w]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X j hj).eq_of_src _ _

/-- A square of coefficients gives the square on derived sections. -/
theorem scalarArrow_square (e : P ⋙ G ⟶ H ⋙ W) (h : AcyclicImage P G)
    {X X' : C} {Y Y' : D} (a : X ⟶ P.obj Y) (b : X' ⟶ P.obj Y')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : u ≫ b = a ≫ P.map v) :
    (derivedSections G).map u ≫ scalarArrow P G H W e h b =
      scalarArrow P G H W e h a ≫ W.mapDerivedCategoryPlus.map ((derivedSections H).map v) := by
  have hn := (scalarTransfer P G H W e h).naturality ((inDegreeZero D).map v)
  simp only [Functor.comp_map] at hn
  simp only [scalarArrow, derivedSections, Functor.comp_map, Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, single_square P a b u v w,
    Functor.map_comp, Functor.map_comp, Category.assoc, hn]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
