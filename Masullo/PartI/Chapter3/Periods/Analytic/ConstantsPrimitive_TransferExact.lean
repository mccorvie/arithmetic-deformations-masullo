module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_InjectiveTransfer

/-!
# Exact change of coefficients on derived sections

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The comparison commutes with the given injective resolution. Exactness
of the coefficient functor allows the calculation on injectives to
descend to all bounded below complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable
  {C D M N : Type 2} [Category.{1} C] [Category.{1} D]
  [Category.{1} M] [Category.{1} N]
  [Abelian C] [Abelian D] [Abelian M] [Abelian N]
  [EnoughInjectives C] [EnoughInjectives D]
  (P : D ⥤ C) [P.Additive] (G : C ⥤ M) [G.Additive]
  (H : D ⥤ N) [H.Additive] (W : N ⥤ M) [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]


theorem singleMap_isIso {X : C} {Y : D} (a : X ⟶ P.obj Y) [IsIso a] :
    IsIso (singleMap P a) := by
  suffices IsIso ((CochainComplex.Plus.ι C).map (singleMap P a)) from
    isIso_of_reflects_iso _ (CochainComplex.Plus.ι C)
  change IsIso (singleMap P a).hom
  have h : (singleMap P a).hom =
      (HomologicalComplex.single C (.up ℤ) 0).map a ≫
        (HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).inv.app Y := by
    apply HomologicalComplex.Hom.ext
    funext j
    by_cases hj : j = 0
    · subst j
      rw [singleMap_zero, HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
      change a = (𝟙 X ≫ a ≫ 𝟙 _) ≫ 𝟙 _ ≫ P.map (𝟙 Y)
      rw [P.map_id, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X j hj).eq_of_src _ _
  rw [h]
  exact IsIso.comp_isIso' ((HomologicalComplex.single C (.up ℤ) 0).map_isIso a)
    (inferInstanceAs (IsIso (((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).app Y).inv)))

theorem scalarTransfer_exact [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (e : P ⋙ G ≅ H ⋙ W) (h : AcyclicImage P G) (K : CochainComplex.Plus D) :
    IsIso ((scalarTransfer P G H W e.hom h).app K) := by
  obtain ⟨n,hn⟩ := K.property
  obtain ⟨J,_,j,hj⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have : IsIso (Q.map j) := Localization.inverts Q (CochainComplex.Plus.quasiIso D) _ hj
  have : IsIso (Q.map (P.mapCochainComplexPlus.map j)) := by
    have w := (factors P).hom.naturality j
    simp only [Functor.comp_map] at w
    apply (isIso_comp_right_iff _ ((factors P).hom.app _)).mp
    rw [w]
    infer_instance
  let J' := (InjectiveObject.ι D).mapCochainComplexPlus.obj J
  have hi := transfer_iso_on_injectives P G H W e h J' (fun i => (J.obj.X i).property)
  have w := (scalarTransfer P G H W e.hom h).naturality j
  simp only [Functor.comp_map] at w
  apply (isIso_comp_right_iff _ (W.mapDerivedCategoryPlus.map
    (H.rightDerivedFunctorPlus.map (Q.map j)))).mp
  rw [← w]
  exact IsIso.comp_isIso' (G.rightDerivedFunctorPlus.map_isIso _) hi

theorem scalarArrow_exact [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (e : P ⋙ G ≅ H ⋙ W) (h : AcyclicImage P G)
    {X : C} {Y : D} (a : X ⟶ P.obj Y) [IsIso a] :
    IsIso (scalarArrow P G H W e.hom h a) := by
  have := singleMap_isIso P a
  have hi := scalarTransfer_exact P G H W e h ((inDegreeZero D).obj Y)
  unfold scalarArrow
  exact IsIso.comp_isIso' (G.rightDerivedFunctorPlus.map_isIso (Q.map (singleMap P a))) hi

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
