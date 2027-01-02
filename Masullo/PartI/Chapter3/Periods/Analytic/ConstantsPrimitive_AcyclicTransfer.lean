module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_AcyclicSite

/-!
# The specified site map for an acyclic direct image

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Pass to an injective resolution using naturality. Only acyclicity
of the image-side coefficient object and invertibility of its unit
are required.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable
  {C D M : Type 2} [Category.{1} C] [Category.{1} D]
  [Category.{1} M]
  [Abelian C] [Abelian D] [Abelian M]
  [EnoughInjectives C] [EnoughInjectives D]
  (P : D ⥤ C) [P.Additive] (G : C ⥤ M) [G.Additive]


theorem siteTransfer_acyclic (h : AcyclicImage P G) (K : CochainComplex.Plus D)
    (hK : ∀ n, P.rightAcyclic (K.obj.X n)) :
    IsIso ((siteTransfer P G (P ⋙ G) (𝟙 _) h).app K) := by
  obtain ⟨n,hn⟩ := K.property
  obtain ⟨J,_,j,hj⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have : IsIso (Q.map j) := Localization.inverts Q (CochainComplex.Plus.quasiIso D) _ hj
  let J' := (InjectiveObject.ι D).mapCochainComplexPlus.obj J
  have hJ (i : ℤ) : Injective (J'.obj.X i) := (J.obj.X i).property
  have := directImage_good_map P j hK fun i => by
    have := hJ i
    exact P.rightAcyclic_of_injective _
  have hi := siteTransfer_good P G h J' (fun i => h _ (hJ i)) (fun i => by
    have := hJ i
    exact (P ⋙ G).rightAcyclic_of_injective _)
  have w := (siteTransfer P G (P ⋙ G) (𝟙 _) h).naturality j
  simp only [Functor.comp_map] at w
  apply (isIso_comp_right_iff _ ((P ⋙ G).rightDerivedFunctorPlus.map (Q.map j))).mp
  rw [← w]
  exact IsIso.comp_isIso' (G.rightDerivedFunctorPlus.map_isIso _) hi

theorem single_acyclic (Y : D) (hy : P.rightAcyclic Y) (n : ℤ) :
    P.rightAcyclic (((inDegreeZero D).obj Y).obj.X n) := by
  by_cases hn : n = 0
  · subst n
    exact hy
  have : Injective (((inDegreeZero D).obj Y).obj.X n) :=
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Y n hn).injective
  exact P.rightAcyclic_of_injective _

theorem siteArrow_acyclic (h : AcyclicImage P G) {X : C} {Y : D}
    (a : X ⟶ P.obj Y) [IsIso a] (hy : P.rightAcyclic Y) :
    IsIso (siteArrow P G (P ⋙ G) (𝟙 _) h a) := by
  have := singleMap_isIso P a
  have hi := siteTransfer_acyclic P G h _ (single_acyclic P Y hy)
  unfold siteArrow
  exact IsIso.comp_isIso' (G.rightDerivedFunctorPlus.map_isIso (Q.map (singleMap P a))) hi

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
