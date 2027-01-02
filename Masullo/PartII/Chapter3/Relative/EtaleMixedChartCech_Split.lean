module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedContraction
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray

/-!
# Descent after restricting to one member of a cover

On a test lying in a fixed member, adjoining this member to a face
induces isomorphisms. The augmentation then computes ordinary sections
and the diagram is acyclic for the limit.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits DerivedCategory HomologicalComplex
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [SmallCategory J] {V : J} {H : J ⥤ J}
  (p : 𝟭 J ⟶ H) (q : (Functor.const J).obj V ⟶ H)

section Ordinary

variable {C : Type*} [Category* C] {E : J ⥤ C} [HasLimit E]

include q in
/-- A cover with a distinguished vertex computes the augmentation when
adjoining the vertex acts invertibly and the augmentation there is invertible. -/
theorem split_limit (c : Cone E) (hp : ∀ j, IsIso (E.map (p.app j)))
    (hv : IsIso (c.π.app V)) : IsIso (limit.lift E c) := by
  refine ⟨limit.π E V ≫ inv (c.π.app V), ?_, ?_⟩
  · rw [← Category.assoc, limit.lift_π, IsIso.hom_inv_id]
  · refine limit.hom_ext fun j ↦ ?_
    have := hp j
    have hvj : c.π.app V ≫ E.map (q.app j) = c.π.app (H.obj j) := c.w (q.app j)
    have hw : limit.π E V ≫ E.map (q.app j) = limit.π E (H.obj j) := limit.w E (q.app j)
    rw [Category.assoc, limit.lift_π, ← cancel_mono (E.map (p.app j)), Category.assoc,
      c.w, ← hvj, Category.assoc, IsIso.inv_hom_id_assoc, hw, Category.id_comp]
    exact (limit.w E (p.app j)).symm

end Ordinary

variable {R : Type u} [CommRing R]

private def singleComplex (E : J ⥤ ModuleCat.{u} R) :
    CochainComplex.Plus (J ⥤ ModuleCat.{u} R) :=
  ⟨(CochainComplex.singleFunctor _ 0).obj E, 0, inferInstance⟩

private theorem single_enlarge (E : J ⥤ ModuleCat.{u} R)
    (hp : ∀ j, IsIso (E.map (p.app j))) (j : J) :
    QuasiIso (((evaluation J (ModuleCat.{u} R)).map (p.app j)).mapCochainComplexPlus.app
      (singleComplex E)).hom := by
  let f := (((evaluation J (ModuleCat.{u} R)).map (p.app j)).mapCochainComplexPlus.app
    (singleComplex E)).hom
  have : ∀ n, IsIso (f.f n) := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact (NatTrans.isIso_app_iff_of_iso ((evaluation J (ModuleCat.{u} R)).map (p.app j))
        (singleObjXSelf (.up ℤ) 0 E)).mpr (hp j)
    · have hz := isZero_single_obj_X (.up ℤ) 0 E n hn
      exact (((evaluation J (ModuleCat.{u} R)).obj j).map_isZero hz).isIso
        (((evaluation J (ModuleCat.{u} R)).obj (H.obj j)).map_isZero hz) _
  have : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact inferInstanceAs (QuasiIso f)

/-- Adding the distinguished index acts invertibly, so derived sections
of the diagram in degree zero are concentrated in degree zero. -/
theorem split_acyclic (E : J ⥤ ModuleCat.{u} R) (hp : ∀ j, IsIso (E.map (p.app j)))
    (hv : p.app V = q.app V) :
    (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic E := by
  let T := (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R)
  let ev := (evaluation J (ModuleCat.{u} R)).obj V
  let e : T.rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj E) ≅
      (Plus.singleFunctor _ 0).obj (E.obj V) :=
    DerivedContraction.complexIso p q (singleComplex E) (single_enlarge p E hp)
      (fun n ↦ congrArg ((singleComplex E).obj.X n).map hv) ≪≫
        Plus.ι.preimageIso (Q.mapIso ((singleMapHomologicalComplex ev (.up ℤ) 0).app E))
  refine ((T.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus E).2 inferInstance).mpr ?_
  intro i hi
  exact (Plus.isZero_homology_of_isLE ((Plus.singleFunctor _ 0).obj (E.obj V)) 0 i hi).of_iso
    ((Plus.homologyFunctor _ i).mapIso e)

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
