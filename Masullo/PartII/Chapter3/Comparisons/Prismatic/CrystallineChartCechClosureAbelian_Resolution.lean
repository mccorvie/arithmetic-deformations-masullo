module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Limits
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Acyclic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleCohomologyComparison
import StacksFrontier.Homology.DerivedIndexing.Basic

/-!
# Resolving the underlying abelian sheaf

Paper: Complete Theorem II.3.8.2.1, p. 208. Evaluate one resolution in abelian sheaves
both on the site and at all simplices. For a module injective the two evaluations
compute ordinary sections, by global and localized acyclicity respectively.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian

open CategoryTheory CategoryTheory.Limits DerivedCategory OpenDescent Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite

attribute [local instance] HasDerivedCategory.standard abelianDiagrams_injectives
  abelianLimit_additive
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance high] instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat

universe u

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Abstract

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A]

private theorem iso_of_injectives {F G : A ⥤ B} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (t : F ⟶ G) (h : ∀ Y, Injective Y → IsIso (t.app Y)) (X : A) : IsIso (t.app X) := by
  let J := InjectiveResolution.of X
  let i : X ⟶ J.cocomplex.X 0 := J.ι.f 0
  let d := J.cocomplex.d 0 1
  have e : i ≫ d = 0 := J.ι_f_zero_comp_complex_d
  have := h (J.cocomplex.X 0) inferInstance
  have := h (J.cocomplex.X 1) inferInstance
  have hK := isLimitForkMapOfIsLimit' F e J.isLimitKernelFork
  have hz : (G.map i ≫ inv (t.app _)) ≫ F.map d = 0 := by
    apply (cancel_mono (t.app (J.cocomplex.X 1))).mp
    rw [Category.assoc, t.naturality, Category.assoc, IsIso.inv_hom_id_assoc,
      ← G.map_comp, e, G.map_zero, zero_comp]
  obtain ⟨k, hk⟩ := KernelFork.IsLimit.lift' hK _ hz
  change k ≫ F.map i = _ at hk
  have : Mono i := inferInstanceAs (Mono (J.ι.f 0))
  refine ⟨k, (cancel_mono (F.map i)).mp ?_, (cancel_mono (G.map i)).mp ?_⟩
  · rw [Category.assoc, hk, ← Category.assoc, ← t.naturality, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, ← t.naturality, ← Category.assoc, hk, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem acyclic_resolution (F : A ⥤ B) [F.Additive] (X : A) (h : F.rightAcyclic X)
    (J : InjectiveResolution X) : QuasiIso ((mc F).map J.ι') := by
  refine F.quasiIso_mapHomologicalComplex_of_rightAcyclic J.ι' ⟨0, inferInstance⟩
    ⟨0, inferInstance⟩ (fun n => ?_) (fun _ => F.rightAcyclic_of_injective _)
  by_cases hn : n = 0
  · subst n
    exact F.rightAcyclic.prop_of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm h
  · have := (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X n hn).injective
    exact F.rightAcyclic_of_injective _

private theorem transfer [EnoughInjectives B]
    (P : A ⥤ B) [P.Additive] (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G]
    (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F] (t : F ⟶ P ⋙ G)
    (ht : ∀ Y, Injective Y → IsIso (t.app Y))
    (hg : ∀ Y, Injective Y → G.rightAcyclic (P.obj Y))
    (X : A) (hX : F.rightAcyclic X) (J : InjectiveResolution X)
    (hJ : QuasiIso ((mc P).map J.ι')) : G.rightAcyclic (P.obj X) := by
  let a := (NatTrans.mapHomologicalComplex t (.up ℤ)).app J.cochainComplex
  have ha (i : ℤ) : IsIso (a.f i) := ht _ inferInstance
  have := HomologicalComplex.Hom.isIso_of_components a
  let y := (Plus.singleFunctor _ 0).obj (P.obj X)
  let k := (HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).inv.app X ≫
    (mc P).map J.ι'
  have : QuasiIso k := quasiIso_comp _ _
  let e : Plus.ι.obj y ≅ Q.obj ((mc P).obj J.cochainComplex) :=
    (Plus.singleFunctorιIso _ 0).app _ ≪≫ (singleFunctorIsoCompQ _ 0).app _ ≪≫ asIso (Q.map k)
  refine acyclic_of_model G _ F X hX ?_
  exact (model G y _ (fun i => hg (J.cochainComplex.X i) inferInstance) e).some ≪≫
    (asIso (Q.map a)).symm ≪≫
    (model F ((Plus.singleFunctor _ 0).obj X) J.cochainComplex
      (fun _ => F.rightAcyclic_of_injective _) ((Plus.singleFunctorιIso _ 0).app X ≪≫
      (singleFunctorIsoCompQ _ 0).app X ≪≫ asIso (Q.map J.ι'))).some.symm

end Abstract

section Site

variable {S : GlobalCrystallineSituation.{u}} {C : Type u} [SmallCategory C]
  (T : C ⥤ (CrystallineThickening S)ᵒᵖ)

local notation "ev" => sheafToPresheaf (smallTopology S) AddCommGrpCat ⋙
  Functor.obj (Functor.whiskeringLeft _ _ _) T

/-- The actual map from global sections to sections on the diagram. -/
@[expose] def restriction : globalSections S ⟶ (ev) ⋙ lim where
  app I := (Sheaf.ΓNatIsoLim _ _).hom.app I ≫ limit.pre I.obj T
  naturality I J k := by
    rw [← Category.assoc, (Sheaf.ΓNatIsoLim _ _).hom.naturality, Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) (limit.map_pre k.hom T)

/-- Restriction to the diagram is detected on injective abelian sheaves. -/
theorem restriction_isIso (h : ∀ I, Injective I → IsIso ((restriction T).app I))
    (I : Sheaf (smallTopology S) AddCommGrpCat.{u+1}) : IsIso ((restriction T).app I) :=
  iso_of_injectives (restriction T) h I

private theorem global_acyclic (M : ModuleSheaf S) [Injective M] :
    (globalSections S).rightAcyclic ((toAbelianSheaf S).obj M) := by
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
  rintro (_ | n) hn
  · exact False.elim ((lt_irrefl 0) hn)
  exact ((toAbelianSheaf S ⋙ globalSections S).isZero_rightDerived_obj_injective_succ n M).of_iso
    ((abelianComparisonIso S (n+1)).app M).symm

private theorem local_acyclic (M : ModuleSheaf S) [Injective M] (V : CrystallineThickening S) :
    (sectionsFunctorOver S V).rightAcyclic ((toAbelianSheaf S).obj M) := by
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
  rintro (_ | n) hn
  · exact False.elim ((lt_irrefl 0) hn)
  exact (Evaluation.sectionAcyclic_injective V M n).of_iso
    (overCohomologyIsoRightDerivedSections S V _ (n+1)).symm

/-- The underlying abelian diagram of an injective module sheaf is limit-acyclic
when the same holds for injective abelian sheaves and their restriction is an isomorphism. -/
theorem restriction_acyclic (h : ∀ I, Injective I → IsIso ((restriction T).app I))
    (ha : ∀ I : Sheaf (smallTopology S) AddCommGrpCat.{u+1}, Injective I →
      lim.rightAcyclic (T ⋙ I.obj)) (M : ModuleSheaf S) [Injective M] :
    lim.rightAcyclic (T ⋙ ((toAbelianSheaf S).obj M).obj) := by
  let J := InjectiveResolution.of ((toAbelianSheaf S).obj M)
  refine transfer (sheafToPresheaf (smallTopology S) AddCommGrpCat.{u+1} ⋙
    (Functor.whiskeringLeft _ _ _).obj T) lim (globalSections S) (restriction T) h ha _ (global_acyclic M) J ?_
  exact (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c =>
    acyclic_resolution _ _ (local_acyclic M (T.obj c).unop) J

end Site
end Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian
