module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Descent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_DerivedUnit
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Constants
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Generic
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.ConstantSections
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import StacksFrontier.Homology.DerivedIndexing.Extend
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The unit of punctured étale cochains is a local isomorphism

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

The constant presheaf `ℤ/m` on rings maps to the étale cochains of the punctured completion. We
prove that this map becomes an isomorphism after sheafification for finite punctured arc covers
(`puncturedUnit_isIso`).

* In nonzero degrees the cohomology of the target vanishes on products of complete absolutely
  integrally closed valuation rings of rank at most one, and these are covers.
* In degree zero the target consists of locally constant functions on `Spec (R^[1/p])`. Such a
  function becomes constant on a finite cover. Two constants with the same image are equal unless
  `R^[1/p]` is zero, and in that case the empty family covers.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex DerivedCategory
open AlgebraicGeometry
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.PrimeComparison.EtaleCoefficients
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large Big.enough

universe u

local notation "N" => ComplexShape.up ℕ

section Definition

/-- The constant presheaf on rings with value `ℤ/m`. -/
@[expose] def ringConstant (m : ℕ) : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  (Functor.const _).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))

variable (p : ℕ)

/-- Constants as sections of the constant étale sheaf on the punctured completion. -/
@[expose] def constantUnit (m : ℕ) :
    ringConstant.{u} m ⟶ (puncturedSections p).obj (constantCoefficients m) :=
  (restrictPresheaf ((Big.punctured.{u} p).op ⋙ Scheme.Spec)).map
    ((sheafificationAdjunction Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).unit.app
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))))

/-- The unit from constants to étale cochains of the punctured completion. -/
@[expose] def puncturedUnit (m : ℕ) :
    (singleFunctor _ 0).obj (ringConstant.{u} m) ⟶ puncturedConstant p m :=
  (singleFunctor _ 0).map (constantUnit p m) ≫
    derivedUnit (puncturedSections p) (InjectiveResolution.of (constantCoefficients m))

end Definition

section DegreeZero

variable (p : ℕ) (A : Type (u+1)) [AddCommGroup A]

private def constMap :
    (Functor.const Scheme.{u}ᵒᵖ).obj (AddCommGrpCat.of A) ⟶ locallyConstantMapsAb.{u} A where
  app T := AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom (X := T.unop))
  naturality _ _ _ := by ext; rfl

private theorem const_injective :
    Presheaf.IsLocallyInjective Scheme.etaleTopology.{u} (constMap A) := by
  refine ⟨fun {T} a b h ↦ ?_⟩
  rcases isEmpty_or_nonempty T.unop with ht | hx
  · exact (Scheme.etaleTopology.{u}).superset_covering bot_le
      (Scheme.bot_mem_grothendieckTopology _)
  · obtain ⟨x⟩ := hx
    have : a = b := congrArg (fun f : LocallyConstant T.unop A ↦ f x) h
    subst b
    simp

private theorem const_surjective :
    Presheaf.IsLocallySurjective Scheme.etaleTopology.{u} (constMap A) := by
  refine ⟨fun {T} s ↦ ?_⟩
  let g : LocallyConstant T A := s
  choose O ho hx hc using g.isLocallyConstant.exists_open
  let U : T → T.Opens := fun x ↦ ⟨O x, ho x⟩
  have hU : TopologicalSpace.IsOpenCover U :=
    top_le_iff.1 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩
  apply Scheme.zariskiTopology_le_etaleTopology
  apply Scheme.mem_grothendieckTopology_iff.mpr
  refine ⟨T.openCoverOfIsOpenCover U hU, ?_⟩
  rintro _ _ ⟨x⟩
  refine ⟨g x, ?_⟩
  change LocallyConstant.const (U x) (g x) =
    LocallyConstant.comapAddMonoidHom (U x).ι.base.hom g
  exact LocallyConstant.ext fun y ↦ (hc x _ y.property).symm

private theorem exists_constIso :
    ∃ j : ((presheafToSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
        ((Functor.const _).obj (AddCommGrpCat.of A))).obj ≅ locallyConstantMapsAb.{u} A,
      (sheafificationAdjunction Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).unit.app _ ≫ j.hom =
        constMap A := by
  let L : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} := ⟨locallyConstantMapsAb.{u} A,
    (locallyConstantMapsAb_isSheaf_fpqc.{u,0} A).of_le Stacks.Sites.etaleTopology_le_fpqcTopology⟩
  let a := sheafificationAdjunction Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
  have hi : IsIso ((presheafToSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).map
      (constMap A)) := by
    rw [← (Scheme.etaleTopology.{u}).W_iff]
    exact ((Scheme.etaleTopology.{u}).W_iff_isLocallyBijective (constMap A)).mpr
      ⟨const_injective A, const_surjective A⟩
  have : IsIso ((a.homEquiv _ L).symm (constMap A)) := by
    rw [a.homEquiv_counit]
    infer_instance
  refine ⟨(sheafToPresheaf _ _).mapIso (asIso ((a.homEquiv _ L).symm (constMap A))), ?_⟩
  exact (a.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

private theorem ring_isIso :
    IsIso ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map
      ((restrictPresheaf ((Big.punctured.{u} p).op ⋙ Scheme.Spec)).map (constMap A))) := by
  let g := (restrictPresheaf ((Big.punctured.{u} p).op ⋙ Scheme.Spec)).map (constMap A)
  have hi : Presheaf.IsLocallyInjective (familyTopology p) g := by
    refine ⟨fun {X} (a : A) (b : A) h ↦ ?_⟩
    let f : LocallyConstant (PrimeSpectrum ((Big.punctured p).obj X.unop.unop)) A :=
      LocallyConstant.const _ a
    obtain ⟨ι, hι, S, k, y, hk, -⟩ := exists_constant_family f
    refine ⟨ι, hι, S, k, fun i ↦ ?_, hk⟩
    have e : a = b := congrArg (fun f : LocallyConstant
      (PrimeSpectrum ((Big.punctured p).obj X.unop.unop)) A ↦ f (y i)) h
    exact e
  have hs : Presheaf.IsLocallySurjective (familyTopology p) g := by
    refine ⟨fun {X} s ↦ ?_⟩
    let f : LocallyConstant (PrimeSpectrum ((Big.punctured p).obj X.unop)) A := s
    obtain ⟨ι, hι, S, k, y, hk, h⟩ := exists_constant_family f
    refine ⟨ι, hι, S, k, fun i ↦ ⟨f (y i), ?_⟩, hk⟩
    exact LocallyConstant.ext fun z ↦ (h i z).symm
  rw [← (familyTopology p).W_iff]
  exact ((familyTopology p).W_iff_isLocallyBijective g).mpr ⟨hi, hs⟩

/-- Constants and sections of the constant étale sheaf on punctured completions have the same
sheafification for finite punctured arc covers. -/
theorem constantUnit_isIso (m : ℕ) :
    IsIso ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map
      (constantUnit.{u} p m)) := by
  obtain ⟨j, hj⟩ := exists_constIso.{u} (ULift.{u+1} (ZMod m))
  let r := restrictPresheaf.{u+1} ((Big.punctured.{u} p).op ⋙ Scheme.Spec)
  have h := ring_isIso.{u} p (ULift.{u+1} (ZMod m))
  rw [← hj, Functor.map_comp, Functor.map_comp] at h
  have : IsIso ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map (r.map j.hom)) :=
    inferInstanceAs (IsIso ((presheafToSheaf (familyTopology.{u} p)
      AddCommGrpCat.{u+1}).mapIso (r.mapIso j)).hom)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ this h

end DegreeZero

section Vanishing

variable (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]

/-- The value of punctured étale cochains at a ring is the complex of étale cochains of the
spectrum of its punctured completion. -/
def puncturedValue (R : CommRingCat.{u}) :
    let W := AdicCompletion (Ideal.span {(p : R)}) R
    ((evaluation _ AddCommGrpCat.{u+1}).obj (op (op R))).mapDerivedCategory.obj
      (puncturedConstant p m) ≅ value (Spec (CommRingCat.of (Localization.Away (p : W)))) m := by
  intro W
  let E := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj (op (op R))
  let J := InjectiveResolution.of (constantCoefficients.{u} m)
  let M := ((puncturedSections.{u} p).mapHomologicalComplex N).obj J.cocomplex
  have h : (E.mapHomologicalComplex N).obj M =
      (Big.evaluate J.cocomplex).obj (op (Spec ((Big.punctured p).obj R))) := by
    rw [Big.evaluate_asFunctor]
    rfl
  refine E.mapDerivedCategory.mapIso (resolutionIso (puncturedSections.{u} p) J).symm ≪≫
    E.mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso
      ((Stacks.DerivedIndexing.mapExtendNatIso E ComplexShape.embeddingUpNat).app M).symm ≪≫
        eqToIso (congrArg (fun K ↦ Q.obj (K.extend ComplexShape.embeddingUpNat)) h) ≪≫ ?_
  rw [Big.punctured_obj]
  exact Big.evaluatedValueIso m _ J

private theorem puncturedConstant_zero (n : ℤ) (hn : n ≠ 0) :
    IsZero ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).obj
      ((homologyFunctor _ n).obj (puncturedConstant.{u} p m))) := by
  let K := (homologyFunctor _ n).obj (puncturedConstant.{u} p m)
  have h : IsZero ((presheafToSheaf (topology.{u} p) AddCommGrpCat.{u+1}).obj K) := by
    apply sheafify_zero_on_products
    intro ι R _ _
    let E := (evaluation _ AddCommGrpCat.{u+1}).obj (op (op (CommRingCat.of (∀ i, R i))))
    exact (completed_product p ι R m n hn).of_iso
      (((E.mapDerivedCategoryHomologyIso n).app (puncturedConstant.{u} p m)).symm ≪≫
        (homologyFunctor _ n).mapIso (puncturedValue p m _))
  rw [IsZero.iff_id_eq_zero]
  let F := (presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).obj K
  apply ((sheafificationAdjunction (familyTopology.{u} p) AddCommGrpCat.{u+1}).homEquiv
    K F).injective
  exact ((sheafificationAdjunction (topology.{u} p) AddCommGrpCat.{u+1}).homEquiv
    K (toSingle.obj F)).symm.injective (h.eq_of_src _ _)

end Vanishing

section Main

variable (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]

/-- The unit from constants to punctured étale cochains is an isomorphism after sheafification for
finite punctured arc covers. -/
theorem puncturedUnit_isIso :
    IsIso ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (puncturedUnit.{u} p m)) := by
  rw [isIso_map_iff]
  intro n
  by_cases hn : n = 0
  · subst hn
    have : PreservesFiniteLimits (puncturedSections.{u} p) := by
      unfold puncturedSections
      infer_instance
    have h₁ := derivedUnit_homology (puncturedSections.{u} p)
      (InjectiveResolution.of (constantCoefficients.{u} m))
    have h₂ : IsIso ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map
        ((homologyFunctor _ 0).map ((singleFunctor _ 0).map (constantUnit.{u} p m)))) :=
      (NatIso.isIso_map_iff (Functor.isoWhiskerRight (singleFunctorCompHomologyFunctorIso _ 0)
        (presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1})) (constantUnit.{u} p m)).mpr
          (constantUnit_isIso p m)
    let L := presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}
    let H := homologyFunctor (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) 0
    have e := (congrArg L.map (H.map_comp ((singleFunctor _ 0).map (constantUnit.{u} p m))
      (derivedUnit (puncturedSections.{u} p)
        (InjectiveResolution.of (constantCoefficients.{u} m))))).trans (L.map_comp _ _)
    exact (congrArg (fun k ↦ IsIso k) e).mpr (IsIso.comp_isIso' h₂ inferInstance)
  · have h₁ := puncturedConstant_zero p m n hn
    have h₂ : IsZero ((homologyFunctor _ n).obj ((singleFunctor _ 0).obj (ringConstant.{u} m))) :=
      (isZero_single_obj_homology (.up ℤ) 0 (ringConstant.{u} m) n hn).of_iso
        ((homologyFunctorFactors _ n).app _)
    exact ⟨0, ((Functor.map_isZero _ h₂).eq_of_src _ _), h₁.eq_of_src _ _⟩

end Main

end Masullo.Foundations.PrismaticSite.ArcTopology
