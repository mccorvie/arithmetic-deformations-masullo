module

public import Masullo.Foundations.PrismaticSite.QCrystallineSite
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Resolution_Imports

/-!
# A single resolution for pointed q-crystalline tests

BS, Definition 16.12. The projection from the category of elements is a
discrete opfibration. Its fibres compute left Kan extension by direct sums.
This allows a resolution of the coefficient diagram before any target has
been chosen. The comparison below tracks the actual derived restriction.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.Foundations.ChartSite

attribute [local instance] HasDerivedCategory.standard

namespace PointResolution

variable {K : Type 1} [Category.{0} K] (F : K ⥤ Type)

/-- The projection with hom universes lifted on both sides. -/
@[expose] def projection : (AsSmall.{1} F.Elements)ᵒᵖᵒᵖ ⥤ (AsSmall.{1} K) :=
  (forgetPoint F).leftOp ⋙ AsSmall.up

/-- The pointed test corresponding to a point over a given test. -/
@[expose] def point (T : (AsSmall.{1} K)) (x : F.obj (ULift.down T)) : (AsSmall.{1} F.Elements)ᵒᵖᵒᵖ :=
  op (op (ULift.up (F.elementsMk (ULift.down T) x)))

section Fibres
variable (T : (AsSmall.{1} K))

/-- Include the discrete fibre by using the identity of the test. -/
@[expose] def fibre : Discrete (F.obj (ULift.down T)) ⥤ CostructuredArrow (projection F) T :=
  Discrete.functor fun x => CostructuredArrow.mk (Y := point F T x) (𝟙 T)

private theorem component {d : CostructuredArrow (projection F) T} {x : F.obj (ULift.down T)}
    (f : d ⟶ (fibre F T).obj ⟨x⟩) : (projection F).map f.left = d.hom :=
  (Category.comp_id _).symm.trans (CostructuredArrow.w f)

/-- The image of the given point is the unique possible endpoint of a lift.
This makes the fibre final in the category for pointwise left Kan extension. -/
theorem fibre_final : (fibre F T).Final := by
  constructor
  intro d
  let x := F.map d.hom.down (ULift.down d.left.unop.unop).val
  let l : d.left ⟶ point F T x :=
    (Quiver.Hom.op (ULift.up (Functor.Elements.homMk d.hom.down rfl) :
      d.left.unop.unop ⟶ (point F T x).unop.unop)).op
  let z : StructuredArrow d (fibre F T) :=
    StructuredArrow.mk (Y := Discrete.mk x) (CostructuredArrow.homMk l (Category.comp_id _))
  refine isConnected_of_isInitial _ (x := z) ?_
  refine IsInitial.ofUniqueHom (fun w => ?_) (fun _ _ => StructuredArrow.hom_ext _ _
    (Subsingleton.elim _ _))
  obtain ⟨⟨⟨⟩⟩, ⟨y⟩, f⟩ := w
  have he : (projection F).map f.left = d.hom := component F T (x := y) f
  have h : y = x := f.left.unop.unop.down.map_val.symm.trans
    (congrArg (fun k : (projection F).obj d.left ⟶ T =>
      F.map k.down (ULift.down d.left.unop.unop).val) he)
  subst y
  refine StructuredArrow.homMk (𝟙 _) ?_
  refine (Category.comp_id _).trans (CostructuredArrow.hom_ext _ _ ?_)
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  exact Functor.Elements.hom_ext (congrArg ULift.down he.symm)

variable (A : Type 1) [CommRing A]
local notation "M" => (ModuleCat A : Type 2)

/-- The value at a test of the left adjoint to restriction is the direct
sum of the original diagram's values over all points above that test. -/
def lanIso (D : (AsSmall.{1} F.Elements)ᵒᵖᵒᵖ ⥤ M) :
    ((projection F).lan.obj D).obj T ≅ ∐ fun x => D.obj (point F T x) := by
  have := fibre_final F T
  exact (projection F).leftKanExtensionObjIsoColimit D T ≪≫
    (Functor.Final.colimitIso (fibre F T) (CostructuredArrow.proj _ _ ⋙ D)).symm ≪≫
    colim.mapIso Discrete.natIsoFunctor

open Stacks.Sites.LocalizationShriek

/-- Exactness of small direct sums gives left exactness of the left adjoint. -/
theorem lan_exact : PreservesFiniteLimits ((projection F).lan (H := M)) := by
  have : HasFiniteBiproducts M := Abelian.hasFiniteBiproducts
  have : AB4 M := AB4.of_AB5 _
  have : AB4OfSize.{0} M := AB4OfSize_shrink.{0,1} _
  apply preservesFiniteLimits_of_evaluation
  intro U
  have := fibre_final F U
  have : HasExactColimitsOfShape (CostructuredArrow (projection F) U) M :=
    hasExactColimitsOfShape_of_final M (fibre F U)
  have : PreservesFiniteLimits (colim (J := CostructuredArrow (projection F) U) (C := M)) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  exact preservesFiniteLimits_of_natIso (lanCompEvaluationIsoColim (E := M) (projection F) U).symm

/-- Restricting an injective on the big category keeps it injective. -/
theorem injective (I : (AsSmall.{1} K) ⥤ M) (h : Injective I) : Injective (projection F ⋙ I) := by
  have := lan_exact F A
  exact ((projection F).lanAdjunction M).map_injective I h

end Fibres

section Augmentation

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  {X : C} {I : CochainComplex.Plus C} (a : inDegreeZero X ⟶ I)

private def singleIso (X : C) :
    L.mapCochainComplexPlus.obj (inDegreeZero X) ≅ inDegreeZero (L.obj X) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).app X)

private theorem singleIso_hom (X : C) :
    (singleIso L X).hom = singleMap L (𝟙 (L.obj X)) := by
  apply ObjectProperty.hom_ext
  dsimp only [singleMap]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

private def aug : inDegreeZero (L.obj X) ⟶ L.mapCochainComplexPlus.obj I :=
  (singleIso L X).inv ≫ L.mapCochainComplexPlus.map a

private theorem aug_iso (ha : QuasiIso a.hom) :
    IsIso (Plus.Q.map (aug L a)) := by
  have hi : IsIso (Plus.Q.map (L.mapCochainComplexPlus.map a)) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
      (inferInstanceAs (QuasiIso ((L.mapHomologicalComplex (.up ℤ)).map a.hom)))
  unfold aug
  rw [Functor.map_comp]
  infer_instance

private theorem aug_comp [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E] :
    U.mapCochainComplexPlus.map (aug L a) ≫ 𝟙 _ =
      singleMap U (𝟙 (U.obj (L.obj X))) ≫ aug (L ⋙ U) a := by
  have h := singleMap_comp L U (𝟙 (L.obj X)) (𝟙 (U.obj (L.obj X)))
  rw [U.map_id, Category.id_comp (𝟙 (U.obj (L.obj X))),
    ← singleIso_hom L X, ← singleIso_hom U (L.obj X)] at h
  erw [← singleIso_hom (L ⋙ U) X] at h
  apply (cancel_epi (U.mapCochainComplexPlus.map (singleIso L X).hom)).mp
  erw [Category.comp_id, ← Category.assoc _ (singleMap U _), ← singleIso_hom U, ← h,
    aug, aug, ← Functor.map_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  rfl

end Augmentation

section Complex

variable {A : Type 1} [CommRing A] (N : K ⥤ ModuleCat.{1} A)
local notation "M" => (ModuleCat A : Type 2)

private theorem existsModel :
    ∃ (I : CochainComplex.Plus (AsSmall.{1} K ⥤ M))
      (a : inDegreeZero (AsSmall.down ⋙ N) ⟶ I), QuasiIso a.hom ∧
      (∀ n, Injective (I.obj.X n)) ∧ I.obj.IsStrictlyGE 0 := by
  obtain ⟨I, _, hI⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0
    ((CochainComplex.singleFunctor (AsSmall.{1} K ⥤ M) 0).obj (AsSmall.down ⋙ N))
  exact ⟨⟨I.cocomplex, I.boundedBelow⟩, ObjectProperty.homMk I.ι, I.quasiIso, I.injective, hI⟩

/-- A single bounded below injective resolution of the coefficient diagram. -/
def model : CochainComplex.Plus (AsSmall.{1} K ⥤ M) := (existsModel N).choose

/-- The coefficient augmentation, before choosing points. -/
def unit : inDegreeZero (AsSmall.down ⋙ N) ⟶ model N := (existsModel N).choose_spec.choose

theorem unit_quasiIso : QuasiIso (unit N).hom := (existsModel N).choose_spec.choose_spec.1

theorem model_injective (n : ℤ) : Injective ((model N).obj.X n) :=
  (existsModel N).choose_spec.choose_spec.2.1 n

theorem model_nonnegative : (model N).obj.IsStrictlyGE 0 :=
  (existsModel N).choose_spec.choose_spec.2.2

/-- The same resolution on the category of tests equipped with a point. -/
@[expose] def restrict : CochainComplex.Plus ((AsSmall.{1} F.Elements)ᵒᵖᵒᵖ ⥤ M) :=
  ((Functor.whiskeringLeft _ _ M).obj (projection F)).mapCochainComplexPlus.obj (model N)

theorem restrict_injective (n : ℤ) : Injective ((restrict F N).obj.X n) :=
  injective F A _ (model_injective N n)

/-- Ordinary sections on the restrictions of the one resolution. The maps
are strict cochain maps given in each degree by restriction of cones. -/
@[expose] def sections : (K ⥤ Type)ᵒᵖ ⥤ CochainComplex.Plus M where
  obj H := lim.mapCochainComplexPlus.obj (restrict H.unop N)
  map {H _} f := (coneRestriction A (onPoints f.unop).op).mapCochainComplexPlus.app
    (restrict H.unop N)
  map_id H := by
    apply ObjectProperty.hom_ext
    ext n : 1
    exact (limit.pre_id ((restrict H.unop N).obj.X n)).trans (lim.map_id _)
  map_comp {H _ _} f g := by
    apply ObjectProperty.hom_ext
    ext n : 1
    exact (limit.pre_pre ((restrict H.unop N).obj.X n) (onPoints f.unop).op
      (onPoints g.unop).op).symm

end Complex

section Comparison

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A : Type 1} [CommRing A] (N : K ⥤ ModuleCat.{1} A)
local notation "M" => (ModuleCat A : Type 2)

private def augmentation :
    inDegreeZero ((forgetPoint F).leftOp ⋙ N) ⟶ restrict F N :=
  aug ((Functor.whiskeringLeft _ _ M).obj (projection F)) (unit N)

private theorem augmentation_iso : IsIso (Plus.Q.map (augmentation F N)) :=
  aug_iso ((Functor.whiskeringLeft _ _ M).obj (projection F)) (unit N) (unit_quasiIso N)

attribute [local instance] augmentation_iso

private def compare (H : (K ⥤ Type)ᵒᵖ) :
    (sections N ⋙ Plus.Q).obj H ⟶ (pointedSections N).obj H :=
  SectionModels.realMap lim (augmentation H.unop N)

private theorem compare_iso (H : (K ⥤ Type)ᵒᵖ) : IsIso (compare N H) := by
  have h := acyclicUnit lim (restrict H.unop N)
    (fun n => by
      have := restrict_injective H.unop N n
      exact lim.rightAcyclic_of_injective _)
  exact IsIso.comp_isIso' h (lim.rightDerivedFunctorPlus.map_isIso
    (inv (Plus.Q.map (augmentation H.unop N))))

private theorem compare_natural {H G : (K ⥤ Type)ᵒᵖ} (f : H ⟶ G) :
    (sections N ⋙ Plus.Q).map f ≫ compare N G =
      compare N H ≫ (pointedSections N).map f := by
  let L := (Functor.whiskeringLeft _ _ M).obj (onPoints f.unop).op
  have h := SectionModels.realMap_transfer lim lim L (coneRestriction A (onPoints f.unop).op)
    (augmentation H.unop N) (augmentation G.unop N) (𝟙 _) (𝟙 _)
    (aug_comp ((Functor.whiskeringLeft _ _ M).obj (projection H.unop)) L (unit N))
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h.symm

/-- Comparison with the derived limit functor. Its naturality square is
the transfer of the cone restriction with identity coefficient map. -/
def sectionsIso : sections N ⋙ Plus.Q ≅ pointedSections N :=
  NatIso.ofComponents (fun H => @asIso _ _ _ _ _ (compare_iso N H))
    (fun f => compare_natural N f)


section Subdiagram

variable {J : Type 1} [SmallCategory J] (U : J ⥤ (AsSmall.{1} F.Elements)ᵒᵖᵒᵖ)

/-- Restrict the single resolution to a subdiagram of the pointed tests. -/
@[expose] def subdiagram : CochainComplex.Plus (J ⥤ M) :=
  ((Functor.whiskeringLeft _ _ M).obj U).mapCochainComplexPlus.obj (restrict F N)

/-- The ordinary cone restricts before any second resolution is taken. -/
@[expose] def submap :
    (sections N).obj (op F) ⟶ lim.mapCochainComplexPlus.obj (subdiagram F N U) :=
  (coneRestriction A U).mapCochainComplexPlus.app (restrict F N)

/-- For any injective replacement of the subdiagram, restriction followed
by replacement induces exactly the canonical derived restriction. -/
theorem submap_transfer {T : CochainComplex.Plus (J ⥤ M)}
    (w : subdiagram F N U ⟶ T) (hw : QuasiIso w.hom) (hT : ∀ n, Injective (T.obj.X n)) :
    ∃ e : Plus.Q.obj (lim.mapCochainComplexPlus.obj T) ≅
        diagramSections (U ⋙ (forgetPoint F).leftOp ⋙ N),
      Plus.Q.map (submap F N U ≫ lim.mapCochainComplexPlus.map w) ≫ e.hom =
        (sectionsIso N).hom.app (op F) ≫ diagramRestriction ((forgetPoint F).leftOp ⋙ N) U := by
  let L := (Functor.whiskeringLeft _ _ M).obj U
  let P := (Functor.whiskeringLeft _ _ M).obj (projection F)
  let a : inDegreeZero (U ⋙ (forgetPoint F).leftOp ⋙ N) ⟶ subdiagram F N U :=
    aug (P ⋙ L) (unit N)
  have ha : IsIso (Plus.Q.map a) := aug_iso (P ⋙ L) (unit N) (unit_quasiIso N)
  have hi : IsIso (Plus.Q.map w) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _ hw
  have hb : IsIso (Plus.Q.map (a ≫ w)) := by rw [Functor.map_comp]; infer_instance
  have h := acyclicUnit lim T (fun n => by
    have := hT n
    exact lim.rightAcyclic_of_injective _)
  have he : IsIso (SectionModels.realMap lim (a ≫ w)) :=
    IsIso.comp_isIso' h (lim.rightDerivedFunctorPlus.map_isIso (inv (Plus.Q.map (a ≫ w))))
  refine ⟨@asIso _ _ _ _ _ he, ?_⟩
  refine (SectionModels.realMap_transfer lim lim L (coneRestriction A U)
    (augmentation F N) (a ≫ w) (𝟙 _) w ?_).symm
  have hc := aug_comp P L (unit N)
  rw [Category.comp_id] at hc
  exact (congrArg (· ≫ w) hc).trans (Category.assoc _ _ _)

/-- The explicit form of `submap_transfer` (additive, task 2464): the witness is
the comparison through the derived unit of `T` and the restricted augmentation,
so after the right derived map of that augmentation the derived unit appears. -/
theorem submap_transfer_unit {T : CochainComplex.Plus (J ⥤ M)}
    (w : subdiagram F N U ⟶ T) (hw : QuasiIso w.hom) :
    Plus.Q.map (submap F N U ≫ lim.mapCochainComplexPlus.map w) ≫
        lim.rightDerivedFunctorPlusUnit.app T =
      (sectionsIso N).hom.app (op F) ≫ diagramRestriction ((forgetPoint F).leftOp ⋙ N) U ≫
        lim.rightDerivedFunctorPlus.map (Plus.Q.map
          ((ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex
            ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
              (Functor.whiskeringLeft _ _ M).obj U) (.up ℤ) 0).app (AsSmall.down ⋙ N))).inv ≫
            ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
              (Functor.whiskeringLeft _ _ M).obj U).mapCochainComplexPlus.map (unit N) ≫ w)) := by
  let L := (Functor.whiskeringLeft _ _ M).obj U
  let P := (Functor.whiskeringLeft _ _ M).obj (projection F)
  let a : inDegreeZero (U ⋙ (forgetPoint F).leftOp ⋙ N) ⟶ subdiagram F N U :=
    aug (P ⋙ L) (unit N)
  have ha : IsIso (Plus.Q.map a) := aug_iso (P ⋙ L) (unit N) (unit_quasiIso N)
  have hi : IsIso (Plus.Q.map w) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _ hw
  have hb : IsIso (Plus.Q.map (a ≫ w)) := by rw [Functor.map_comp]; infer_instance
  have key : Plus.Q.map (submap F N U ≫ lim.mapCochainComplexPlus.map w) ≫
      SectionModels.realMap lim (a ≫ w) =
        (sectionsIso N).hom.app (op F) ≫ diagramRestriction ((forgetPoint F).leftOp ⋙ N) U := by
    refine (SectionModels.realMap_transfer lim lim L (coneRestriction A U)
      (augmentation F N) (a ≫ w) (𝟙 _) w ?_).symm
    have hc := aug_comp P L (unit N)
    rw [Category.comp_id] at hc
    exact (congrArg (· ≫ w) hc).trans (Category.assoc _ _ _)
  have hr : SectionModels.realMap lim (a ≫ w) ≫
      lim.rightDerivedFunctorPlus.map (Plus.Q.map (a ≫ w)) =
        lim.rightDerivedFunctorPlusUnit.app T := by
    rw [SectionModels.realMap, Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have e : Plus.Q.map (submap F N U ≫ lim.mapCochainComplexPlus.map w) ≫
      lim.rightDerivedFunctorPlusUnit.app T =
        ((sectionsIso N).hom.app (op F) ≫ diagramRestriction ((forgetPoint F).leftOp ⋙ N) U) ≫
          lim.rightDerivedFunctorPlus.map (Plus.Q.map (a ≫ w)) := by
    rw [← hr]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ lim.rightDerivedFunctorPlus.map (Plus.Q.map (a ≫ w))) key)
  exact e.trans (Category.assoc _ _ _)

end Subdiagram

end Comparison

end PointResolution
end Masullo.Foundations.PrismaticSite
