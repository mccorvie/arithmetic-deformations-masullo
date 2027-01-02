module

public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Sections
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-! # The derived category under singleton evaluation

Paper: Complete I.1.6.4.3, p. 46 and HinichRect §4.2, pp. 25–26.
Compare the strict singleton fibre with Mathlib's unbounded derived category.
Only the localization at arity one is used for this comparison.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory SSet SSet.HomotopyCategory TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Masullo.ADII.Affine.DerivedPilot (intoNerve marking)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

section Diagrams

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {X Y : SSet.{1}}

/-- Read a coherent diagram indexed by an ordinary category in the homotopy category. -/
@[expose] def diagram (p : nerve C ⟶ X) : C ⥤ X.HomotopyCategory :=
  intoNerve C ⋙ mapHomotopyCategory p

theorem diagram_post (p : nerve C ⟶ X) (q : X ⟶ Y) :
    diagram (p ≫ q) = diagram p ⋙ mapHomotopyCategory q := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem diagram_pre (F : C ⥤ D) (p : nerve D ⟶ X) :
    diagram (nerveMap F ≫ p) = F ⋙ diagram p := by
  refine CategoryTheory.Functor.ext
    (fun A ↦ congrArg (fun x ↦ SSet.HomotopyCategory.mk (p.app _ x))
      (nerveMap_app_nerveEquiv_symm F A)) fun A B f ↦ ?_
  have h : Arrow.mk ((diagram (nerveMap F ≫ p)).map f) = Arrow.mk ((F ⋙ diagram p).map f) :=
    SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
      ((nerve.edgeMk f).map (nerveMap F ≫ p)).toTruncated
      ((nerve.edgeMk (F.map f)).map p).toTruncated (by
        change (nerveMap F ≫ p).app _ (nerve.edgeMk f).edge = p.app _ (nerve.edgeMk _).edge
        rw [NatTrans.comp_app_apply, nerve.edgeMk_edge, nerveMap_app_mk₁, nerve.edgeMk_edge])
  obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  exact h'

/-- The ordinary natural isomorphism carried by an equivalence of diagrams. -/
def diagramIso {p q : nerve C ⟶ X}
    (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q))
    (he : e.IsEquivalence) : diagram p ≅ diagram q := by
  have : IsIso (homMk e) := he.isIso_homotopyCategoryHomMk
  exact Functor.isoWhiskerLeft (intoNerve C)
    ((eqToIso (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm p)).symm ≪≫
      (ihomHoFunctor _ _).mapIso (asIso (homMk e)) ≪≫
        eqToIso (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm q))

/-- Apply a simplicial functor to the entire cylinder of a strict natural transformation. -/
def mapTransformation (p : nerve D ⟶ X) {F G : C ⥤ D} (a : F ⟶ G) :
    Edge ((ihomObj₀Equiv _ _).symm (nerveMap F ≫ p))
      ((ihomObj₀Equiv _ _).symm (nerveMap G ≫ p)) :=
  (ihomEdgeEquiv _ _).symm (SSet.Homotopy.mk' (a.nerveHomotopy.h ≫ p)
    (by rw [← Category.assoc, a.nerveHomotopy.h₀])
    (by rw [← Category.assoc, a.nerveHomotopy.h₁]))

theorem mapTransformation_at (p : nerve D ⟶ X) {F G : C ⥤ D} (a : F ⟶ G) (c : C) :
    ((mapTransformation p a).map (evalAt (nerveEquiv.symm c) X)).edge =
      ((nerve.edgeMk (a.app c)).map p).edge := by
  erw [mapTransformation, ihomEdgeEquiv_symm_map_evalAt_edge, SSet.Homotopy.mk'_h]
  erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id (X := nerve C) (nerveEquiv.symm c),
    NatTrans.comp_app_apply, NatTrans.nerveHomotopy_h_app_verticalEdge a c]
  rfl

theorem mapTransformation_equivalence [Quasicategory X] (p : nerve D ⟶ X)
    {F G : C ⥤ D} (a : F ⟶ G) (h : ∀ c, ((nerve.edgeMk (a.app c)).map p).IsEquivalence) :
    (mapTransformation p a).IsEquivalence := by
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x ↦ ?_
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective x
  exact (Edge.isEquivalence_iff_of_edge_eq (mapTransformation_at p a c)).mpr (h c)

-- Change the source of the ordinary localization, as in DerivedQuasicategoryPilot.
private theorem marked_class {X Y : C} (f : X ⟶ Y) :
    Arrow.mk ((intoNerve C).map f) =
      Arrow.mk (homMk (Edge.mk' (nerve.edgeMk f).edge)) :=
  SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk (nerve.edgeMk f).toTruncated
    (Edge.mk' (nerve.edgeMk f).edge).toTruncated rfl

private theorem ordinary_localization {Y : SSet.{1}} [Quasicategory Y]
    {p : nerve C ⟶ Y} {W : MorphismProperty C} (hp : SSet.IsLocalization p (marking W)) :
    (intoNerve C ⋙ mapHomotopyCategory p).IsLocalization W := by
  let E := (intoNerve C).asEquivalence
  have := hp.isLocalization_mapHomotopyCategory
  refine Functor.IsLocalization.of_equivalence_source (mapHomotopyCategory p)
    (MorphismProperty.ofHoms fun w : marking W ↦ homMk (Edge.mk' w.val))
    _ _ E.symm ?_ ?_ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _)
  · rintro _ _ _ ⟨⟨w, hw⟩⟩
    obtain ⟨X, Y, f, hf, rfl⟩ := hw
    have i : Arrow.mk f ≅ Arrow.mk (E.inverse.map (E.functor.map f)) :=
      Arrow.isoMk (E.unitIso.app X) (E.unitIso.app Y) (E.unitIso.hom.naturality f).symm
    exact ⟨X, Y, f, hf, ⟨i ≪≫ E.inverse.mapArrow.mapIso (eqToIso (marked_class f))⟩⟩
  · intro X Y f hf
    have he := hp.isEquivalence_map _ ⟨X, Y, f, hf, rfl⟩
    exact ((Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' (nerve.edgeMk f).edge).map p)
      (e' := (nerve.edgeMk f).map p) rfl).mp he).isIso_homotopyCategoryHomMk

end Diagrams

section Additive

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "W" => HomologicalComplex.quasiIso (ModuleCat R : Type 1) (ComplexShape.up ℤ)
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex (FinPointed.mk 1)) : SSet)

/-- Send *all* complexes to the singleton fibre, using functorial K-flat replacement. -/
@[expose] def toSingleton : nerve Ch ⟶ One :=
  nerveMap (flatReplacement R) ≫ onSingleton R

/-- The replacement followed by singleton localization has the full
universal property on unbounded cochains. -/
theorem toSingleton_localizes (hl : LocalizesTuples R) :
    SSet.IsLocalization (toSingleton R) (marking W) := by
  obtain ⟨L, q, hL, hq⟩ := exists_isLocalization (nerve Ch) (marking W)
  obtain ⟨g, hg, e, he⟩ := (onSingleton_isLocalization R (hl _)).exists_isCategoricalEquivalence
    (flat_isLocalization R q hq)
  have hi := mapTransformation_equivalence q (flatAugmentation R) (fun X ↦
    (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' (nerve.edgeMk
      ((flatAugmentation R).app X)).edge).map q)
      (e' := (nerve.edgeMk ((flatAugmentation R).app X)).map q) rfl).mp
      (hq.isEquivalence_map _ ⟨_, _, _, flatAugmentation_quasiIso R X, rfl⟩))
  have ha : SSet.IsLocalization
      (nerveMap (flatReplacement R) ≫ nerveMap (flatCochains R).ι ≫ q) (marking W) :=
    (SSet.IsLocalization.iff_of_isEquivalence _ hi).mpr hq
  have h := he.map ((MonoidalClosed.pre (nerveMap (flatReplacement R))).app L)
  rw [← Edge.isEquivalence_ofEq_iff (pre_app_app_ihomObj₀Equiv_symm _ _)
    (pre_app_app_ihomObj₀Equiv_symm _ _)] at h
  apply (SSet.IsLocalization.comp_iff hg).mp
  rw [toSingleton, Category.assoc]
  exact (SSet.IsLocalization.iff_of_isEquivalence _ h).mpr ha

theorem singleton_localization (hl : LocalizesTuples R) :
    (diagram (toSingleton R)).IsLocalization W :=
  ordinary_localization (toSingleton_localizes R hl)

/-- The canonical equivalence from the homotopy category of the singleton fibre. -/
@[expose] def singletonEquivalence (hl : LocalizesTuples R) :
    (One).HomotopyCategory ≌ DerivedCategory (ModuleCat R : Type 1) :=
  have := singleton_localization R hl
  Localization.uniq (diagram (toSingleton R)) DerivedCategory.Q W

/-- The comparison on every complex and every cochain map. -/
def singletonIso (hl : LocalizesTuples R) :
    diagram (toSingleton R) ⋙ (singletonEquivalence R hl).functor ≅ DerivedCategory.Q := by
  have := singleton_localization R hl
  exact Localization.compUniqFunctor (diagram (toSingleton R)) DerivedCategory.Q W

end Additive

section Forget

variable (R : Type) [CommRing R]

/-- Forgetful functor of quasicategories, with target the singleton fibre. -/
@[expose] def forget (h : PreservesOperators R) (hl : LocalizesTuples R) :
    (derivedCAlg R h hl).obj ⟶ fiber (derivedArity R) (FinPointed.mk 1).vertex :=
  atArity (derivedArity R) (FinPointed.mk 1)

theorem forget_detects (h : PreservesOperators R) (hl : LocalizesTuples R)
    {x y : (derivedCAlg R h hl).obj _⦋0⦌} (e : Edge x y) :
    (e.map (forget R h hl)).IsEquivalence ↔ e.IsEquivalence := by
  have := derivedArity_symmetricMonoidal R h hl
  exact singleton_detects (derivedArity R) e

/-- Forget to the ordinary derived category on passing to homotopy categories. -/
@[expose] def forgetDerived (h : PreservesOperators R) (hl : LocalizesTuples R) :
    (derivedCAlg R h hl).obj.HomotopyCategory ⥤ DerivedCategory (ModuleCat R : Type 1) :=
  mapHomotopyCategory (forget R h hl) ⋙ (singletonEquivalence R hl).functor

instance forgetDerived_reflects (h : PreservesOperators R) (hl : LocalizesTuples R) :
    (forgetDerived R h hl).ReflectsIsomorphisms where
  reflects {x y} f hf := by
    have := (derivedCAlg R h hl).property
    cases x with | mk x =>
    cases y with | mk y =>
    obtain ⟨e, rfl⟩ := homMk_surjective (X := (derivedCAlg R h hl).obj) (x := x) (y := y) f
    apply Edge.IsEquivalence.isIso_homotopyCategoryHomMk
    apply (forget_detects R h hl e).mp
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    have : IsIso ((singletonEquivalence R hl).functor.map (homMk (e.map (forget R h hl)))) := hf
    exact isIso_of_reflects_iso _ (singletonEquivalence R hl).functor

end Forget

section BE

variable (R : CommRingCat.{0})

/-- Paper: HinichRect §4.2, p. 26, (49). The specified additive diagram
recovers the original complexes naturally in strict algebra maps. -/
def beUnderlyingIso (hl : LocalizesTuples R) :
    diagram (beUnderlying R) ⋙ (singletonEquivalence R hl).functor ≅
      BEAlgebra.forget R ⋙ DerivedCategory.Q := by
  change diagram (nerveMap (BEAlgebra.forget R) ≫ toSingleton R) ⋙ _ ≅ _
  rw [diagram_pre]
  exact Functor.isoWhiskerLeft _ (singletonIso R hl)

end BE

/-- Paper: Complete I.3.5.5.1, pp. 107–108. Formula on the entire cylinder
of a natural transformation, before restricting to individual vertices. -/
theorem mapTransformation_edge {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {X : SSet.{1}} (p : nerve D ⟶ X) {F G : C ⥤ D} (a : F ⟶ G) :
    (mapTransformation p a).edge = SSet.yonedaEquiv (curry (a.nerveHomotopy.h ≫ p)) := by
  erw [mapTransformation, ihomEdgeEquiv_symm_apply_edge, SSet.Homotopy.mk'_h]

end Masullo.Complete.EInfinity.CAlgEndpoint
