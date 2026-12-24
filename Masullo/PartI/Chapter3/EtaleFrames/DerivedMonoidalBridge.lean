module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Algebra
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Singleton
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_BaseChange
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedQuasicategoryPilot
public import Masullo.PartI.Chapter2.Crystals.RawChartProjection
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.HodgeTateSiteProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# From the strict bar comparison to the derived quasicategory

Paper: Complete I.2.1.2.1, pp. 55–56, I.3.2.1.4, pp. 84–85.
The geometric comparison uses the change of bar identification in
`rawIso_sections`. Over the Taylor ring we take derived scalar extension
before mapping the entire natural transformation into the localization.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex MonoidalCategory
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "X(" A ")" => smoothSpec.obj (op A)
local notation "glob" => (globalAlgebra ⋙ ChainAlgebra.evaluation (CommRingCat.of Habiro))
local notation "ιD" => DerivedCategory.Plus.ι
local notation "G" => TotalDerivedExtensionScalars.functor (CosimplicialCup.scalarExtension taylor)

section Graded

namespace GradedProduct
variable {R : CommRingCat.{0}} {H K : ℤ → ModuleCat.{0} R}
  (P : GradedProduct H) (e : ∀ i, H i ≅ K i)

private def via (i j : ℤ) : K i →ₗ[R] K j →ₗ[R] K (i+j) :=
  ((P.mul i j).compl₁₂ (e i).inv.hom (e j).inv.hom).compr₂ (e (i+j)).hom.hom

private theorem via_apply (i j : ℤ) (x : H i) (y : H j) :
    via P e i j ((e i).hom x) ((e j).hom y) = (e (i+j)).hom (P.mul i j x y) := by
  change (e (i+j)).hom (P.mul i j ((e i).inv ((e i).hom x)) ((e j).inv ((e j).hom y))) = _
  rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]

private theorem via_heq {i j : ℤ} (d : i = j) {x : H i} {y : H j} (h : HEq x y) :
    HEq ((e i).hom x) ((e j).hom y) := by
  subst j
  rw [eq_of_heq h]

/-- Transport a graded product through a family of linear isomorphisms. -/
def transfer : GradedProduct K where
  mul := via P e
  one := (e 0).hom P.one
  left i x := by
    obtain ⟨a,rfl⟩ := (e i).toLinearEquiv.surjective x
    erw [via_apply]
    exact via_heq e (zero_add i) (P.left i a)
  right i x := by
    obtain ⟨a,rfl⟩ := (e i).toLinearEquiv.surjective x
    erw [via_apply]
    exact via_heq e (add_zero i) (P.right i a)
  assoc i j k x y z := by
    obtain ⟨a,rfl⟩ := (e i).toLinearEquiv.surjective x
    obtain ⟨b,rfl⟩ := (e j).toLinearEquiv.surjective y
    obtain ⟨c,rfl⟩ := (e k).toLinearEquiv.surjective z
    erw [via_apply P e i j a b, via_apply P e j k b c, via_apply, via_apply]
    exact via_heq e (add_assoc i j k) (P.assoc i j k a b c)
  comm i j x y := by
    obtain ⟨a,rfl⟩ := (e i).toLinearEquiv.surjective x
    obtain ⟨b,rfl⟩ := (e j).toLinearEquiv.surjective y
    erw [via_apply, via_apply, ← map_zsmul]
    exact via_heq e (add_comm i j) (P.comm i j a b)

/-- The family of isomorphisms as an isomorphism of graded monoids. -/
def transferEquivalence : Equivalence P (P.transfer e) where
  iso := e
  one := by rfl
  mul i j x y := (via_apply P e i j x y).symm

theorem transferEquivalence_iso (i : ℤ) : (P.transferEquivalence e).iso i = e i := by rfl

end GradedProduct

open InjectionBar External BarrattEccles

variable {R : CommRingCat.{0}} (A : ChainAlgebra R)
local notation "pt" => FintypeCat.of (Fin 1)
local notation "F" => constantFlag 1 ⦋0⦌
local notation "real" => Functor.obj (realization R) A

/-- Inclusion as a natural transformation on the entire category of injection algebras. -/
@[expose] def singletonComparison (R : CommRingCat.{0}) :
    ChainAlgebra.evaluation R ⟶ realization R where
  app := singletonToRealization
  naturality _ _ f := (singletonToRealization_natural _ f).symm

/-- Singleton and realization have canonically isomorphic cohomology. -/
def singletonIso (p : ℤ) : (A.level pt).homology p ≅ (real).homology p :=
  letI := singletonToRealization_quasiIso A
  asIso (homologyMap (singletonToRealization A) p)

theorem singletonIso_hom (p : ℤ) : (singletonIso A p).hom =
    homologyMap (singletonToRealization A) p := by rfl

/-- The graded product on the homotopy colimit, computed on representatives below. -/
def realizationGraded : GradedProduct (R := R) (fun i ↦ (real).homology i) :=
  (singletonGraded A).transfer (singletonIso A)

def realizationEquivalence : GradedProduct.Equivalence (singletonGraded A) (realizationGraded A) :=
  (singletonGraded A).transferEquivalence (singletonIso A)

theorem realizationEquivalence_iso (p : ℤ) :
    ((realizationEquivalence A).iso p).hom = homologyMap (singletonToRealization A) p := by rfl

/-- Every pair of classes admits representatives at the singleton. For any such
choice, either binary vertex computes the product via the actual entry map. -/
theorem realizationGraded_entry (a : («EΣ» 2).obj (.op ⦋0⦌)) (p q : ℤ)
    (b : (real).homology p) (d : (real).homology q) :
    ∃ (x : (A.level pt).X p) (y : (A.level pt).X q),
      Represents (X := real) b ((singletonToRealization A).f p x) ∧
      Represents (X := real) d ((singletonToRealization A).f q y) ∧
      Represents (X := real) ((realizationGraded A).mul p q b d)
        ((vertices (replacement A)).f (p+q) (entry F F A a p q x y)) := by
  let e := realizationEquivalence A
  obtain ⟨u,rfl⟩ := (e.iso p).toLinearEquiv.surjective b
  obtain ⟨v,rfl⟩ := (e.iso q).toLinearEquiv.surjective d
  obtain ⟨x,hx⟩ := exists_rep u
  obtain ⟨y,hy⟩ := exists_rep v
  refine ⟨x,y,hx.map (singletonToRealization A),hy.map (singletonToRealization A),?_⟩
  erw [← e.mul]
  exact singletonToRealization_entry A a p q hx hy

/-- The product and unit already defined on the additive affine total. -/
@[expose] def affineGraded (Y : Scheme.{0}ᵒᵖ) :
    GradedProduct (R := CommRingCat.of Habiro) (fun i ↦ (allAffine.obj Y).homology i) where
  mul := allAffineProduct Y
  one := allAffineUnit Y
  left := allAffineProduct_left Y
  right := allAffineProduct_right Y
  assoc := allAffineProduct_assoc Y
  comm := allAffineProduct_comm Y

/-- The comparison of the two models as a graded isomorphism. -/
@[expose] def comparisonGraded (Y : Scheme.{0}ᵒᵖ) :
    GradedProduct.Equivalence (singletonGraded (globalAlgebra.obj Y)) (affineGraded Y) where
  iso := comparisonIso Y
  one := rfl
  mul := comparisonIso_product Y

/-- A product-preserving comparison out of the realization, through the singleton. -/
@[expose] def realizationToAffine (Y : Scheme.{0}ᵒᵖ) :
    GradedProduct.Equivalence (realizationGraded (globalAlgebra.obj Y)) (affineGraded Y) :=
  (realizationEquivalence _).symm.trans (comparisonGraded Y)

end Graded

/-- The additive comparison as an isomorphism over the Habiro ring. -/
def barIso (Y : Scheme.{0}ᵒᵖ) : Q.obj ((glob).obj Y) ≅ Q.obj (allAffine.obj Y) :=
  @asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (comparisonMap_quasiIso Y))

theorem barIso_hom (Y : Scheme.{0}ᵒᵖ) : (barIso Y).hom = Q.map (comparisonMap.app Y) := by rfl

theorem barIso_natural {Y Z : Scheme.{0}ᵒᵖ} (f : Y ⟶ Z) :
    Q.map ((glob).map f) ≫ (barIso Z).hom = (barIso Y).hom ≫ Q.map (allAffine.map f) := by
  rw [barIso_hom, barIso_hom, ← Q.map_comp, comparisonMap.naturality, Q.map_comp]

section Site

variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))

/-- The geometric comparison with the singleton of the global algebra. -/
def siteToGlobal : (ιD).obj (cohomology X) ≅ Q.obj ((glob).obj (op X.obj)) :=
  rawIso X ≪≫ rawBarChange.app (op X) ≪≫ (barIso (op X.obj)).symm

/-- Comparison with the sections of an arbitrary chart hypermodel. -/
def globalToSections : Q.obj ((glob).obj (op X.obj)) ≅ M.sections :=
  barIso (op X.obj) ≪≫ allAffineSectionsIso X M

theorem siteToGlobal_sections :
    (siteToGlobal X).hom ≫ (globalToSections X M).hom = (SiteMultiplication.e X M).hom := by
  dsimp only [siteToGlobal, globalToSections, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact rawIso_sections X M

variable {X Y : SmSch} (f : X ⟶ Y)

theorem siteToGlobal_natural :
    (ιD).map (rawPB f) ≫ (siteToGlobal X).hom =
      (siteToGlobal Y).hom ≫ Q.map ((glob).map f.hom.op) := by
  have h : Q.map (allAffine.map f.hom.op) ≫ rawBarChange.hom.app (op X) =
      rawBarChange.hom.app (op Y) ≫ Q.map (allAffine.map f.hom.op) :=
    rawBarChange.hom.naturality f.op
  apply (cancel_mono (barIso (op X.obj)).hom).mp
  dsimp only [siteToGlobal, Iso.trans_hom, Iso.symm_hom, Iso.app_hom]
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, raw_square, Category.assoc, h, Category.assoc, Category.assoc,
    barIso_natural, Category.assoc, Iso.inv_hom_id_assoc]

theorem globalToSections_natural (M : HyperModel ⊥ (chartRule X))
    (N : HyperModel ⊥ (chartRule Y)) :
    Q.map ((glob).map f.hom.op) ≫ (globalToSections X M).hom =
      (globalToSections Y N).hom ≫ rawSectionsPullback f M N := by
  apply (cancel_epi (siteToGlobal Y).hom).mp
  rw [← Category.assoc, ← siteToGlobal_natural, Category.assoc, siteToGlobal_sections,
    ← Category.assoc, siteToGlobal_sections, rawPB_sections]

end Site

section Products

open SiteMultiplication

variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))

/-- The geometric derived product transported to the underlying global complex. -/
def globalCup :=
  tensorMap (siteToGlobal X).inv (siteToGlobal X).inv ≫ μsite X ≫ (siteToGlobal X).hom

/-- The corresponding unit. -/
def globalOne := ηsite X ≫ (siteToGlobal X).hom

theorem siteToGlobal_respects :
    Respects (siteToGlobal X).hom (μsite X) (ηsite X) (globalCup X) (globalOne X) := by
  refine ⟨?_, rfl⟩
  unfold PreservesCup globalCup
  rw [tensorMap_comp_assoc, Iso.hom_inv_id, tensorMap_id, Category.id_comp]

/-- Through the additive comparison this is the independently defined product
on sections for every choice of hypermodel. -/
theorem globalToSections_respects :
    Respects (globalToSections X M).hom (globalCup X) (globalOne X) (μcharts X M) (ηcharts X M) := by
  have h := (Respects.symm _ (siteToGlobal_respects X)).trans
    (show Respects (e X M).hom _ _ _ _ from ⟨comparison_cup X M, comparison_unit X M⟩)
  rw [← siteToGlobal_sections, Iso.inv_hom_id_assoc] at h
  exact h

/-- Comparison of the singleton on a smooth affine with the common affine nerve. -/
def globalToAffine (A : SmoothZ) := (siteToGlobal X(A)).symm ≪≫ affineIso A

theorem globalToAffine_respects (A : SmoothZ) :
    Respects (globalToAffine A).hom (globalCup X(A)) (globalOne X(A))
      (cupD (common habiroData A)) (unitD (common habiroData A)) :=
  (Respects.symm _ (siteToGlobal_respects X(A))).trans (affine_respects A)

/-- Any specialization for which the affine naturality theorem applies also
identifies the global pullback with the common-nerve pullback. -/
theorem globalToAffine_natural {A B : SmoothZ} (φ : A ⟶ B) {S : Type} [CommRing S]
    (f : Habiro →+* S) {c : Polynomial ℤ} (hc : c ∈ primePowerScalars)
    (hf : f (algebraMap (Polynomial ℤ) Habiro c) = 0) :
    let T := (scalarExtension f).functor
    T.map (Q.map ((glob).map (smoothSpec.map φ.op).hom.op)) ≫ T.map (globalToAffine B).hom =
      T.map (globalToAffine A).hom ≫ T.map ((derivedTotalFunctor habiroData).map φ) := by
  let T := (scalarExtension f).functor
  have h := siteToGlobal_natural (smoothSpec.map φ.op)
  apply (cancel_epi (T.map (siteToGlobal X(A)).hom)).mp
  dsimp only [globalToAffine, Iso.trans_hom, Iso.symm_hom]
  erw [← Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp, Category.assoc,
    ← Functor.map_comp (T) (siteToGlobal X(B)).hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← Functor.map_comp (T) (siteToGlobal X(A)).hom, Iso.hom_inv_id_assoc]
  exact affine_natural φ f hc hf

end Products

namespace DerivedComparison

open SSet MonoidalClosed
open DerivedPilot (derived edge project edge_equivalence realize realize_edge)

local notation "Sch" => (Schemeᵒᵖ : Type 1)

/-- The strict transformation after functorial derived Taylor base change. -/
@[expose] def strict : (glob) ⋙ changeComplex taylor ⟶ allAffine ⋙ changeComplex taylor :=
  Functor.whiskerRight comparisonMap (changeComplex taylor)

/-- The entire cylinder on the nerve of schemes, including all higher simplices. -/
@[expose] def homotopy : SSet.Homotopy (nerveMap ((glob) ⋙ changeComplex taylor) ≫ project)
    (nerveMap (allAffine ⋙ changeComplex taylor) ≫ project) :=
  strict.nerveHomotopy.postcomp project

/-- The comparison edge of the functor quasicategory. -/
def transformation : Δ[1] ⟶ (ihom (nerve Sch)).obj derived :=
  curry homotopy.h

theorem transformation_source :
    ihomObj₀Equiv _ _ (transformation.app _ (stdSimplex.obj₀Equiv.symm 0)) =
      nerveMap ((glob) ⋙ changeComplex taylor) ≫ project := by
  erw [ihomObj₀Equiv_app, transformation, uncurry_curry, lift_const_zero_eq_comp_ι₀,
    Category.id_comp]
  exact homotopy.h₀

theorem transformation_target :
    ihomObj₀Equiv _ _ (transformation.app _ (stdSimplex.obj₀Equiv.symm 1)) =
      nerveMap (allAffine ⋙ changeComplex taylor) ≫ project := by
  erw [ihomObj₀Equiv_app, transformation, uncurry_curry, lift_const_one_eq_comp_ι₁,
    Category.id_comp]
  exact homotopy.h₁

theorem transformation_eval (Y : Sch) :
    SSet.yonedaEquiv (transformation ≫ evalAt (K := nerve Sch) (nerveEquiv.symm Y) derived) =
      (edge (strict.app Y)).edge := by
  erw [transformation, curry_evalAt, SSet.yonedaEquiv_comp, yonedaEquiv_lift_const_id,
    homotopy, SSet.Homotopy.postcomp_h, NatTrans.comp_app, types_comp_apply,
    NatTrans.nerveHomotopy_h_app_verticalEdge]
  rfl

theorem component_equivalence (Y : Sch) : (edge (strict.app Y)).IsEquivalence :=
  edge_equivalence _ (changeComplex_quasiIso taylor _ (comparisonMap_quasiIso Y))

/-- Paper: Complete I.2.1.2.1, pp. 55–56. A single equivalence in the
functor quasicategory of diagrams with values in the derived quasicategory. -/
theorem transformation_equivalence :
    (Edge.mk' (SSet.yonedaEquiv transformation)).IsEquivalence := by
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective x
  refine (Edge.isEquivalence_iff_of_edge_eq (e := edge (strict.app Y)) ?_).mp
    (component_equivalence Y)
  rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, transformation_eval]

theorem realize_comparison (Y : Sch) :
    realize (edge (strict.app Y)) ≫ (changeIso taylor).hom.app (allAffine.obj Y) =
      (changeIso taylor).hom.app ((glob).obj Y) ≫ (G).map (barIso Y).hom := by
  rw [realize_edge, barIso_hom]
  exact (changeIso taylor).hom.naturality (comparisonMap.app Y)

/-- The image of the specified edge, read in the ordinary derived category
using the two canonical comparisons with derived extension of scalars. -/
def realized (Y : Sch) :=
  (changeIso taylor).inv.app ((glob).obj Y) ≫ realize (edge (strict.app Y)) ≫
    (changeIso taylor).hom.app (allAffine.obj Y)

theorem realized_eq (Y : Sch) : realized Y = (G).map (barIso Y).hom := by
  rw [realized, realize_comparison, Iso.inv_hom_id_app_assoc]

section Geometry

open SiteMultiplication

variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))

/-- Pass along the actual comparison edge and then to sections. -/
def toSections := realized (op X.obj) ≫ (G).map (allAffineSectionsIso X M).hom

theorem toSections_eq : toSections X M = (G).map (globalToSections X M).hom := by
  rw [toSections, realized_eq, ← Functor.map_comp]
  rfl

theorem toSections_respects :
    Respects (toSections X M) (baseCup taylor (globalCup X)) ((G).map (globalOne X))
      (baseCup taylor (μcharts X M)) ((G).map (ηcharts X M)) := by
  rw [toSections_eq]
  exact (globalToSections_respects X M).baseChange taylor

/-- With the geometric bar correction, the edge recovers the raw site comparison. -/
theorem realized_raw :
    (G).map (siteToGlobal X).hom ≫ realized (op X.obj) =
      (G).map (rawIso X).hom ≫ (G).map (rawBarChange.hom.app (op X)) := by
  rw [realized_eq, ← Functor.map_comp, ← Functor.map_comp]
  dsimp only [siteToGlobal, Iso.trans_hom, Iso.symm_hom, Iso.app_hom]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem toSections_site :
    (G).map (siteToGlobal X).hom ≫ toSections X M = (G).map (e X M).hom := by
  rw [toSections_eq, ← Functor.map_comp, siteToGlobal_sections]

theorem toSections_rawPB {X Y : SmSch} (f : X ⟶ Y)
    (M : HyperModel ⊥ (chartRule X)) (N : HyperModel ⊥ (chartRule Y)) :
    (G).map ((ιD).map (rawPB f)) ≫ (G).map (siteToGlobal X).hom ≫ toSections X M =
      (G).map (siteToGlobal Y).hom ≫ toSections Y N ≫ (G).map (rawSectionsPullback f M N) := by
  rw [toSections_site, ← Category.assoc _ (toSections Y N), toSections_site,
    ← Functor.map_comp, ← Functor.map_comp, rawPB_sections]

/-- On an affine the component of the comparison continues through the corrected
bar identification to the geometric whole-chart isomorphism. -/
theorem realized_affine (A : SmoothZ) :
    realized (op X(A).obj) ≫ (G).map ((rawBarChange.app (op X(A))).inv ≫
      (rawIso X(A)).inv ≫ (affineIso A).hom) = (G).map (globalToAffine A).hom := by
  rw [realized_eq, ← Functor.map_comp]
  dsimp only [globalToAffine, siteToGlobal, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv]
  simp only [Category.assoc]

theorem toAffine_respects (A : SmoothZ) :
    Respects ((G).map (globalToAffine A).hom)
      (baseCup taylor (globalCup X(A))) ((G).map (globalOne X(A)))
      (baseCup taylor (cupD (common habiroData A))) ((G).map (unitD (common habiroData A))) :=
  (globalToAffine_respects A).baseChange taylor

end Geometry

section SiteDiagram

open DerivedPilot (vertex endpoint component atVertex)
open SSet.HomotopyCategory

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Ch" => CochainComplex (ModuleCat Sh : Type 1) ℤ

private theorem liftIso {U V : Ch} (i : Q.obj U ≅ Q.obj V) :
    ∃ e : Edge (vertex U) (vertex V), e.IsEquivalence ∧ realize e = i.hom := by
  let F := DerivedPilot.comparison.functor
  let j := atVertex U ≪≫ i ≪≫ (atVertex V).symm
  obtain ⟨g,hg⟩ := F.map_surjective j.hom
  obtain ⟨e,rfl⟩ := homMk_surjective g
  refine ⟨e, ?_, ?_⟩
  · rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    have : IsIso (F.map (homMk e)) := hg.symm ▸ j.isIso_hom
    exact isIso_of_reflects_iso _ F
  · change (atVertex U).inv ≫ F.map (homMk e) ≫ (atVertex V).hom = _
    rw [hg]
    dsimp only [j, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

variable (X : SmSch)

/-- A cochain representative for the derived extension of the site object. -/
def siteModel : Ch := Q.objPreimage ((G).obj ((ιD).obj (cohomology X)))

def siteModelIso : Q.obj (siteModel X) ≅ (G).obj ((ιD).obj (cohomology X)) :=
  Q.objObjPreimageIso _

local notation "topF" => (Descent.smoothSchemes.ι.op ⋙ (glob) ⋙ changeComplex taylor)

/-- The ordinary component including both changes of model. -/
def siteIso : Q.obj (siteModel X) ≅ Q.obj ((topF).obj (op X)) :=
  siteModelIso X ≪≫ (G).mapIso (siteToGlobal X) ≪≫ ((changeIso taylor).app _).symm

/-- Equivalence from the site object to the global algebra in the localization. -/
def siteEdge : Edge (vertex (siteModel X)) (vertex ((topF).obj (op X))) :=
  (liftIso (siteIso X)).choose

theorem siteEdge_equivalence : (siteEdge X).IsEquivalence :=
  (liftIso (siteIso X)).choose_spec.1

theorem realize_siteEdge : realize (siteEdge X) = (siteIso X).hom :=
  (liftIso (siteIso X)).choose_spec.2

private theorem simultaneous :
    ∃ H : Δ[1] ⊗ nerve SmSchᵒᵖ ⟶ derived,
      endpoint H 1 = nerveMap (topF) ≫ project ∧
      ∀ X : SmSchᵒᵖ, component H (nerveEquiv.symm X) =
        SSet.yonedaEquiv.symm (siteEdge X.unop).edge := by
  refine DerivedPilot.transport _ (K := nerve SmSchᵒᵖ) (fun X ↦ nerveEquiv.symm X)
    nerveEquiv.symm.injective (fun X ↦ siteEdge X.unop) (fun X ↦ siteEdge_equivalence X.unop) ?_
  intro X
  exact congrArg (project.app _) (nerveMap_app_mk₀ (topF) X)

/-- All higher naturality data, with the global diagram fixed. -/
def sitePrism : Δ[1] ⊗ nerve SmSchᵒᵖ ⟶ derived := simultaneous.choose

theorem sitePrism_top : endpoint sitePrism 1 = nerveMap (topF) ≫ project :=
  simultaneous.choose_spec.1

theorem sitePrism_component :
    component sitePrism (nerveEquiv.symm (op X)) = SSet.yonedaEquiv.symm (siteEdge X).edge :=
  simultaneous.choose_spec.2 _

/-- A coherent lift of the site diagram to the derived quasicategory. -/
@[expose] def siteDiagram : nerve SmSchᵒᵖ ⟶ derived := endpoint sitePrism 0

theorem siteDiagram_obj :
    siteDiagram.app (.op ⦋0⦌) (nerveEquiv.symm (op X)) = vertex (siteModel X) :=
  DerivedPilot.endpoint_zero sitePrism (sitePrism_component X)

def siteTransformation : Δ[1] ⟶ (ihom (nerve SmSchᵒᵖ)).obj derived :=
  (ihomSwapEquiv _ _ _).symm (curry sitePrism)

theorem siteTransformation_ends (i : Fin 2) :
    ihomObj₀Equiv _ _ (siteTransformation.app _ (stdSimplex.obj₀Equiv.symm i)) =
      endpoint sitePrism i := by
  rw [← ihomSwapEquiv_evalAt, siteTransformation, Equiv.apply_symm_apply, curry_evalAt]
  rfl

theorem siteTransformation_eval :
    siteTransformation ≫ evalAt (K := nerve SmSchᵒᵖ) (nerveEquiv.symm (op X)) derived =
      SSet.yonedaEquiv.symm (siteEdge X).edge := by
  erw [← ihomObj₀Equiv_ihomSwapEquiv_app, siteTransformation, Equiv.apply_symm_apply,
    ihomObj₀Equiv_app, uncurry_curry]
  exact sitePrism_component X

theorem siteTransformation_equivalence :
    (Edge.mk' (SSet.yonedaEquiv siteTransformation)).IsEquivalence := by
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective x
  refine (Edge.isEquivalence_iff_of_edge_eq (e := siteEdge Y.unop) ?_).mp
    (siteEdge_equivalence Y.unop)
  rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
    siteTransformation_eval Y.unop, Equiv.apply_symm_apply]

variable {X Y : SmSch} (f : X ⟶ Y)

/-- Pullback read from the lower face of the same prism. -/
def pull : Edge (vertex (siteModel Y)) (vertex (siteModel X)) :=
  ((nerve.edgeMk f.op).map siteDiagram).ofEq (siteDiagram_obj Y) (siteDiagram_obj X)

theorem pull_square :
    homMk (pull f) ≫ homMk (siteEdge X) =
      homMk (siteEdge Y) ≫ homMk (edge ((topF).map f.op)) := by
  refine DerivedPilot.square sitePrism (nerve.edgeMk f.op) _ _ _ _
    (sitePrism_component Y) (sitePrism_component X)
    (Edge.ofEq_edge ((nerve.edgeMk f.op).map siteDiagram) (siteDiagram_obj Y) (siteDiagram_obj X)).symm ?_
  rw [sitePrism_top, NatTrans.comp_app, types_comp_apply, nerve.edgeMk_edge, nerveMap_app_mk₁]
  rfl

private theorem pull_realize_square :
    realize (pull f) ≫ (siteIso X).hom =
      (siteIso Y).hom ≫ Q.map ((topF).map f.op) := by
  rw [← realize_siteEdge, ← realize_siteEdge, ← realize_edge,
    ← DerivedPilot.realize_comp, ← DerivedPilot.realize_comp]
  apply DerivedPilot.realize_congr
  exact (homMk_comp_homMk ((pull f).compStruct (siteEdge X))).symm.trans
    ((pull_square f).trans (homMk_comp_homMk ((siteEdge Y).compStruct _)))

private theorem siteIso_pull :
    (G).map ((ιD).map (rawPB f)) ≫ (G).map (siteToGlobal X).hom ≫
      (changeIso taylor).inv.app ((glob).obj (op X.obj)) =
    (G).map (siteToGlobal Y).hom ≫ (changeIso taylor).inv.app ((glob).obj (op Y.obj)) ≫
      Q.map ((topF).map f.op) := by
  have h : (G).map (Q.map ((glob).map f.hom.op)) ≫
      (changeIso taylor).inv.app ((glob).obj (op X.obj)) =
    (changeIso taylor).inv.app ((glob).obj (op Y.obj)) ≫ Q.map ((topF).map f.op) :=
    (changeIso taylor).inv.naturality ((glob).map f.hom.op)
  rw [← Category.assoc, ← Functor.map_comp, siteToGlobal_natural, Functor.map_comp,
    Category.assoc, h]

/-- Paper: Complete I.2.1.2.1, p. 56. On the ordinary derived category the
coherent restriction is exactly the original raw pullback after base change. -/
theorem realize_pull :
    realize (pull f) ≫ (siteModelIso X).hom =
      (siteModelIso Y).hom ≫ (G).map ((ιD).map (rawPB f)) := by
  have h := pull_realize_square f
  dsimp only [siteIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv] at h
  apply (cancel_mono ((G).map (siteToGlobal X).hom ≫
    (changeIso taylor).inv.app ((glob).obj (op X.obj)))).mp
  rw [Category.assoc, h]
  simp only [Category.assoc]
  exact congrArg (fun g ↦ (siteModelIso Y).hom ≫ g) (siteIso_pull f).symm

/-- The two successive equivalences, read with the fixed endpoint identifications,
give the geometric change of the raw bar comparison. -/
theorem realize_composite (X : SmSch) :
    realize (siteEdge X) ≫ realize (edge (strict.app (op X.obj))) ≫
        (changeIso taylor).hom.app (allAffine.obj (op X.obj)) =
      (siteModelIso X).hom ≫ (G).map (rawIso X).hom ≫ (G).map (rawBarChange.hom.app (op X)) := by
  rw [← realized_raw, realized, realize_siteEdge]
  dsimp only [siteIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv]
  simp only [Category.assoc]

end SiteDiagram
end DerivedComparison
end Masullo.Complete.EInfinity
