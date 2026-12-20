module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.AffineCharts
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.SiteComparison
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SmoothSite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Comparison.ZariskiRestriction
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ZariskiSite_Imports

/-! # The smooth Zariski site and restriction to opens

Restriction to the lattice of opens is continuous and cocontinuous.
On presheaves it factors through the small étale category, giving the
exactness needed to restrict injectives.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.SmoothSite.Zariski

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Hab
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ι" => Descent.smoothSchemes.ι
local notation "Zar" => Scheme.zariskiTopology
local notation "J" => (Functor.restrictedTopology ι Zar)

private theorem locallyDense : (ι).LocallyCoverDense Zar := by
  constructor
  intro Z T
  obtain ⟨U, hU⟩ := (Scheme.mem_grothendieckTopology_iff (P := @IsOpenImmersion)).mp T.property
  refine (Scheme.mem_grothendieckTopology_iff (P := @IsOpenImmersion)).mpr ⟨U, ?_⟩
  rintro _ _ ⟨j⟩
  have : IsOpenImmersion (U.f j) := U.map_prop j
  let g : (⟨U.X j, smooth_source Z (U.f j) inferInstance⟩ : SmSch) ⟶ Z :=
    ObjectProperty.homMk (U.f j)
  exact Sieve.image_mem_functorPushforward ι _ (f := g) (hU _ _ ⟨j⟩)

attribute [local instance] locallyDense

private theorem dense : smoothSpec.IsCoverDense J := by
  constructor
  intro Z
  rw [Functor.mem_restrictedTopology_iff]
  refine Scheme.zariskiTopology.superset_covering ?_ Z.obj.affineCover.mem_grothendieckTopology
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨j⟩
  have : IsOpenImmersion (Z.obj.affineCover.f j) := Z.obj.affineCover.map_prop j
  have he : Etale (Z.obj.affineCover.f j) := inferInstance
  let U : Z.obj.AffineEtale := @Scheme.AffineEtale.mk _ _ (Z.obj.affineCover.f j) he
  let A := (Descent.chartRings Z).obj (op U)
  let g : smoothSpec.obj (op A) ⟶ Z := ObjectProperty.homMk U.hom
  exact Sieve.image_mem_functorPushforward ι (Sieve.coverByImage smoothSpec Z)
    (f := g) (Presieve.in_coverByImage smoothSpec g)

variable (Y : SmSch)

local notation "U" => (opensToEtale Y.obj ⋙ SmoothSite.forget Y)
local notation "O" => (Opens.grothendieckTopology Y.obj)

private theorem cover : CoverPreserving O J U := by
  constructor
  intro V S hS
  rw [Functor.mem_restrictedTopology_iff, ← Sieve.functorPushforward_comp]
  let L := {p : Σ W, W ⟶ V // S p.2}
  let R (j : L) := j.val.1
  let f (j : L) : R j ⟶ V := j.val.2
  let C : (V : Scheme).OpenCover := {
    I₀ := L
    X := fun j => R j
    f := fun j => Y.obj.homOfLE (f j).le
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_, fun j => inferInstance⟩
      intro x
      obtain ⟨W, g, hg, hx⟩ := hS x.val x.property
      exact ⟨⟨⟨W, g⟩, hg⟩, ⟨x.val, hx⟩, Y.obj.homOfLE_apply' g.le x.val hx⟩ }
  refine (Scheme.mem_grothendieckTopology_iff (P := @IsOpenImmersion)).mpr ⟨C, ?_⟩
  rintro _ _ ⟨j⟩
  exact Sieve.image_mem_functorPushforward (U ⋙ ι) S (f := f j) j.property

private theorem common {X D : Scheme.{0}} {Z A B : D.Opens}
    (a : A ≤ Z) (b : B ≤ Z) (f : X ⟶ ↑A) (g : X ⟶ ↑B)
    (e : f ≫ D.homOfLE a = g ≫ D.homOfLE b) :
    ∃ r : X ⟶ ↑(A ⊓ B), r ≫ D.homOfLE inf_le_left = f ∧
      r ≫ D.homOfLE inf_le_right = g := by
  have e' : f ≫ A.ι = g ≫ B.ι := by
    have he := congrArg (fun m => m ≫ Z.ι) e
    simp only [Category.assoc, Scheme.homOfLE_ι] at he
    exact he
  have ht : Set.range (f ≫ A.ι) ⊆ Set.range (A ⊓ B).ι := by
    simp only [Scheme.Opens.range_ι, TopologicalSpace.Opens.coe_inf]
    refine Set.subset_inter ?_ ?_
    · rw [← A.range_ι]
      rintro _ ⟨x, rfl⟩
      exact ⟨f x, rfl⟩
    · rw [e', ← B.range_ι]
      rintro _ ⟨x, rfl⟩
      exact ⟨g x, rfl⟩
  refine ⟨IsOpenImmersion.lift (A ⊓ B).ι _ ht, ?_, ?_⟩
  · rw [← cancel_mono A.ι, Category.assoc, Scheme.homOfLE_ι]
    exact IsOpenImmersion.lift_fac _ _ ht
  · rw [← cancel_mono B.ι, Category.assoc, Scheme.homOfLE_ι, ← e']
    exact IsOpenImmersion.lift_fac _ _ ht

private theorem compatible : CompatiblePreserving.{1} J U := by
  constructor
  intro F Z S x hx A B X f g a b ha hb h
  obtain ⟨k, hk, hk'⟩ := common a.le b.le f.hom g.hom (congrArg (fun m => m.hom) h)
  let r : X ⟶ (U).obj (A ⊓ B) := ObjectProperty.homMk k
  let p : A ⊓ B ⟶ A := homOfLE inf_le_left
  let q : A ⊓ B ⟶ B := homOfLE inf_le_right
  have hp : r ≫ (U).map p = f := ObjectProperty.hom_ext _ hk
  have hq : r ≫ (U).map q = g := ObjectProperty.hom_ext _ hk'
  rw [← hp, ← hq, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp,
    types_comp_apply, types_comp_apply]
  exact congrArg (F.obj.map r.op) (hx p q ha hb (Subsingleton.elim _ _))

private theorem cocontinuous : (U).IsCocontinuous O J := by
  constructor
  intro V S hS
  rw [Functor.mem_restrictedTopology_iff] at hS
  change Sieve.functorPushforward ι S ∈ Scheme.zariskiTopology (V : Scheme) at hS
  obtain ⟨C, hC⟩ : ∃ C : (V : Scheme).OpenCover,
      Presieve.ofArrows C.X C.f ≤ (S.functorPushforward ι).arrows :=
    (Scheme.mem_grothendieckTopology_iff (P := @IsOpenImmersion)).mp hS
  intro x hx
  obtain ⟨j, y, hy⟩ := C.exists_eq ⟨x, hx⟩
  let W := (C.f j ≫ V.ι).opensRange
  have h : W ≤ V := by
    change Set.range (C.f j ≫ V.ι) ⊆ (V : Set _)
    rw [← V.range_ι]
    rintro _ ⟨t, rfl⟩
    exact ⟨C.f j t, rfl⟩
  let g := IsOpenImmersion.lift (C.f j ≫ V.ι) W.ι (by rw [W.range_ι]; exact le_rfl)
  have he : g ≫ C.f j = Y.obj.homOfLE h := by
    rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨W, homOfLE h, ?_, ⟨y, ?_⟩⟩
  · apply (Sieve.mem_functorPushforward_iff_of_full_of_faithful ι S ((U).map (homOfLE h))).mp
    have hh := (S.functorPushforward ι).downward_closed (hC _ _ ⟨j⟩) g
    erw [he] at hh
    exact hh
  · exact congrArg V.ι hy

/-- A smooth Zariski sheaf restricts to the opens of every smooth scheme. -/
public theorem continuous : (U).IsContinuous O J :=
  Functor.isContinuous_of_coverPreserving (compatible Y) (cover Y)

/-- A Zariski covering of an open subscheme lifts to its opens. -/
public theorem lift_cover : (U).IsCocontinuous O J := cocontinuous Y

/-- Every Zariski covering is an étale covering. -/
public theorem le_etale : J ≤
    Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.etaleTopology := by
  intro X S hS
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  exact Scheme.zariskiTopology_le_etaleTopology _ (Functor.mem_restrictedTopology_iff.mp hS)

private def ff : smoothSpec.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := Descent.smoothSchemes.ι)
    (smoothRings.fullyFaithfulι.op.comp _root_.AlgebraicGeometry.Spec.fullyFaithful)

private theorem full : smoothSpec.Full := ff.full
private theorem faithful : smoothSpec.Faithful := ff.faithful

attribute [local instance] full faithful dense continuous

local notation "M" => (ModuleCat Habiro : Type 1)

/-- Sheafification and injective resolutions exist on the smooth Zariski site. -/
public theorem sheaf_category : HasSheafify J M ∧ EnoughInjectives (Sheaf J M) :=
  AffineRestriction.sheaf_category J smoothSpec

/-- An injective sheaf on smooth schemes restricts to an injective on the opens. -/
public theorem opens_injective (I : Sheaf J M) (hi : Injective I) :
    Injective (((U).sheafPushforwardContinuous M O J).obj I) := by
  apply (sheafToPresheaf O M).injective_of_map_injective
  let G := ModuleCat.uliftFunctor.{1,0} Habiro
  have h := AffineRestriction.dense_local smoothSpec J G I hi
  have h' := AffineRestriction.restrict_injective (SmoothSite.forget Y).op
    (SmoothSite.exactIndex Y) _ h.injective_full
  let W := ((Functor.whiskeringRight Y.obj.Etaleᵒᵖ _ _).obj G)
  have h'' : Injective ((SmoothSite.forget Y).op ⋙ I.obj) := W.injective_of_map_injective h'
  let u := opensToEtale Y.obj
  have : PreservesFiniteLimits (u.op.lan : (_ ⥤ M) ⥤ (_ ⥤ M)) :=
    Stacks.Topology.lan_preservesFiniteLimits_of_flat u (fun V => by
      have : IsFiltered (CostructuredArrow u.op V) :=
        IsFiltered.of_equivalence (structuredArrowOpEquivalence u (unop V))
      infer_instance)
  exact (u.op.lanAdjunction M).map_injective _ h''

end Masullo.Complete.UncompletedCrystalline.SmoothSite.Zariski
