module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Faithful

/-! # Common affine refinements on intersections of target opens

The intersection itself need not be affine. Work over a finite principal
cover of the test instead, and include all generator images at each step.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
open Masullo.Foundations.ChartSite
variable {Y : SmSch} {U : Test Y}

@[expose] def asTest {L K : Label (etaleRings Y)} (f : L ⟶ K) : chartTest L ⟶ chartTest K :=
  ⟨⟨(etaleRings Y).map f.base, f.labels⟩,
    EtaleChart.affineEtale_w ((chartScheme Y).map f.base).unop⟩

/-- A morphism between two labelled charts has no extra data imposed
on its underlying test map. -/
theorem asTest_full {L K : Label (etaleRings Y)} (g : chartTest L ⟶ chartTest K) :
    ∃ f : L ⟶ K, asTest f = g := by
  have : (chartScheme Y).IsEquivalence :=
    (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).isEquivalence_inverse
  let a : ((chartScheme Y).obj K.chart).unop ⟶ ((chartScheme Y).obj L.chart).unop :=
    MorphismProperty.CostructuredArrow.homMk g.val.base.hom.op trivial g.over
  obtain ⟨b,hb⟩ := (chartScheme Y).map_surjective a.op
  have e : (etaleRings Y).map b = g.val.base :=
    ObjectProperty.hom_ext _ (congrArg (fun z => z.unop.left.unop) hb)
  exact ⟨⟨b, by rw [e]; exact g.val.labels⟩, Test.Hom.ext (Presented.Hom.ext e)⟩

theorem unique_from_open {T V : Test Y} (h : IsOpenImmersion T.into)
    (f g : T ⟶ V) : f = g := by
  apply Test.Hom.ext
  apply Presented.Hom.ext
  apply ObjectProperty.hom_ext
  exact Spec.map_injective ((cancel_mono T.into).mp (f.over.trans g.over.symm))

private theorem precompose_iso {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : IsIso f) (hg : IsOpenImmersion g) : IsOpenImmersion (f ≫ g) :=
  IsOpenImmersion.comp f g

/-- Return the chosen small representative of the given open chart.
Its range is independent of the representative. -/
theorem represented {r : U.pres.ring.obj} (D : Piece U r) :
    IsOpenImmersion ((chartScheme Y).obj D.index).unop.hom ∧
    Set.range ((chartScheme Y).obj D.index).unop.hom ⊆ Set.range D.chart.hom := by
  let e := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
  let d := (e.unitIso.app (op D.chart)).unop
  have hl : IsIso (Spec.map d.hom.left.unop) := by
    let a : d.hom.left.unop ≫ d.inv.left.unop = 𝟙 _ :=
      congrArg (fun t => t.left.unop) d.inv_hom_id
    let b : d.inv.left.unop ≫ d.hom.left.unop = 𝟙 _ :=
      congrArg (fun t => t.left.unop) d.hom_inv_id
    have : IsIso d.hom.left.unop := ⟨d.inv.left.unop,a,b⟩
    infer_instance
  have w : Spec.map d.hom.left.unop ≫ D.chart.hom = ((chartScheme Y).obj D.index).unop.hom :=
    EtaleChart.affineEtale_w d.hom
  rw [← w]
  exact ⟨precompose_iso _ _ hl D.embedding, fun _ ⟨x,hx⟩ => ⟨Spec.map d.hom.left.unop x,hx⟩⟩

private theorem inside (W : Y.obj.Opens) (x : PrimeSpectrum U.pres.ring.obj) (hx : U.into x ∈ W) :
    ∃ r : U.pres.ring.obj, x ∈ PrimeSpectrum.basicOpen r ∧
      ∃ D : Piece U r, Set.range D.chart.hom ⊆ (W : Set Y.obj) := by
  obtain ⟨R,v,hv,hy,hw⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  let T := U.into ⁻¹ᵁ v.opensRange
  obtain ⟨_,⟨r,rfl⟩,hr,he⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ T from hy) T.isOpen
  let g := Spec.map (loc U r).hom
  have hg : Set.range g = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum U.pres.ring.obj)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  have hs : Set.range (g ≫ U.into) ⊆ Set.range v := by
    rintro _ ⟨z,rfl⟩
    apply he
    exact (Set.ext_iff.mp hg (g z)).mp ⟨z,rfl⟩
  let w := IsOpenImmersion.lift v (g ≫ U.into) hs
  refine ⟨r,hr,⟨Scheme.AffineEtale.mk v,hv,ObjectProperty.homMk (Spec.preimage w),?_⟩,hw⟩
  change Spec.map (Spec.preimage w) ≫ v = g ≫ U.into
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

section
open Classical

variable {ι : Type} [Fintype ι] (L : ι → Label (etaleRings Y))

private theorem enter {r : U.pres.ring.obj} (D : Piece U r)
    (h : ∀ i, IsOpenImmersion (chartTest (L i)).into)
    (hw : ∀ i, Set.range D.chart.hom ⊆ Set.range (chartTest (L i)).into) :
    ∃ K : Label (etaleRings Y), K.chart = D.index ∧ ∀ i, Nonempty (L i ⟶ K) := by
  let B := (etaleRings Y).obj D.index
  let v := ((chartScheme Y).obj D.index).unop.hom
  have h' (i) : Set.range v ⊆ Set.range (chartTest (L i)).into :=
    (represented D).2.trans (hw i)
  let g (i) := IsOpenImmersion.lift (chartTest (L i)).into v (h' i)
  let f (i) : (chartTest (L i)).pres.ring ⟶ B := ObjectProperty.homMk (Spec.preimage (g i))
  obtain ⟨T⟩ := (generatingSets_filtered B).nonempty
  let w := T.val ∪ Finset.univ.biUnion fun i => (L i).generators.val.image (f i).hom
  have ht : T.val ⊆ w := Finset.subset_union_left
  let K : Label (etaleRings Y) :=
    ⟨D.index,⟨w,top_unique (T.property.symm.trans_le (Algebra.adjoin_mono ht))⟩⟩
  refine ⟨K,rfl,fun i => ?_⟩
  have hm : ∀ x ∈ (L i).generators.val, (f i).hom x ∈ w := fun _ hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem (f i).hom hx⟩)
  have ho : Spec.map (f i).hom ≫ (chartTest (L i)).into = v :=
    (congrArg (· ≫ (chartTest (L i)).into) (Spec.map_preimage (g i))).trans
      (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨(asTest_full (L := L i) (K := K) ⟨⟨f i,hm⟩,ho⟩).choose⟩

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. A finite family
of choices of affine open in the target admits simultaneous refinements
over a principal cover of the test. All comparison arrows respect lists. -/
theorem common_cover (U : Test Y) (h : ∀ i, IsOpenImmersion (chartTest (L i)).into)
    (w : ∀ i, Set.range U.into ⊆ Set.range (chartTest (L i)).into) :
    ∃ s : Finset U.pres.ring.obj, Ideal.span (s : Set U.pres.ring.obj) = ⊤ ∧
      ∀ r ∈ s, ∃ (V : Test Y) (f : U ⟶ V) (K : Label (etaleRings Y)) (_ : chartTest K ⟶ V),
        (letI := f.val.base.hom.hom.toAlgebra
         IsLocalization.Away r V.pres.ring.obj) ∧
        IsOpenImmersion (chartTest K).into ∧ ∀ i, Nonempty (L i ⟶ K) := by
  let W : Y.obj.Opens := ⨅ i, (chartTest (L i)).into.opensRange
  let t := {r | ∃ D : Piece U r, Set.range D.chart.hom ⊆ (W : Set Y.obj)}
  have ht : Ideal.span t = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff']
    refine top_unique fun x _ => ?_
    have hx : U.into x ∈ (W : Set Y.obj) := by
      rw [TopologicalSpace.Opens.coe_iInf]
      exact Set.mem_iInter.mpr fun i => w i ⟨x,rfl⟩
    obtain ⟨r,hr,he⟩ := inside (U := U) W x hx
    exact (le_iSup₂ (f := fun r (_ : r ∈ t) => PrimeSpectrum.basicOpen r) r he) hr
  obtain ⟨s,hs,he⟩ := (Ideal.span_eq_top_iff_finite t).mp ht
  refine ⟨s,he,fun r hr => ?_⟩
  obtain ⟨D,hD⟩ := hs hr
  obtain ⟨⟨k,G⟩,hk,hm⟩ := enter L D h (fun i x hx =>
    (show W ≤ (chartTest (L i)).into.opensRange from iInf_le _ i) (hD hx))
  change k = D.index at hk
  subst k
  let K : Label (etaleRings Y) := ⟨D.index,G⟩
  obtain ⟨T,hT,hK⟩ := receive U.pres (chartTest K).pres (away U r) (loc U r) D.substitution
  let V : Test Y := ⟨⟨away U r,T⟩, Spec.map (loc U r).hom ≫ U.into⟩
  refine ⟨V,⟨⟨loc U r,hT⟩,rfl⟩,K,⟨⟨D.substitution,hK⟩,D.substitution_over⟩,?_,
    (represented D).1,hm⟩
  change @IsLocalization.Away U.pres.ring.obj _ r (Localization.Away r) _
    (algebraMap U.pres.ring.obj (Localization.Away r)).toAlgebra
  rw [toAlgebra_algebraMap]
  infer_instance

end
end Rows
end Masullo.Complete.Crystals.EtaleDescent
