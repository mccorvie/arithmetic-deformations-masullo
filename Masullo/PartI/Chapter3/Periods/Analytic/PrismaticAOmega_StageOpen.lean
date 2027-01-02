module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Laurent.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.LaurentCover.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Refinement
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Laurent.Sieve
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
import TauCeti.RingTheory.Huber.LocalizationTopology.FiniteType

/-!
# Open covers of strongly noetherian Tate charts

Paper: Complete I.3.5.3.1, pp. 102–103. This is the open-cover step on an ordinary
affinoid chart. After standard rational refinement, split on scaled generators
and then on ratios of the generators that have become units. The gluing principle
keeps the chart maps at every binary split.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement

open CategoryTheory TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)

variable {A B C : TateChart.{0}}

/-- A pointwise open cover has a finite standard rational refinement on the chart
itself. The denominators range over the same set as the numerators. -/
theorem exists_standard_refinement {ι : Type*} (U : ι → Set A.space.obj)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ T : Finset A.R, Ideal.span (T : Set A.R) = ⊤ ∧
      (∀ x : A.space.obj, ∃ t ∈ T,
        ofPairHomeomorph A.pair A.sheaf x ∈ spaBasicOpen A.pair.plus T t) ∧
      ∀ t ∈ T, ∃ i, ofPairHomeomorph A.pair A.sheaf ⁻¹'
        (spaBasicOpen A.pair.plus T t : Set (spa A.pair.plus)) ⊆ U i := by
  let e := ofPairHomeomorph A.pair A.sheaf
  obtain ⟨T, hT, hsub⟩ :=
    exists_span_eq_top_forall_rationalSubset_subset_of_isOpen_of_iUnion_eq_univ
      A.pair.plus A.pair.isRingOfIntegralElements (fun i ↦ e.symm ⁻¹' U i)
      (fun i ↦ (ho i).preimage e.symm.continuous)
      (Set.iUnion_eq_univ_iff.mpr fun v ↦ hc (e.symm v))
  refine ⟨T, hT, fun x ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨t, ht, hx⟩ := mem_rationalSubset_of_span_eq_top_of_mem_spa _ hT (e x).property
    exact ⟨t, ht, mem_spaBasicOpen.mpr hx⟩
  · obtain ⟨i, hi⟩ := hsub t ht
    refine ⟨i, fun x hx ↦ ?_⟩
    have h : e.symm (e x) ∈ U i := hi (mem_spaBasicOpen.mp hx)
    erw [e.symm_apply_apply] at h
    exact h

/-- A rational open is the exact range of an open immersion from a strongly
noetherian Tate chart, obtained by completing the indicated localization. -/
theorem exists_rational_chart [IsStronglyNoetherian B.R] (F : Finset B.R) (s : B.R)
    (hF : IsOpen (Ideal.span (F : Set B.R) : Set B.R)) :
    ∃ (C : TateChart.{0}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R ∧
      IsOpenImmersion i.hom ∧ Set.range i.hom.base = ofPairHomeomorph B.pair B.sheaf ⁻¹'
        (spaBasicOpen B.pair.plus F s : Set (spa B.pair.plus)) := by
  obtain ⟨P, hP, _⟩ := B.sheaf.exists_compatible_isSheaf
  let L := Localization.Away s
  have hd := P.hasDenominatorPower_of_isOpen_span F s L hF
  let _ := P.locUniformSpace F s L hd
  have _ := P.isUniformAddGroup_locUniformSpace F s L hd
  have _ := P.isTopologicalRing_locUniformSpace F s L hd
  have _ := P.isHuberRing_completion_locTopology F s L hd
  let T := P.rationalLocalizationPair B.pair hP F s L hd
  let φ := P.toCompletionLocHom B.pair hP F s L hd
  have hφ := P.isTopologicallyFiniteType_toCompletionLocHom B.pair hP F s L hd
    (Ideal.isOpen_of_isOpen_subideal (Ideal.span_mono (Set.subset_insert _ _)) hF)
  have : IsTateRing (UniformSpace.Completion L) :=
    IsTateRing.of_continuous (φ := φ.toRingHom) φ.continuous_toRingHom
  have hn : IsStronglyNoetherian (UniformSpace.Completion L) :=
    hφ.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  have ht : IsStablySheafyRing.{0,0} (UniformSpace.Completion L) :=
    isStablySheafyRing_of_isStronglyNoetherian
  have hT := ht.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let C : TateChart.{0} := { R := UniformSpace.Completion L, pair := T, sheaf := hT }
  exact ⟨C, comapOfPair B.sheaf hT φ, hn,
    isOpenImmersion_comapOfPair_toCompletionLocHom P B.pair hP F s L hd hF B.sheaf hT,
    range_comapOfPair_toCompletionLocHom P B.pair hP F s L hd B.sheaf hT⟩

/-- The two sides are indexed as in `laurentCoverOpen`, with `true` for
`|f| ≤ 1` and `false` for `1 ≤ |f|`. Both sides include the equality locus. -/
@[expose] def IsLaurentSide (f : B.R) (b : Bool) (i : C.space ⟶ B.space) : Prop :=
  IsStronglyNoetherian C.R ∧ IsOpenImmersion i.hom ∧
    Set.range i.hom.base = ofPairHomeomorph B.pair B.sheaf ⁻¹'
      (laurentCoverOpen B.pair.plus f b : Set (spa B.pair.plus))

/-- Any two representatives of the prescribed sides cover the parent chart. -/
theorem IsLaurentSide.covers {f : B.R} {D : Bool → TateChart.{0}}
    {i : ∀ b, (D b).space ⟶ B.space} (hi : ∀ b, IsLaurentSide f b (i b))
    (x : B.space.obj) : ∃ b, x ∈ Set.range (i b).hom.base := by
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (spa_subset_iUnion_laurentCover B.pair.plus f
    (ofPairHomeomorph B.pair B.sheaf x).property)
  exact ⟨b, (hi b).2.2.symm ▸ mem_spaBasicOpen.mpr hb⟩

/-- Both Laurent domains are represented by strongly noetherian charts, and their
open immersions jointly cover every point of the parent. -/
theorem exists_laurent_pair [IsStronglyNoetherian B.R] (f : B.R) :
    ∃ (D : Bool → TateChart.{0}) (i : ∀ b, (D b).space ⟶ B.space),
      (∀ b, IsLaurentSide f b (i b)) ∧ ∀ x : B.space.obj, ∃ b, x ∈ Set.range (i b).hom.base := by
  have side (b : Bool) : ∃ (C : TateChart.{0}) (j : C.space ⟶ B.space), IsLaurentSide f b j := by
    obtain ⟨F, s, hF, he⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp
      (laurentCoverOpen_mem_spaRationalOpens B.pair.plus f b)
    obtain ⟨C, j, hn, hj, hr⟩ := exists_rational_chart (B := B) F s hF
    exact ⟨C, j, hn, hj, by rw [he]; exact hr⟩
  choose D i hi using side
  exact ⟨D, i, hi, IsLaurentSide.covers hi⟩

section Points

private theorem vle_map (i : C.space ⟶ B.space) (x : C.space.obj) (s t : B.R) :
    (ofPairHomeomorph B.pair B.sheaf (i.hom.base x)).val.toValuativeRel.vle s t ↔
      (ofPairHomeomorph C.pair C.sheaf x).val.toValuativeRel.vle
        ((ofPairHomEquiv B.sheaf C.sheaf i).toRingHom s)
        ((ofPairHomEquiv B.sheaf C.sheaf i).toRingHom t) := by
  have h := ofPairHomeomorph_comapOfPair_apply B.sheaf C.sheaf
    (ofPairHomEquiv B.sheaf C.sheaf i) x
  erw [comapOfPair_ofPairHomEquiv B.sheaf C.sheaf i] at h
  erw [h, Pair.Hom.spaComap_val, comap_vle]

private theorem mem_side_iff (f : B.R) (b : Bool) (x : B.space.obj) :
    ofPairHomeomorph B.pair B.sheaf x ∈ laurentCoverOpen B.pair.plus f b ↔
      (ofPairHomeomorph B.pair B.sheaf x).val.toValuativeRel.vle
        (cond b f 1) (cond b 1 f) := by
  classical
  let v := ofPairHomeomorph B.pair B.sheaf x
  cases b
  · exact mem_spaBasicOpen.trans (mem_rationalSubset_singleton_one_iff v.property f)
  · rw [mem_spaBasicOpen, mem_rationalSubset_iff]
    refine ⟨fun h ↦ h.2.1 f (by simp), fun h ↦
      ⟨v.property, fun t ht ↦ ?_, v.val.toValuativeRel.not_vle_one_zero⟩⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact h
    · rw [Finset.mem_singleton.mp ht]
      exact (v.val.toValuativeRel.vle_total 1 1).elim id id

private theorem side_map (i : C.space ⟶ B.space) (x : C.space.obj) (f : B.R) (b : Bool) :
    ofPairHomeomorph B.pair B.sheaf (i.hom.base x) ∈ laurentCoverOpen B.pair.plus f b ↔
      ofPairHomeomorph C.pair C.sheaf x ∈ laurentCoverOpen C.pair.plus
        ((ofPairHomEquiv B.sheaf C.sheaf i).toRingHom f) b := by
  rw [mem_side_iff, mem_side_iff, vle_map]
  cases b <;> simp only [Bool.cond_true, Bool.cond_false, map_one]

end Points

/-- The range test for a binary chart map in terms of the actual valuation at a point. -/
theorem IsLaurentSide.mem_range_iff {f : B.R} {b : Bool} {i : C.space ⟶ B.space}
    (hi : IsLaurentSide f b i) (x : B.space.obj) :
    x ∈ Set.range i.hom.base ↔ (ofPairHomeomorph B.pair B.sheaf x).val.toValuativeRel.vle
      (cond b f 1) (cond b 1 f) := by
  rw [hi.2.2]
  exact mem_side_iff f b x

/-- Closure of a predicate on maps into a fixed chart under one binary Laurent
cover. Each child is used with its composite map to the original chart. -/
@[expose] def ChartLaurentGluing (P : ∀ B : TateChart.{0}, (B.space ⟶ A.space) → Prop) : Prop :=
  ∀ (B : TateChart.{0}) (g : B.space ⟶ A.space), IsStronglyNoetherian B.R →
    IsOpenImmersion g.hom → ∀ (f : B.R) (D : Bool → TateChart.{0})
    (i : ∀ b, (D b).space ⟶ B.space), (∀ b, IsLaurentSide f b (i b)) →
    (∀ b, P (D b) (i b ≫ g)) → P B g

section Finite

private theorem split_finite {P : ∀ B : TateChart.{0}, (B.space ⟶ A.space) → Prop}
    (glue : ChartLaurentGluing P) [IsStronglyNoetherian B.R]
    (g : B.space ⟶ A.space) (hg : IsOpenImmersion g.hom) (F : Finset B.R)
    (leaf : ∀ (C : TateChart.{0}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R →
      IsOpenImmersion i.hom → (∀ f ∈ F, ∃ b, ∀ x : C.space.obj,
        ofPairHomeomorph B.pair B.sheaf (i.hom.base x) ∈ laurentCoverOpen B.pair.plus f b) →
      P C (i ≫ g)) : P B g := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa only [Category.id_comp] using
      leaf B (𝟙 _) inferInstance inferInstance (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  | @insert f F _ ih =>
    apply ih
    intro C i hn hi signs
    let a := (ofPairHomEquiv B.sheaf C.sheaf i).toRingHom f
    obtain ⟨D, j, hj, _⟩ := exists_laurent_pair (B := C) a
    apply glue C (i ≫ g) hn inferInstance a D j hj
    intro b
    have hjb := (hj b).2.1
    rw [← Category.assoc]
    apply leaf _ _ (hj b).1 inferInstance
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · refine ⟨b, fun x ↦ ?_⟩
      rw [comp_hom_base_apply, side_map]
      have hx : (j b).hom.base x ∈ Set.range (j b).hom.base := ⟨x, rfl⟩
      exact (hj b).2.2.le hx
    · obtain ⟨c, hc⟩ := signs t ht
      exact ⟨c, fun x ↦ by rw [comp_hom_base_apply]; exact hc _⟩

end Finite

/-- Split a finite family of functions one by one. On a leaf a single sign set
works simultaneously for all points. The index type may be empty. -/
theorem ChartLaurentGluing.of_pieces {P : ∀ B : TateChart.{0}, (B.space ⟶ A.space) → Prop}
    (glue : ChartLaurentGluing P) [IsStronglyNoetherian B.R] (g : B.space ⟶ A.space)
    (hg : IsOpenImmersion g.hom) {ι : Type*} [Finite ι] (f : ι → B.R)
    (leaf : ∀ (C : TateChart.{0}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R →
      IsOpenImmersion i.hom → ∀ J : Set ι, (∀ x : C.space.obj,
        (ofPairHomeomorph B.pair B.sheaf (i.hom.base x)).val ∈ laurentPiece B.pair.plus f J) →
      P C (i ≫ g)) : P B g := by
  classical
  let := Fintype.ofFinite ι
  apply split_finite glue g hg (Finset.univ.image f)
  intro C i hn hi signs
  let e := ofPairHomeomorph B.pair B.sheaf
  let V : Opens (spa B.pair.plus) :=
    ⟨e '' Set.range i.hom.base, e.isOpenMap _ i.hom.isOpenEmbedding.isOpen_range⟩
  have hs : laurentSieve B.pair.plus (Finset.univ.image f) ⊤ (homOfLE (show V ≤ ⊤ from le_top)) := by
    refine (laurentSieve_apply _).mpr fun a ha ↦ ?_
    obtain ⟨b, hb⟩ := signs a ha
    refine ⟨b, ?_⟩
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact hb x
  obtain ⟨J, hJ⟩ := (laurentSieve_image_apply_iff_exists_laurentPiece f _).mp hs
  exact leaf C i hn hi J fun x ↦ hJ ⟨_, ⟨x, rfl⟩, rfl⟩

/-- A standard cover generated by units reduces to the simultaneous Laurent
tests on their ratios. In particular the generator dominating a leaf is
independent of the point of that leaf. -/
theorem ChartLaurentGluing.of_units {P : ∀ B : TateChart.{0}, (B.space ⟶ A.space) → Prop}
    (glue : ChartLaurentGluing P) [IsStronglyNoetherian B.R] (g : B.space ⟶ A.space)
    (hg : IsOpenImmersion g.hom) {S : Finset B.R} (hS : S.Nonempty)
    (hu : ∀ s ∈ S, IsUnit s)
    (leaf : ∀ (C : TateChart.{0}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R →
      IsOpenImmersion i.hom → ∀ s ∈ S, (∀ x : C.space.obj,
        ofPairHomeomorph B.pair B.sheaf (i.hom.base x) ∈ spaBasicOpen B.pair.plus S s) →
      P C (i ≫ g)) : P B g := by
  apply glue.of_pieces g hg (fun p : S × S ↦ (p.1 : B.R) * Ring.inverse (p.2 : B.R))
  intro C i hn hi J hJ
  obtain ⟨s, hs, hsub⟩ :=
    exists_rationalSubset_superset_laurentPiece_mul_inverse B.pair.plus hS hu J
  exact leaf C i hn hi s hs fun x ↦ mem_spaBasicOpen.mpr (hsub (hJ x))

/-- On any chart mapping into a piece of the first Laurent cover, every
generator on the large side is a unit in that chart's own ring. This works
also for a composite of rational localizations. -/
theorem isUnit_on_laurent_piece (i : C.space ⟶ B.space) {T : Finset B.R} (ϖ : B.Rˣ)
    {J : Set T} (hJ : ∀ x : C.space.obj,
      (ofPairHomeomorph B.pair B.sheaf (i.hom.base x)).val ∈
        laurentPiece B.pair.plus (fun t : T ↦ (ϖ⁻¹ : B.Rˣ) * (t : B.R)) J)
    {t : T} (ht : t ∈ J) :
    IsUnit ((ofPairHomEquiv B.sheaf C.sheaf i).toRingHom t) := by
  apply (isUnit_iff_forall_mem_spa_notMem_supp C.pair.plus C.pair.isRingOfIntegralElements _).mpr
  intro v hv hs
  obtain ⟨x, hx⟩ := (ofPairHomeomorph C.pair C.sheaf).surjective ⟨v, hv⟩
  apply not_vle_zero_of_mem_laurentPiece_inv_mul ϖ ht (hJ x)
  apply (vle_map i x t 0).mpr
  erw [map_zero, hx]
  exact (mem_supp_iff _ _).mp hs

/-- Split on the scaled generators first. Those on the large side become
units on the current chart and suffice for the ratio tests. The empty sign
set can only occur on an empty chart, which lies in every original piece. -/
theorem ChartLaurentGluing.of_standard {P : ∀ B : TateChart.{0}, (B.space ⟶ A.space) → Prop}
    (glue : ChartLaurentGluing P) [IsStronglyNoetherian B.R] (g : B.space ⟶ A.space)
    (hg : IsOpenImmersion g.hom) {T : Finset B.R} (hT : T.Nonempty)
    (hspan : Ideal.span (T : Set B.R) = ⊤)
    (leaf : ∀ (C : TateChart.{0}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R →
      IsOpenImmersion i.hom → ∀ t ∈ T, (∀ x : C.space.obj,
        ofPairHomeomorph B.pair B.sheaf (i.hom.base x) ∈ spaBasicOpen B.pair.plus T t) →
      P C (i ≫ g)) : P B g := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_unit_forall_mem_spa_exists_vlt B.pair.plus hspan
  apply glue.of_pieces g hg (fun t : T ↦ (ϖ⁻¹ : B.Rˣ) * (t : B.R))
  intro C i hn hi J hJ
  by_cases hne : J.Nonempty
  · let r : T → C.R := fun t ↦ (ofPairHomEquiv B.sheaf C.sheaf i).toRingHom t
    let S := J.toFinite.toFinset.image r
    have hS : S.Nonempty := (J.toFinite.toFinset_nonempty.mpr hne).image r
    have hu : ∀ s ∈ S, IsUnit s := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact isUnit_on_laurent_piece i ϖ hJ (J.toFinite.mem_toFinset.mp ht)
    apply glue.of_units (i ≫ g) inferInstance hS hu
    intro D j hm hj s hs hdom
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [← Category.assoc]
    apply leaf D (j ≫ i) hm inferInstance t t.property
    intro x
    rw [comp_hom_base_apply, mem_spaBasicOpen]
    apply (mem_rationalSubset_iff_of_mem_laurentPiece_inv_mul ϖ
      (J.toFinite.mem_toFinset.mp ht) (hJ _)).mpr
    intro u huJ
    apply (vle_map i _ _ _).mpr
    exact ((mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp (hdom x))).2.1 (r u)
      (Finset.mem_image_of_mem r (J.toFinite.mem_toFinset.mpr huJ))
  · obtain ⟨t, ht⟩ := hT
    apply leaf C i hn hi t ht
    intro x
    let v := ofPairHomeomorph B.pair B.sheaf (i.hom.base x)
    obtain ⟨u, hu, hlt⟩ := hϖ v.val v.property
    have hsmall := ((mem_laurentPiece_iff _ _ _ _).mp (hJ x)).2 ⟨u, hu⟩
    exact (hlt ((@Units.inv_mul_vle_one_iff _ _ v.val.toValuativeRel ϖ u).mp
      (hsmall.2 fun h ↦ hne ⟨_, h⟩))).elim

/-- Binary Laurent induction for a pointwise open cover. The extra empty case
is used only if the indexing type and hence the parent space are empty. -/
theorem ChartLaurentGluing.of_open_cover_or_empty
    {P : ∀ B : TateChart.{0}, (B.space ⟶ A.space) → Prop}
    (glue : ChartLaurentGluing P) [IsStronglyNoetherian B.R] (g : B.space ⟶ A.space)
    (hg : IsOpenImmersion g.hom) {ι : Type*} (U : ι → Set B.space.obj)
    (ho : ∀ k, IsOpen (U k)) (hc : ∀ x, ∃ k, x ∈ U k)
    (empty : IsEmpty ι → IsEmpty B.space.obj → P B g)
    (leaf : ∀ (C : TateChart.{0}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R →
      IsOpenImmersion i.hom → ∀ k, Set.range i.hom.base ⊆ U k → P C (i ≫ g)) :
    P B g := by
  obtain ⟨T, hspan, hcov, href⟩ := exists_standard_refinement U ho hc
  rcases T.eq_empty_or_nonempty with hT | hT
  · have he : IsEmpty B.space.obj := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨t, ht, _⟩ := hcov x
      exact Finset.notMem_empty t (hT ▸ ht)
    rcases isEmpty_or_nonempty ι with h | h
    · exact empty h he
    · obtain ⟨k⟩ := h
      simpa only [Category.id_comp] using
        leaf B (𝟙 _) inferInstance inferInstance k (fun x _ ↦ (he.false x).elim)
  · apply glue.of_standard g hg hT hspan
    intro C i hn hi t ht hdom
    obtain ⟨k, hk⟩ := href t ht
    apply leaf C i hn hi k
    rintro _ ⟨x, rfl⟩
    exact hk (hdom x)

/-- For a nonempty family every leaf, including an empty leaf, maps into a
member of the given cover. The root may be any open chart over the base. -/
theorem ChartLaurentGluing.of_open_cover
    {P : ∀ B : TateChart.{0}, (B.space ⟶ A.space) → Prop}
    (glue : ChartLaurentGluing P) [IsStronglyNoetherian B.R] (g : B.space ⟶ A.space)
    (hg : IsOpenImmersion g.hom) {ι : Type*} [Nonempty ι] (U : ι → Set B.space.obj)
    (ho : ∀ k, IsOpen (U k)) (hc : ∀ x, ∃ k, x ∈ U k)
    (leaf : ∀ (C : TateChart.{0}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R →
      IsOpenImmersion i.hom → ∀ k, Set.range i.hom.base ⊆ U k → P C (i ≫ g)) :
    P B g :=
  glue.of_open_cover_or_empty g hg U ho hc
    (fun h ↦ (not_isEmpty_of_nonempty ι h).elim) leaf

/-- Paper: Complete I.3.5.3.1, pp. 102–103. For an open cover of a strongly
noetherian Tate chart indexed by a nonempty type, a predicate on chart maps
holds at the identity if it holds over single members and glues across every
binary Laurent split. -/
theorem open_cover_induction [IsStronglyNoetherian A.R] {ι : Type*} [Nonempty ι]
    (U : ι → Set A.space.obj) (ho : ∀ k, IsOpen (U k)) (hc : ∀ x, ∃ k, x ∈ U k)
    (P : ∀ B : TateChart.{0}, (B.space ⟶ A.space) → Prop) (glue : ChartLaurentGluing P)
    (leaf : ∀ (B : TateChart.{0}) (g : B.space ⟶ A.space), IsStronglyNoetherian B.R →
      IsOpenImmersion g.hom → ∀ k, Set.range g.hom.base ⊆ U k → P B g) :
    P A (𝟙 A.space) := by
  apply glue.of_open_cover (𝟙 _) inferInstance U ho hc
  intro B g hn hg k hk
  rw [Category.comp_id]
  exact leaf B g hn hg k hk

/-- Pull back the open cover to a strongly noetherian chart over the base.
The structural map `g` can be arbitrary. The successive maps into its source
are open immersions, and only the image of `g` needs to be covered. -/
theorem open_cover_induction_over [IsStronglyNoetherian B.R] (g : B.space ⟶ A.space)
    {ι : Type*} [Nonempty ι] (U : ι → Set A.space.obj) (ho : ∀ k, IsOpen (U k))
    (hc : ∀ x : B.space.obj, ∃ k, g.hom.base x ∈ U k)
    (P : ∀ C : TateChart.{0}, (C.space ⟶ A.space) → Prop)
    (glue : ChartLaurentGluing (A := B) (fun C i ↦ P C (i ≫ g)))
    (leaf : ∀ (C : TateChart.{0}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R →
      IsOpenImmersion i.hom → ∀ k, Set.range (i ≫ g).hom.base ⊆ U k → P C (i ≫ g)) :
    P B g := by
  have h := open_cover_induction (A := B) (fun k ↦ g.hom.base ⁻¹' U k)
    (fun k ↦ (ho k).preimage g.hom.base.hom.continuous) hc _ glue
  rw [Category.id_comp] at h
  apply h
  intro C i hn hi k hk
  apply leaf C i hn hi k
  rintro _ ⟨x, rfl⟩
  rw [comp_hom_base_apply]
  exact hk ⟨x, rfl⟩

end Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement
