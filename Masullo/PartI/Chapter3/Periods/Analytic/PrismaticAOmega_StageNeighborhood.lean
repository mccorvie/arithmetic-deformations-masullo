module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.OpenMap
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.OpenImmersion
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support

/-!
# Affinoid neighborhoods for an étale covering at a finite stage

Paper: Complete I.3.5.3.1, pp. 102–103. In the geometric reduction for the period
comparison, shrink the base of an étale chart where a chosen element is nonzero
and the open part of the finite étale chart still meets every fibre.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)

variable {X Y : AdicSpace.{0}}

/-- An open–finite étale–open presentation with a chosen lift of the source point. -/
structure StageChart (f : Y ⟶ X) (x : Y.obj) where
  A : TateChart.{0}
  C : TateChart.{0}
  U : AdicSpace.{0}
  k : A.space ⟶ X
  u : U ⟶ Y
  j : U ⟶ C.space
  g : C.space ⟶ A.space
  openK : IsOpenImmersion k.hom
  openU : IsOpenImmersion u.hom
  openJ : IsOpenImmersion j.hom
  finite : FiniteChart g
  w : U.obj
  over : u.hom.base w = x
  fac : u ≫ f = j ≫ g ≫ k

/-- The local étale description supplies the two Tate charts and the common open. -/
theorem stageChart_nonempty {f : Y ⟶ X} (hf : IsEtaleLocalDescription f) (x : Y.obj) :
    Nonempty (StageChart f x) := by
  obtain ⟨c⟩ := hf.exists_affinoid_factorization x
  obtain ⟨w, hw⟩ := c.mem
  let A : TateChart.{0} :=
    { R := c.data.Target, pair := c.data.targetPair, sheaf := c.data.isSheafyTarget }
  let C : TateChart.{0} :=
    { R := c.data.Source, pair := c.data.sourcePair, sheaf := c.data.isSheafySource }
  refine ⟨⟨A, C, c.U, c.i, c.u, c.j, comapOfPair A.sheaf C.sheaf c.data.pairHom,
    c.isOpenImmersion_i, c.isOpenImmersion_u, c.isOpenImmersion_j, ?_, w, hw, c.fac⟩⟩
  change (ofPairHomEquiv A.sheaf C.sheaf (comapOfPair A.sheaf C.sheaf c.data.pairHom)).IsFiniteEtale
  rw [ofPairHomEquiv_comapOfPair]
  exact c.data.isFiniteEtale

section

private theorem strongBasis (hX : X.IsLocallyNoetherianAnalytic) (x : X.obj)
    {O : Set X.obj} (ho : IsOpen O) (hx : x ∈ O) :
    ∃ (B : TateChart.{0}) (i : B.space ⟶ X), IsStronglyNoetherian B.R ∧
      IsOpenImmersion i.hom ∧ x ∈ Set.range i.hom.base ∧ Set.range i.hom.base ⊆ O := by
  obtain ⟨W, hW, hxW, hWO⟩ := Opens.isBasis_iff_nbhd.mp
    hX.isBasis_stronglyNoetherianAffinoidOpens (U := ⟨O, ho⟩) hx
  obtain ⟨R, _, _, _, _, _, _, _, _, T, P, hP, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp
      ((PreAdicSpace.mem_propOpens_iff _).mp hW)
  have hR : IsStablySheafyRing.{0,0} R := isStablySheafyRing_of_isStronglyNoetherian
  have hT := hR.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let B : TateChart.{0} := { R := R, pair := T, sheaf := hT }
  let E : B.space ≅ X.restrict W := (ofPairIsoOfPresentation T hT P hP) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm
  refine ⟨B, E.hom ≫ X.ofRestrict W, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨E.inv.hom.base ⟨x, hxW⟩, ?_⟩
    exact Eq.trans (congrArg (fun k : X.restrict W ⟶ X ↦ k.hom.base ⟨x, hxW⟩)
      (E.inv_hom_id_assoc (X.ofRestrict W))) (ofRestrict_base_apply X W _)
  · rintro _ ⟨z, rfl⟩
    rw [comp_hom_base_apply, ofRestrict_base_apply]
    exact hWO (E.hom.hom.base z).property

end

variable {f : Y ⟶ X} {x : Y.obj}

/-- The point of the base chart over the image of the marked point. -/
@[expose] noncomputable def StageChart.point (D : StageChart f x) : D.A.space.obj :=
  D.g.hom.base (D.j.hom.base D.w)

/-- Projection of the marked point agrees with the original étale map. -/
theorem StageChart.map_point (D : StageChart f x) : D.k.hom.base D.point = f.hom.base x := by
  rw [StageChart.point, ← comp_hom_base_apply, ← comp_hom_base_apply, ← D.fac,
    comp_hom_base_apply, D.over]

/-- The base neighborhood retains both nonvanishing and a lift into the common open
over every point of its image. -/
structure StageNeighborhood (D : StageChart f x) (t : D.A.R) where
  B : TateChart.{0}
  i : B.space ⟶ D.A.space
  strong : IsStronglyNoetherian B.R
  openI : IsOpenImmersion i.hom
  mem : D.point ∈ Set.range i.hom.base
  nonvanishing : ∀ a ∈ Set.range i.hom.base, t ∉ (ofPairHomeomorph D.A.pair D.A.sheaf a).val.supp
  image : Set.range i.hom.base ⊆ D.g.hom.base '' Set.range D.j.hom.base

/-- Shrink inside the intersection of the nonvanishing locus with the open image
of the common open under the finite étale map. -/
theorem StageChart.neighborhood (D : StageChart f x) (hX : X.IsLocallyNoetherianAnalytic)
    {t : D.A.R} (ht : t ∉ (ofPairHomeomorph D.A.pair D.A.sheaf D.point).val.supp) :
    Nonempty (StageNeighborhood D t) := by
  have hk := D.openK
  have hj := D.openJ
  have hA := hX.of_isOpenImmersion D.k
  have ho := (isOpen_setOf_notMem_supp D.A.pair.plus t).preimage
    (ofPairHomeomorph D.A.pair D.A.sheaf).continuous
  have hg := D.finite.geom.isOpenMap _ D.j.hom.isOpenEmbedding.isOpen_range
  obtain ⟨B, i, hB, hi, hm, hr⟩ := strongBasis hA D.point (ho.inter hg)
    ⟨ht, D.j.hom.base D.w, ⟨D.w, rfl⟩, rfl⟩
  exact ⟨⟨B, i, hB, hi, hm, fun _ ha ↦ (hr ha).1, fun _ ha ↦ (hr ha).2⟩⟩

variable {D : StageChart f x} {t : D.A.R}

/-- On the smaller chart the chosen element becomes a unit in the ordinary ring. -/
theorem StageNeighborhood.isUnit (N : StageNeighborhood D t) :
    IsUnit ((ofPairHomEquiv D.A.sheaf N.B.sheaf N.i).toRingHom t) := by
  apply (isUnit_iff_forall_mem_spa_notMem_supp N.B.pair.plus
    N.B.pair.isRingOfIntegralElements _).mpr
  intro v hv
  obtain ⟨b, hb⟩ := (ofPairHomeomorph N.B.pair N.B.sheaf).surjective ⟨v, hv⟩
  have eq := ofPairHomeomorph_comapOfPair_apply D.A.sheaf N.B.sheaf
    (ofPairHomEquiv D.A.sheaf N.B.sheaf N.i) b
  erw [comapOfPair_ofPairHomEquiv] at eq
  have hn := N.nonvanishing _ ⟨b, rfl⟩
  erw [eq, Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap, hb] at hn
  exact hn

/-- The neighborhood maps openly to the original base. -/
theorem StageNeighborhood.open_base (N : StageNeighborhood D t) :
    IsOpenImmersion (N.i ≫ D.k).hom := by
  have hi := N.openI
  have hk := D.openK
  infer_instance

/-- The image in the original base contains the image of the marked point. -/
theorem StageNeighborhood.mem_base (N : StageNeighborhood D t) :
    f.hom.base x ∈ Set.range (N.i ≫ D.k).hom.base := by
  obtain ⟨b, hb⟩ := N.mem
  exact ⟨b, by rw [comp_hom_base_apply, hb, D.map_point]⟩

/-- The base open lies in the image of the original covering arrow on points. -/
theorem StageNeighborhood.range_subset (N : StageNeighborhood D t) :
    Set.range (N.i ≫ D.k).hom.base ⊆ Set.range f.hom.base := by
  rintro _ ⟨b, rfl⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := N.image ⟨b, rfl⟩
  refine ⟨D.u.hom.base w, ?_⟩
  rw [← comp_hom_base_apply, D.fac, comp_hom_base_apply, comp_hom_base_apply, hw,
    comp_hom_base_apply]

section

private theorem finiteRanges [CompactSpace X.obj] {ι : Type*} {Z : ι → AdicSpace.{0}}
    (a : ∀ i, Z i ⟶ X) (ha : ∀ i, IsOpenImmersion (a i).hom)
    (hc : ∀ z : X.obj, ∃ i, z ∈ Set.range (a i).hom.base) :
    ∃ s : Finset ι, ∀ z : X.obj, ∃ i ∈ s, z ∈ Set.range (a i).hom.base := by
  have ho (i : ι) : IsOpen (Set.range (a i).hom.base) := by
    have hi := ha i
    exact (a i).hom.isOpenEmbedding.isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ Set.range (a i).hom.base)
    ho (fun z _ ↦ Set.mem_iUnion.mpr (hc z))
  refine ⟨s, fun z ↦ ?_⟩
  obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  exact ⟨i, hi, hz⟩

private theorem strongAffinoid (A : TateChart.{0}) [IsStronglyNoetherian A.R] :
    PreAdicSpace.isStronglyNoetherianAffinoid A.space.obj := by
  obtain ⟨P, hP, _⟩ := A.sheaf.exists_compatible_isSheaf
  exact (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mpr
    ⟨A.R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, A.pair, P, hP,
      ⟨PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation A.pair A.sheaf P hP)⟩⟩

end

/-- For a jointly surjective family with a marked chart and element at each source
point, finitely many of the resulting neighborhoods cover the affinoid base.
The indices remember both the original arrow and its marked point. -/
theorem finite_stage_neighborhoods (hX : PreAdicSpace.isStronglyNoetherianAffinoid X.obj)
    {ι : Type*} {Z : ι → AdicSpace.{0}} (a : ∀ i, Z i ⟶ X)
    (hc : ∀ z : X.obj, ∃ i, z ∈ Set.range (a i).hom.base)
    (d : ∀ i (y : (Z i).obj), StageChart (a i) y)
    (s : ∀ i y, (d i y).A.R)
    (hs : ∀ i y, s i y ∉ (ofPairHomeomorph (d i y).A.pair (d i y).A.sheaf
      (d i y).point).val.supp) :
    ∃ (N : ∀ i y, StageNeighborhood (d i y) (s i y)) (F : Finset (Σ i, (Z i).obj)),
      ∀ z : X.obj, ∃ q ∈ F, z ∈ Set.range ((N q.1 q.2).i ≫ (d q.1 q.2).k).hom.base := by
  have h : X.IsLocallyNoetherianAnalytic :=
    isLocallyNoetherianAnalytic_iff_isBasis_stronglyNoetherianAffinoidOpens.mpr
      hX.isBasis_stronglyNoetherianAffinoidOpens
  have compactX : CompactSpace X.obj :=
    (PreAdicSpace.spectralSpace_of_isAffinoid hX.isAffinoid).toCompactSpace
  let N := fun i y ↦ Classical.choice ((d i y).neighborhood h (hs i y))
  refine ⟨N, finiteRanges (fun q : Σ i, (Z i).obj ↦ (N q.1 q.2).i ≫ (d q.1 q.2).k)
    (fun q ↦ (N q.1 q.2).open_base) ?_⟩
  intro z
  obtain ⟨i, y, rfl⟩ := hc z
  exact ⟨⟨i, y⟩, (N i y).mem_base⟩

/-- Choose the local presentations for an étale cover of a strongly noetherian Tate
chart before specifying any of the elements to be inverted. -/
theorem finite_etale_stage_cover {S : TateChart.{0}} [IsStronglyNoetherian S.R]
    {ι : Type*} {Z : ι → AdicSpace.{0}} (a : ∀ i, Z i ⟶ S.space)
    (ha : ∀ i, IsEtaleLocalDescription (a i))
    (hc : ∀ z : S.space.obj, ∃ i, z ∈ Set.range (a i).hom.base) :
    ∃ d : ∀ i (y : (Z i).obj), StageChart (a i) y,
      ∀ s : ∀ i y, (d i y).A.R,
      (∀ i y, s i y ∉ (ofPairHomeomorph (d i y).A.pair (d i y).A.sheaf
        (d i y).point).val.supp) →
      ∃ (N : ∀ i y, StageNeighborhood (d i y) (s i y)) (F : Finset (Σ i, (Z i).obj)),
        ∀ z : S.space.obj, ∃ q ∈ F, z ∈ Set.range ((N q.1 q.2).i ≫ (d q.1 q.2).k).hom.base := by
  let d := fun i y ↦ Classical.choice (stageChart_nonempty (ha i) y)
  exact ⟨d, finite_stage_neighborhoods (strongAffinoid S) a hc d⟩

section Sheets

variable {P : AdicSpace.{0}} {σ : Type*}

/-- Each sheet pulls back the common open. If the sheets collectively hit every
point of the appropriate fibre, these pullbacks cover the whole space upstairs. -/
theorem StageNeighborhood.sheet_cover (N : StageNeighborhood D t) (p : P ⟶ N.B.space)
    (r : σ → (P ⟶ D.C.space)) (hr : ∀ s, r s ≫ D.g = p ≫ N.i)
    (hit : ∀ (z : P.obj) (y : D.C.space.obj), D.g.hom.base y = (p ≫ N.i).hom.base z →
      ∃ s, (r s).hom.base z = y) :
    ∃ (W : σ → AdicSpace.{0}) (b : ∀ s, W s ⟶ P) (v : ∀ s, W s ⟶ D.U),
      (∀ s, IsPullback (b s) (v s) (r s) D.j) ∧ (∀ s, IsOpenImmersion (b s).hom) ∧
      (∀ s, v s ≫ D.u ≫ f = b s ≫ p ≫ N.i ≫ D.k) ∧
      ∀ z : P.obj, ∃ s, z ∈ Set.range (b s).hom.base := by
  have hj := D.openJ
  refine ⟨fun s ↦ pullback (r s) D.j, fun s ↦ pullback.fst (r s) D.j,
    fun s ↦ pullback.snd (r s) D.j, fun s ↦ .of_hasPullback _ _,
    fun s ↦ inferInstance, ?_, ?_⟩
  · intro s
    rw [D.fac, ← Category.assoc, ← pullback.condition, Category.assoc,
      ← Category.assoc (r s), hr s, Category.assoc]
  · intro z
    obtain ⟨y, hy, ey⟩ := N.image (show (p ≫ N.i).hom.base z ∈ Set.range N.i.hom.base from
      ⟨p.hom.base z, (comp_hom_base_apply _ _ _).symm⟩)
    obtain ⟨s, es⟩ := hit z y ey
    refine ⟨s, ?_⟩
    rw [range_pullback_fst_of_isOpenImmersion_right, Set.mem_preimage, es]
    exact hy

/-- On a strongly noetherian affinoid upstairs, refine the sheet opens by finitely
many strongly noetherian affinoids, each with its own sheet and lift to the source. -/
theorem StageNeighborhood.finite_sheet_refinement (N : StageNeighborhood D t)
    {T : TateChart.{0}} [IsStronglyNoetherian T.R] (p : T.space ⟶ N.B.space)
    (r : σ → (T.space ⟶ D.C.space)) (hr : ∀ s, r s ≫ D.g = p ≫ N.i)
    (hit : ∀ (z : T.space.obj) (y : D.C.space.obj), D.g.hom.base y = (p ≫ N.i).hom.base z →
      ∃ s, (r s).hom.base z = y) :
    ∃ (ι : Type) (_ : Finite ι) (s : ι → σ) (L : ι → TateChart.{0})
      (l : ∀ i, (L i).space ⟶ T.space) (m : ∀ i, (L i).space ⟶ D.U),
      (∀ i, IsStronglyNoetherian (L i).R) ∧ (∀ i, IsOpenImmersion (l i).hom) ∧
      (∀ i, l i ≫ r (s i) = m i ≫ D.j) ∧
      (∀ i, m i ≫ D.u ≫ f = l i ≫ p ≫ N.i ≫ D.k) ∧
      ∀ z : T.space.obj, ∃ i, z ∈ Set.range (l i).hom.base := by
  obtain ⟨W, b, v, sq, hb, fac, cov⟩ := N.sheet_cover p r hr hit
  have hT := strongAffinoid T
  have h : T.space.IsLocallyNoetherianAnalytic :=
    isLocallyNoetherianAnalytic_iff_isBasis_stronglyNoetherianAffinoidOpens.mpr
      hT.isBasis_stronglyNoetherianAffinoidOpens
  have compactT : CompactSpace T.space.obj :=
    (PreAdicSpace.spectralSpace_of_isAffinoid hT.isAffinoid).toCompactSpace
  choose s hs using cov
  have openSheet (i : σ) := hb i
  have sub (z : T.space.obj) :=
    strongBasis h z (b (s z)).hom.isOpenEmbedding.isOpen_range (hs z)
  choose L l hL hl hz hsub using sub
  obtain ⟨F, hF⟩ := finiteRanges l hl (fun z ↦ ⟨z, hz z⟩)
  let a := fun z ↦ liftOfIsOpenImmersion (b (s z)) (l z) (hsub z)
  have ha (z) : a z ≫ b (s z) = l z := liftOfIsOpenImmersion_fac _ _ _
  refine ⟨↥F, inferInstance, fun i ↦ s i.val, fun i ↦ L i.val, fun i ↦ l i.val,
    fun i ↦ a i.val ≫ v (s i.val), fun i ↦ hL _, fun i ↦ hl _, ?_, ?_, ?_⟩
  · intro i
    rw [Category.assoc, ← (sq _).w, ← Category.assoc, ha]
  · intro i
    rw [Category.assoc, fac, ← Category.assoc, ha]
  · intro z
    obtain ⟨i, hi, hz⟩ := hF z
    exact ⟨⟨i, hi⟩, hz⟩

end Sheets

end Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement
