module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale
public import Mathlib.Algebra.Category.Ring.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry_Imports

/-!
# Geometry of the small analytic étale site

Paper: Complete, I.3.5.3.1–2, pp. 102–104. We use TauCeti's open–finite étale–open
local description. The affinoid calculations retain the rings of integral elements.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)

namespace Masullo.Foundations.PrismaticSite.AnalyticSite

universe u

variable {X Y Z S : AdicSpace.{u}}

noncomputable section

section Charts

/-- A sheafy complete Hausdorff Tate affinoid chart, including its plus ring. -/
public structure TateChart where
  R : Type u
  [ring : CommRing R]
  [uniform : UniformSpace R]
  [add : IsUniformAddGroup R]
  [top : IsTopologicalRing R]
  [complete : CompleteSpace R]
  [hausdorff : T2Space R]
  [tate : IsTateRing R]
  pair : Pair R
  sheaf : IsSheafyForEveryPresentation pair.plus

attribute [instance] TateChart.ring TateChart.uniform TateChart.add TateChart.top
  TateChart.complete TateChart.hausdorff TateChart.tate

/-- The adic spectrum of the chart. -/
@[expose] public def TateChart.space (A : TateChart.{u}) := ofPair A.pair A.sheaf

/-- The map comes from one finite étale morphism of complete Huber pairs. -/
@[expose] public def FiniteChart {A B : TateChart.{u}} (f : B.space ⟶ A.space) : Prop :=
  (ofPairHomEquiv A.sheaf B.sheaf f).IsFiniteEtale

/-- Such a chart gives a finite étale map of adic spaces. -/
public theorem FiniteChart.geom {A B : TateChart.{u}} {f : B.space ⟶ A.space} (hf : FiniteChart f) :
    IsFiniteEtale f := by
  rw [← comapOfPair_ofPairHomEquiv A.sheaf B.sheaf f]
  exact isFiniteEtale_comapOfPair _ _ _ hf

/-- Composition when the intermediate Tate chart agrees. -/
public theorem FiniteChart.comp {A B C : TateChart.{u}} {f : C.space ⟶ B.space} {g : B.space ⟶ A.space}
    (hf : FiniteChart f) (hg : FiniteChart g) : FiniteChart (f ≫ g) := by
  erw [FiniteChart, ofPairHomEquiv_comp A.sheaf B.sheaf C.sheaf f g]
  exact Pair.Hom.IsFiniteEtale.comp hf hg

private theorem FiniteChart.tft {A B : TateChart.{u}} {f : B.space ⟶ A.space} (hf : FiniteChart f) :
    IsTopologicallyFiniteType (ofPairHomEquiv A.sheaf B.sheaf f).toRingHom :=
  (Pair.Hom.IsFiniteEtale.isFinite hf).isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom

/-- The ordinary ring homomorphism underlying an affinoid map. -/
@[expose] public def ringMap {A B : TateChart.{u}} (f : B.space ⟶ A.space) : A.R →+* B.R :=
  (ofPairHomEquiv A.sheaf B.sheaf f).toRingHom

private def Lifts {f : X ⟶ S} {g : Y ⟶ S} (p : Z ⟶ X) (q : Z ⟶ Y)
    (_h : IsPullback p q f g) : Prop :=
  ∀ (x : X.obj) (y : Y.obj), f.hom.base x = g.hom.base y →
    ∃ z : Z.obj, p.hom.base z = x ∧ q.hom.base z = y

attribute [local instance] CompletedTensor.leftAlgebra in
open TensorProduct in
private theorem tensor_pushout {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
    [CompleteSpace B] [T2Space B] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
    [IsModuleTopology A C] [Module.Finite A C] [Algebra.Etale A C] :
    IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (algebraMap A C))
      (CommRingCat.ofHom (CompletedTensor.inl A B C))
      (CommRingCat.ofHom (CompletedTensor.inr A B C)) := by
  have : Module.FinitePresentation A C := .of_finite_of_finitePresentation A C
  have : Module.Projective A C := Module.Flat.projective_of_finitePresentation
  let : TopologicalSpace (B ⊗[A] C) := moduleTopology B (B ⊗[A] C)
  have : IsModuleTopology B (B ⊗[A] C) := ⟨rfl⟩
  let : IsTopologicalRing (B ⊗[A] C) := IsModuleTopology.isTopologicalRing B _
  let : IsHuberRing (B ⊗[A] C) := IsHuberRing.of_isModuleTopology (A := B)
  have hn : IsNaturallyComplete B (B ⊗[A] C) :=
    IsNaturallyComplete.of_projective (A := B) (M := B ⊗[A] C)
  let e := CompletedTensor.baseChangeEquiv A B C hn
  refine (CommRingCat.isPushout_tensorProduct A B C).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · ext x
    exact e.symm_apply_eq.mp (CompletedTensor.baseChangeEquiv_symm_inl A B C hn x) |>.symm
  · ext x
    exact e.symm_apply_eq.mp (CompletedTensor.baseChangeEquiv_symm_inr A B C hn x) |>.symm

private theorem tensor {A B C : TateChart.{u}} (f : B.space ⟶ A.space) (g : C.space ⟶ A.space)
    (hB : IsStablySheafyRing.{u,u} B.R) (hg : FiniteChart g) :
    ∃ (D : TateChart.{u}) (p : D.space ⟶ B.space) (q : D.space ⟶ C.space)
      (h : IsPullback p q f g), FiniteChart p ∧ Lifts p q h ∧
        IsPushout (CommRingCat.ofHom (ringMap f)) (CommRingCat.ofHom (ringMap g))
          (CommRingCat.ofHom (ringMap p)) (CommRingCat.ofHom (ringMap q)) := by
  let φ := ofPairHomEquiv A.sheaf B.sheaf f
  let ψ := ofPairHomEquiv A.sheaf C.sheaf g
  let := φ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  have hφ : φ.toRingHom = algebraMap A.R B.R := rfl
  have hψ : ψ.toRingHom = algebraMap A.R C.R := rfl
  have : IsAdicHom (algebraMap A.R B.R) :=
    IsAdicHom.of_isTateRing (f := φ.toRingHom) φ.continuous_toRingHom
  have ht : IsTopologicallyFiniteType (algebraMap A.R C.R) := hg.tft
  have := ht.isAdicHom
  let T := B.pair.completedTensor A.R C.pair
  have hT := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    B.pair C.pair hB ht
  have : IsTateRing (CompletedTensor A.R B.R C.R) :=
    IsTateRing.of_continuous (φ := (Pair.completedTensor.inl A.R B.pair C.pair).toRingHom)
      (Pair.completedTensor.inl A.R B.pair C.pair).continuous_toRingHom
  let D : TateChart.{u} := { R := CompletedTensor A.R B.R C.R, pair := T, sheaf := hT }
  let p := comapOfPair B.sheaf hT (Pair.completedTensor.inl A.R B.pair C.pair)
  let q := comapOfPair C.sheaf hT (Pair.completedTensor.inr A.R B.pair C.pair)
  have h : IsPullback p q f g := by
    simpa only [φ, ψ, comapOfPair_ofPairHomEquiv A.sheaf B.sheaf f,
      comapOfPair_ofPairHomEquiv A.sheaf C.sheaf g] using!
      affinoid_isPullback A.sheaf B.sheaf C.sheaf hT φ ψ hφ hψ
  refine ⟨D, p, q, h, ?_, fun x y hxy ↦ ?_, ?_⟩
  · change (ofPairHomEquiv B.sheaf hT p).IsFiniteEtale
    rw [ofPairHomEquiv_comapOfPair]
    exact Pair.completedTensor.isFiniteEtale_inl φ hφ ψ hψ hg
  · apply exists_ofPair_completedTensor_point A.sheaf B.sheaf C.sheaf hT φ ψ hφ hψ x y
    simpa only [φ, ψ, comapOfPair_ofPairHomEquiv A.sheaf B.sheaf f,
      comapOfPair_ofPairHomEquiv A.sheaf C.sheaf g] using! hxy
  · have : Module.Finite A.R C.R := Pair.Hom.IsFiniteEtale.finite hg
    have : Algebra.Etale A.R C.R := Pair.Hom.IsFiniteEtale.etale hg
    have : IsModuleTopology A.R C.R := Pair.Hom.IsFiniteEtale.isModuleTopology hg
    simp only [ringMap]
    erw [ofPairHomEquiv_comapOfPair B.sheaf hT,
      ofPairHomEquiv_comapOfPair C.sheaf hT, Pair.completedTensor.toRingHom_inl,
      Pair.completedTensor.toRingHom_inr]
    exact tensor_pushout

private theorem neighborhood (hX : X.IsLocallyNoetherianAnalytic) (x : X.obj)
    {U : Set X.obj} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ (A : TateChart.{u}) (i : A.space ⟶ X), IsStronglyNoetherian A.R ∧
      IsStablySheafyRing.{u,u} A.R ∧
      IsOpenImmersion i.hom ∧ x ∈ Set.range i.hom.base ∧ Set.range i.hom.base ⊆ U := by
  obtain ⟨W, hW, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.mp
    hX.isBasis_stronglyNoetherianAffinoidOpens (U := ⟨U, ho⟩) hx
  obtain ⟨R, _, _, _, _, _, _, _, _, T, P, hP, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp
      ((PreAdicSpace.mem_propOpens_iff _).mp hW)
  have hR : IsStablySheafyRing.{u,u} R := isStablySheafyRing_of_isStronglyNoetherian
  have hT := hR.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let A : TateChart.{u} := { R := R, pair := T, sheaf := hT }
  let E : A.space ≅ X.restrict W := (ofPairIsoOfPresentation T hT P hP) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm
  refine ⟨A, E.hom ≫ X.ofRestrict W, inferInstance, hR, inferInstance, ?_, ?_⟩
  · refine ⟨E.inv.hom.base ⟨x, hxW⟩, ?_⟩
    refine Eq.trans (congrArg (fun k : X.restrict W ⟶ X ↦ k.hom.base ⟨x, hxW⟩)
      (E.inv_hom_id_assoc (X.ofRestrict W))) (ofRestrict_base_apply X W _)
  · rintro _ ⟨z, rfl⟩
    simp only [ObjectProperty.FullSubcategory.comp_hom, PreAdicSpace.comp_base, TopCat.coe_comp,
      Function.comp_apply]
    rw [ofRestrict_base_apply]
    exact hWU (E.hom.hom.base z).property

private theorem onPoint {f g : X ⟶ Y} (e : f = g) (x : X.obj) :
    f.hom.base x = g.hom.base x :=
  congrArg (fun k : X ⟶ Y ↦ k.hom.base x) e

private theorem etaleLocal {f : X ⟶ S} (hS : S.IsAnalytic)
    (h : ∀ x : X.obj, ∃ (U : AdicSpace.{u}) (u : U ⟶ X), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ IsEtaleLocalDescription (u ≫ f)) :
    IsEtaleLocalDescription f := by
  choose U u hu hx he using h
  exact IsEtaleLocalDescription.of_jointly_surjective hS u (fun x ↦ ⟨x, hx x⟩) he

private theorem cut (p : Z ⟶ X) (i : Y ⟶ X) [IsOpenImmersion i.hom] (z : Z.obj)
    (hz : p.hom.base z ∈ Set.range i.hom.base) :
    ∃ (W : AdicSpace.{u}) (b : W ⟶ Z) (a : W ⟶ Y), IsPullback b a p i ∧
      IsOpenImmersion b.hom ∧ z ∈ Set.range b.hom.base := by
  refine ⟨_, pullback.fst p i, pullback.snd p i, .of_hasPullback _ _, inferInstance, ?_⟩
  rw [range_pullback_fst_of_isOpenImmersion_right]
  exact hz

private theorem restrictSquare {U V : AdicSpace.{u}} {p : Z ⟶ X} {q : Z ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback p q f g)
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i.hom] [IsOpenImmersion j.hom]
    (z : Z.obj) (hx : p.hom.base z ∈ Set.range i.hom.base)
    (hy : q.hom.base z ∈ Set.range j.hom.base) :
    ∃ (W : AdicSpace.{u}) (b : W ⟶ Z) (r : W ⟶ U) (s : W ⟶ V),
      IsOpenImmersion b.hom ∧ z ∈ Set.range b.hom.base ∧ b ≫ p = r ≫ i ∧ b ≫ q = s ≫ j ∧
      IsPullback r s (i ≫ f) (j ≫ g) := by
  obtain ⟨T, a, l, ht, ha, t, rfl⟩ := cut p i z hx
  obtain ⟨W, b, s, hw, hb, w, ew⟩ := cut (a ≫ q) j t ((comp_hom_base_apply a q t).symm ▸ hy)
  refine ⟨W, b ≫ a, b ≫ l, s, inferInstance, ⟨w, by rw [comp_hom_base_apply, ew]⟩, ?_, ?_, ?_⟩
  · rw [Category.assoc, ht.w, Category.assoc]
  · rw [Category.assoc, hw.w]
  · exact hw.paste_horiz (ht.flip.paste_vert h)

private theorem chart {f : X ⟶ S} (hf : IsEtaleLocalDescription f) (x : X.obj) :
    ∃ (A B : TateChart.{u}) (U : AdicSpace.{u}) (i : A.space ⟶ S) (u : U ⟶ X)
      (j : U ⟶ B.space) (g : B.space ⟶ A.space),
      IsOpenImmersion i.hom ∧ IsOpenImmersion u.hom ∧ IsOpenImmersion j.hom ∧
      FiniteChart g ∧ x ∈ Set.range u.hom.base ∧ u ≫ f = j ≫ g ≫ i := by
  obtain ⟨c⟩ := hf.exists_affinoid_factorization x
  let A : TateChart.{u} := { R := c.data.Target, pair := c.data.targetPair, sheaf := c.data.isSheafyTarget }
  let B : TateChart.{u} := { R := c.data.Source, pair := c.data.sourcePair, sheaf := c.data.isSheafySource }
  refine ⟨A, B, c.U, c.i, c.u, c.j, comapOfPair A.sheaf B.sheaf c.data.pairHom,
    c.isOpenImmersion_i, c.isOpenImmersion_u, c.isOpenImmersion_j, ?_, c.mem, c.fac⟩
  change (ofPairHomEquiv A.sheaf B.sheaf (comapOfPair A.sheaf B.sheaf c.data.pairHom)).IsFiniteEtale
  rw [ofPairHomEquiv_comapOfPair]
  exact c.data.isFiniteEtale

private theorem inside {A B C D : AdicSpace.{u}} {f : B ⟶ A} {g : C ⟶ A}
    {p : D ⟶ B} {q : D ⟶ C} (h : IsPullback p q f g) (i : A ⟶ S) [IsOpenImmersion i.hom]
    (u : X ⟶ B) (v : Y ⟶ C) [IsOpenImmersion u.hom] [IsOpenImmersion v.hom]
    {r : Z ⟶ X} {s : Z ⟶ Y} (hZ : IsPullback r s (u ≫ f ≫ i) (v ≫ g ≫ i)) :
    ∃ b : Z ⟶ D, IsOpenImmersion b.hom ∧ b ≫ p = r ≫ u ∧ b ≫ q = s ≫ v := by
  let a := pullback.snd u p
  let l := pullback.fst u p
  have hu : IsPullback l a u p := .of_hasPullback _ _
  have ht := hu.paste_vert (h.comp_monoTC i)
  have hw := hZ.of_right' ht
  have hb := isOpenImmersion_fst_of_isPullback hw
  refine ⟨ht.lift r (s ≫ v) (by rw [hZ.w, Category.assoc]) ≫ a, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hu.w, ← Category.assoc, ht.lift_fst]
  · rw [Category.assoc, ht.lift_snd]

private theorem refineMap {A : TateChart.{u}} (i : A.space ⟶ S) [IsOpenImmersion i.hom]
    (f : X ⟶ S) (hX : X.IsLocallyNoetherianAnalytic) (x : X.obj)
    (hx : f.hom.base x ∈ Set.range i.hom.base) :
    ∃ (B : TateChart.{u}) (u : B.space ⟶ X) (a : B.space ⟶ A.space),
      IsStablySheafyRing.{u,u} B.R ∧ IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ u ≫ f = a ≫ i := by
  obtain ⟨B, u, _, hB, hu, hxu, h⟩ := neighborhood hX x
    (i.hom.isOpenEmbedding.isOpen_range.preimage
      (show Continuous f.hom.base from f.hom.base.hom.continuous)) hx
  have h' : Set.range (u ≫ f).hom.base ⊆ Set.range i.hom.base := by
    rintro _ ⟨b, rfl⟩
    rw [comp_hom_base_apply]
    exact h ⟨b, rfl⟩
  exact ⟨B, u, liftOfIsOpenImmersion i (u ≫ f) h', hB, hu, hxu,
    (liftOfIsOpenImmersion_fac _ _ _).symm⟩

/-- Paper: Complete, I.3.5.3.2, p. 103. Base change of an analytic étale morphism to
a locally noetherian analytic adic space, for any cartesian square. -/
public theorem etale_baseChange {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback p q f g) (hX : X.IsLocallyNoetherianAnalytic)
    (hg : IsEtaleLocalDescription g) : IsEtaleLocalDescription p := by
  apply etaleLocal hX.isAnalytic
  intro z
  obtain ⟨A, C, V, i, v, j, c, hi, hv, hj, hc, hy, e⟩ := chart hg (q.hom.base z)
  have hx : f.hom.base (p.hom.base z) ∈ Set.range i.hom.base := by
    obtain ⟨y, ey⟩ := hy
    refine ⟨(j ≫ c).hom.base y, ?_⟩
    rw [← comp_hom_base_apply, Category.assoc, ← e, comp_hom_base_apply, ey,
      ← comp_hom_base_apply, ← h.w, comp_hom_base_apply]
  obtain ⟨B, u, a, hB, hu, hxu, eu⟩ := refineMap i f hX _ hx
  obtain ⟨D, l, k, hd, hl, _⟩ := tensor a c hB hc
  obtain ⟨W, b, r, s, hb, hz, hbp, _, hw⟩ := restrictSquare h u v z hxu hy
  rw [eu, e, ← Category.id_comp a] at hw
  rw [Category.assoc] at hw
  obtain ⟨t, ht, et, _⟩ := inside hd i (𝟙 B.space) j hw
  rw [Category.comp_id] at et
  refine ⟨W, b, hb, hz, ?_⟩
  rw [hbp, ← et, Category.assoc]
  exact ((IsEtaleLocalDescription.of_isFiniteEtale hl.geom).comp_isOpenImmersion
    u hX.isAnalytic).isOpenImmersion_comp t

/-- Paper: Complete, I.3.5.3.2, p. 103. Every pair of compatible adic points lifts to
the pullback when one leg is étale and the other source is locally noetherian analytic. -/
public theorem exists_pullback_point {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback p q f g) (hX : X.IsLocallyNoetherianAnalytic)
    (hg : IsEtaleLocalDescription g) (x : X.obj) (y : Y.obj)
    (hxy : f.hom.base x = g.hom.base y) :
    ∃ z : Z.obj, p.hom.base z = x ∧ q.hom.base z = y := by
  obtain ⟨A, C, V, i, v, j, c, hi, hv, hj, hc, ⟨y', rfl⟩, e⟩ := chart hg y
  have hx : f.hom.base x ∈ Set.range i.hom.base := by
    refine ⟨(j ≫ c).hom.base y', ?_⟩
    rw [← comp_hom_base_apply, Category.assoc, ← e, comp_hom_base_apply, hxy]
  obtain ⟨B, u, a, hB, hu, ⟨x', rfl⟩, eu⟩ := refineMap i f hX _ hx
  obtain ⟨D, l, k, hd, _, hl, _⟩ := tensor a c hB hc
  have exy : a.hom.base x' = c.hom.base (j.hom.base y') := by
    apply i.hom.isOpenEmbedding.injective
    rw [← comp_hom_base_apply, ← eu, comp_hom_base_apply, hxy,
      ← comp_hom_base_apply v, e, comp_hom_base_apply, comp_hom_base_apply]
  obtain ⟨d, hdx, hdy⟩ := hl _ _ exy
  obtain ⟨W, b, s, hw, _, w, ew⟩ := cut k j d ⟨y', hdy.symm⟩
  have es : s.hom.base w = y' := by
    apply j.hom.isOpenEmbedding.injective
    rw [← comp_hom_base_apply, ← hw.w, comp_hom_base_apply, ew, hdy]
  have comm : (b ≫ l ≫ u) ≫ f = (s ≫ v) ≫ g := by
    simp only [Category.assoc, eu, e, reassoc_of% hd.w, ← reassoc_of% hw.w]
  let t := h.lift _ _ comm
  refine ⟨t.hom.base w, ?_, ?_⟩
  · rw [← comp_hom_base_apply, h.lift_fst, comp_hom_base_apply, ew, comp_hom_base_apply, hdx]
  · rw [← comp_hom_base_apply, h.lift_snd, comp_hom_base_apply, es]

private theorem support {A B : TateChart.{u}} (f : B.space ⟶ A.space) (x : B.space.obj) (t : A.R) :
    (ofPairHomEquiv A.sheaf B.sheaf f).toRingHom t ∈
      (ofPairHomeomorph B.pair B.sheaf x).val.supp ↔
    t ∈ (ofPairHomeomorph A.pair A.sheaf (f.hom.base x)).val.supp := by
  let φ := ofPairHomEquiv A.sheaf B.sheaf f
  have eq := ofPairHomeomorph_comapOfPair_apply A.sheaf B.sheaf φ x
  erw [comapOfPair_ofPairHomEquiv A.sheaf B.sheaf f] at eq
  erw [eq, Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap]

private theorem unit_of_range {A B T : TateChart.{u}} (s : B.space ⟶ A.space) (i : T.space ⟶ A.space)
    (hi : Set.range i.hom.base ⊆ Set.range s.hom.base)
    (t : A.R) (ht : (ofPairHomEquiv A.sheaf B.sheaf s).toRingHom t = 1) :
    IsUnit ((ofPairHomEquiv A.sheaf T.sheaf i).toRingHom t) := by
  apply (isUnit_iff_forall_mem_spa_notMem_supp T.pair.plus T.pair.isRingOfIntegralElements _).mpr
  intro v hv
  obtain ⟨x, ex⟩ := (ofPairHomeomorph T.pair T.sheaf).surjective ⟨v, hv⟩
  obtain ⟨y, ey⟩ := hi ⟨x, rfl⟩
  intro h
  erw [← show (ofPairHomeomorph T.pair T.sheaf x).val = v from congrArg Subtype.val ex,
    support i, ← ey, ← support s, ht] at h
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr h)

private theorem sectionRing {R B T : Type u} [CommRing R] [CommRing B] [CommRing T]
    (s : R →+* B) (g : B →+* R) (i : R →+* T) (hs : s.Etale)
    (h : s.comp g = RingHom.id B) (hu : ∀ t, s t = 1 → IsUnit (i t)) :
    (i.comp g).comp s = i := by
  let := s.toAlgebra
  have : Algebra.Etale R B := hs
  have inv (b : B) : s (g b) = b := DFunLike.congr_fun h b
  have surj : Function.Surjective (algebraMap R B) := fun b ↦ ⟨g b, inv b⟩
  have hfg : (RingHom.ker s).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R B) surj
  obtain ⟨e, he, hk⟩ := (Ideal.isIdempotentElem_iff_of_fg _ hfg).mp
    ((Algebra.FormallyEtale.iff_of_surjective surj).mp inferInstance)
  have hse : s e = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.subset_span (Set.mem_singleton e))
  have hunit := hu (1 - e) (by rw [map_sub, hse, map_one, sub_zero])
  have hie : i e = 0 := by
    apply hunit.mul_right_inj.mp
    rw [← map_mul, sub_mul, one_mul, he.eq, sub_self, map_zero, mul_zero]
  ext t
  have ht : g (s t) - t ∈ RingHom.ker s := by
    rw [RingHom.mem_ker, map_sub, inv, sub_self]
  rw [hk, Ideal.mem_span_singleton] at ht
  obtain ⟨a, ha⟩ := ht
  rw [RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, ha, map_mul, hie, zero_mul]

private theorem openSection {A B : TateChart.{u}} {g : B.space ⟶ A.space} (hg : FiniteChart g)
    (hA : A.space.IsLocallyNoetherianAnalytic) (s : A.space ⟶ B.space) (hs : s ≫ g = 𝟙 _)
    (x : A.space.obj) :
    ∃ (T : AdicSpace.{u}) (u : T ⟶ A.space), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ IsOpenImmersion (u ≫ s).hom := by
  let φ := ofPairHomEquiv B.sheaf A.sheaf s
  let ψ := ofPairHomEquiv A.sheaf B.sheaf g
  have he : φ.comp ψ = Pair.Hom.id _ := by
    erw [← ofPairHomEquiv_comp A.sheaf B.sheaf A.sheaf s g, hs, ofPairHomEquiv_id]
  have hφ : φ.IsFiniteEtale := Pair.Hom.IsFiniteEtale.of_comp
    (Pair.Hom.IsFiniteEtale.etale hg) (he.symm ▸ Pair.Hom.isFiniteEtale_id _)
  have ho := (FiniteChart.geom (f := s) hφ).isOpenMap.isOpen_range
  obtain ⟨T, i, _, _, hi, ⟨t, ht⟩, hr⟩ :=
    neighborhood (hg.geom.isLocallyNoetherianAnalytic_source hA) _ ho ⟨x, rfl⟩
  have comm : (i ≫ g) ≫ s = i := by
    apply (ofPairHomEquiv B.sheaf T.sheaf).injective
    erw [ofPairHomEquiv_comp B.sheaf A.sheaf T.sheaf (i ≫ g) s,
      ofPairHomEquiv_comp A.sheaf B.sheaf T.sheaf i g]
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp]
    exact sectionRing φ.toRingHom ψ.toRingHom
      (ofPairHomEquiv B.sheaf T.sheaf i).toRingHom hφ.etale
      (by rw [← Pair.Hom.toRingHom_comp, he, Pair.Hom.toRingHom_id]) (unit_of_range s i hr)
  have : Mono s := mono_of_mono_fac (show s ≫ g = 𝟙 _ from hs)
  have hp := IsPullback.of_id_snd_comp_mono (i ≫ g) s
  rw [comm] at hp
  refine ⟨T.space, i ≫ g, isOpenImmersion_fst_of_isPullback hp, ⟨t, ?_⟩, by rw [comm]; exact hi⟩
  rw [comp_hom_base_apply, ht, ← comp_hom_base_apply, hs]
  simp

private theorem cancelOpen (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion g.hom]
    (h : IsOpenImmersion (f ≫ g).hom) : IsOpenImmersion f.hom := by
  have hr := (exists_comp_eq_iff_of_isOpenImmersion g (f ≫ g)).mp ⟨f, rfl⟩
  rw [liftOfIsOpenImmersion_uniq g (f ≫ g) hr f rfl]
  infer_instance

private theorem sectionLocal {g : Y ⟶ X} (hg : IsEtaleLocalDescription g)
    (hX : X.IsLocallyNoetherianAnalytic) (s : X ⟶ Y) (hs : s ≫ g = 𝟙 _) (x : X.obj) :
    ∃ (T : AdicSpace.{u}) (u : T ⟶ X), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ IsOpenImmersion (u ≫ s).hom := by
  obtain ⟨A, C, V, i, v, j, c, hi, hv, hj, hc, hy, e⟩ := chart hg (s.hom.base x)
  obtain ⟨B, u, _, hB, hu, ⟨x', rfl⟩, hr⟩ := neighborhood hX x
    (v.hom.isOpenEmbedding.isOpen_range.preimage s.hom.base.hom.continuous) hy
  have hr' : Set.range (u ≫ s).hom.base ⊆ Set.range v.hom.base := by
    rintro _ ⟨b, rfl⟩
    rw [comp_hom_base_apply]
    exact hr ⟨b, rfl⟩
  let b := liftOfIsOpenImmersion v (u ≫ s) hr'
  have hb : b ≫ v = u ≫ s := liftOfIsOpenImmersion_fac _ _ _
  let a := (b ≫ j) ≫ c
  have ha : a ≫ i = u := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc, ← e, ← Category.assoc, hb, Category.assoc, hs,
      Category.comp_id]
  have hoa := cancelOpen a i (ha.symm ▸ hu)
  obtain ⟨D, l, k, hd, hl, _⟩ := tensor a c hB hc
  have hk := isOpenImmersion_snd_of_isPullback hd
  have comm : 𝟙 B.space ≫ a = (b ≫ j) ≫ c := Category.id_comp _
  let r := hd.lift _ _ comm
  obtain ⟨T, t, ht, ⟨z, hz⟩, hot⟩ := openSection hl (hX.of_isOpenImmersion u)
    r (hd.lift_fst _ _ comm) x'
  have heq : (t ≫ r) ≫ k = (t ≫ b) ≫ j := by
    rw [Category.assoc, hd.lift_snd, Category.assoc]
  have ho : IsOpenImmersion ((t ≫ b) ≫ j).hom := by rw [← heq]; infer_instance
  have := cancelOpen _ _ ho
  refine ⟨T, t ≫ u, inferInstance, ⟨z, by rw [comp_hom_base_apply, hz]⟩, ?_⟩
  rw [Category.assoc, ← hb, ← Category.assoc]
  infer_instance

/-- Paper: Complete, I.3.5.3.2, p. 103. The graph of a map between étale spaces
is locally an open immersion into their product. This gives cancellation. -/
public theorem etale_cancel {f : X ⟶ Y} {g : Y ⟶ S} (hS : S.IsLocallyNoetherianAnalytic)
    (hfg : IsEtaleLocalDescription (f ≫ g)) (hg : IsEtaleLocalDescription g) :
    IsEtaleLocalDescription f := by
  have hX := hfg.isLocallyNoetherianAnalytic_source hS
  have hY := hg.isLocallyNoetherianAnalytic_source hS
  have := hasPullback_of_locallyOfFiniteType_left hfg.locallyOfFiniteType
    (IsAdic.of_isAnalytic g hS.isAnalytic) hY.isLocallyStablySheafy
  have h := IsPullback.of_hasPullback (f ≫ g) g
  have hp := etale_baseChange h hX hg
  have hq := etale_baseChange h.flip hY hfg
  have comm : 𝟙 X ≫ f ≫ g = f ≫ g := Category.id_comp _
  let s := h.lift _ _ comm
  apply etaleLocal hY.isAnalytic
  intro x
  obtain ⟨T, u, hu, hx, ho⟩ := sectionLocal hp hX s (h.lift_fst _ _ comm) x
  refine ⟨T, u, hu, hx, ?_⟩
  simpa only [Category.assoc, s, h.lift_snd] using hq.isOpenImmersion_comp (u ≫ s)

private def ChartOver (f : X ⟶ S) (x : X.obj) {A : TateChart.{u}} (i : A.space ⟶ S) : Prop :=
  ∃ (B : TateChart.{u}) (U : AdicSpace.{u}) (u : U ⟶ X) (j : U ⟶ B.space) (g : B.space ⟶ A.space),
    IsOpenImmersion u.hom ∧ IsOpenImmersion j.hom ∧ FiniteChart g ∧
    x ∈ Set.range u.hom.base ∧ u ≫ f = j ≫ g ≫ i

private theorem refinable {f : X ⟶ S} (hf : IsEtaleLocalDescription f) (x : X.obj) :
    ∃ O : Set S.obj, IsOpen O ∧ f.hom.base x ∈ O ∧
      ∀ (A : TateChart.{u}) (i : A.space ⟶ S), IsOpenImmersion i.hom →
        IsStablySheafyRing.{u,u} A.R → f.hom.base x ∈ Set.range i.hom.base →
        Set.range i.hom.base ⊆ O → ChartOver f x i := by
  obtain ⟨E, C, V, k, v, j, c, hk, hv, hj, hc, ⟨y, rfl⟩, e⟩ := chart hf x
  refine ⟨_, k.hom.isOpenEmbedding.isOpen_range, ⟨(j ≫ c).hom.base y, ?_⟩, ?_⟩
  · rw [← comp_hom_base_apply, Category.assoc, ← e, comp_hom_base_apply]
  intro A i hi hA hx hr
  let a := liftOfIsOpenImmersion k i hr
  have ha : a ≫ k = i := liftOfIsOpenImmersion_fac _ _ _
  obtain ⟨B, p, q, h, hp, hl, _⟩ := tensor a c hA hc
  obtain ⟨z, ez⟩ := hx
  have hy : a.hom.base z = c.hom.base (j.hom.base y) := by
    apply k.hom.isOpenEmbedding.injective
    rw [← comp_hom_base_apply, ha, ez, ← comp_hom_base_apply, e, comp_hom_base_apply, comp_hom_base_apply]
  obtain ⟨b, _, eb⟩ := hl z _ hy
  obtain ⟨U, t, l, hu, ht, w, ew⟩ := cut q j b ⟨y, eb.symm⟩
  have hq := isOpenImmersion_snd_of_isPullback h
  have := isOpenImmersion_snd_of_isPullback hu
  refine ⟨B, U, l ≫ v, t, p, inferInstance, ht, hp, ⟨w, ?_⟩, ?_⟩
  · have ey : l.hom.base w = y := by
      apply j.hom.isOpenEmbedding.injective
      rw [← comp_hom_base_apply, ← hu.w, comp_hom_base_apply, ew, eb]
    rw [comp_hom_base_apply, ey]
  · rw [Category.assoc, e, ← Category.assoc, ← hu.w, Category.assoc, ← ha, ← Category.assoc p,
      h.w, Category.assoc]

/-- Paper: Complete, I.3.5.3.2, p. 103. Products of étale objects over the base
are étale. Both finite charts are first restricted to the same affinoid base. -/
public theorem etale_product {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback p q f g) (hS : S.IsLocallyNoetherianAnalytic)
    (hf : IsEtaleLocalDescription f) (hg : IsEtaleLocalDescription g) :
    IsEtaleLocalDescription (p ≫ f) := by
  apply etaleLocal hS.isAnalytic
  intro z
  have e := onPoint h.w z
  rw [comp_hom_base_apply, comp_hom_base_apply] at e
  obtain ⟨O, ho, hx, H⟩ := refinable hf (p.hom.base z)
  obtain ⟨P, hp, hy, K⟩ := refinable hg (q.hom.base z)
  obtain ⟨A, i, _, hA, hi, hz, hr⟩ := neighborhood hS _ (ho.inter hp) ⟨hx, e.symm ▸ hy⟩
  obtain ⟨B, U, u, j, a, hu, hj, ha, hx', eu⟩ := H A i hi hA hz (hr.trans Set.inter_subset_left)
  obtain ⟨C, V, v, k, c, hv, hk, hc, hy', ev⟩ :=
    K A i hi hA (e ▸ hz) (hr.trans Set.inter_subset_right)
  have hB : IsStablySheafyRing.{u,u} B.R := hA.of_isTopologicallyFiniteType ha.tft
  obtain ⟨D, l, m, hd, hl, _⟩ := tensor a c hB hc
  obtain ⟨W, b, r, s, hb, hzb, hbp, _, hw⟩ := restrictSquare h u v z hx' hy'
  rw [eu, ev] at hw
  obtain ⟨t, ht, et, _⟩ := inside hd i j k hw
  refine ⟨W, b, hb, hzb, ?_⟩
  rw [← Category.assoc, hbp, Category.assoc, eu, ← Category.assoc, ← et, Category.assoc,
    ← Category.assoc l]
  exact ((IsEtaleLocalDescription.of_isFiniteEtale (hl.comp ha).geom).comp_isOpenImmersion
    i hS.isAnalytic).isOpenImmersion_comp t

private theorem graphSquare {U V W P Q R : AdicSpace.{u}} {f : U ⟶ W} {g : V ⟶ W}
    {i : W ⟶ S} {p : P ⟶ U} {q : P ⟶ V} {a : Q ⟶ U} {b : Q ⟶ V} {c : R ⟶ W} {d : R ⟶ V}
    (h : IsPullback p q f g) (hq : IsPullback a b (f ≫ i) (g ≫ i))
    (hr : IsPullback c d i (g ≫ i)) :
    ∃ (w : P ⟶ Q) (r : Q ⟶ R) (s : V ⟶ R), w ≫ a = p ∧ s ≫ d = 𝟙 _ ∧
      IsPullback w q r s := by
  have h' := hq.of_bot' hr
  let r := hr.lift (a ≫ f) b (by rw [Category.assoc, hq.w])
  let s := hr.lift g (𝟙 V) (Category.id_comp _).symm
  have hgs : s ≫ c = g := hr.lift_fst _ _ _
  have hqc : IsPullback a r f c := h'
  rw [← hgs] at h
  exact ⟨_, r, s, hqc.lift_fst _ _ _, hr.lift_snd _ _ _, h.of_right' hqc⟩

/-- Paper: Complete, I.3.5.3.2, p. 103. The ambient pullback of any two arrows
of the small site is again an étale object over the base. -/
public theorem etale_pullback {W : AdicSpace.{u}} {p : Z ⟶ X} {q : Z ⟶ Y}
    {f : X ⟶ W} {g : Y ⟶ W} {i : W ⟶ S} (h : IsPullback p q f g)
    (hS : S.IsLocallyNoetherianAnalytic) (hf : IsEtaleLocalDescription (f ≫ i))
    (hg : IsEtaleLocalDescription (g ≫ i)) (hi : IsEtaleLocalDescription i) :
    IsEtaleLocalDescription (p ≫ f ≫ i) := by
  have hY := hg.isLocallyNoetherianAnalytic_source hS
  have := hasPullback_of_locallyOfFiniteType_left hf.locallyOfFiniteType
    (IsAdic.of_isAnalytic (g ≫ i) hS.isAnalytic) hY.isLocallyStablySheafy
  have := hasPullback_of_locallyOfFiniteType_left hi.locallyOfFiniteType
    (IsAdic.of_isAnalytic (g ≫ i) hS.isAnalytic) hY.isLocallyStablySheafy
  have hq := IsPullback.of_hasPullback (f ≫ i) (g ≫ i)
  have hr := IsPullback.of_hasPullback i (g ≫ i)
  obtain ⟨w, r, s, hw, hs, hwq⟩ := graphSquare h hq hr
  have het := etale_product hq hS hf hg
  apply etaleLocal hS.isAnalytic
  intro z
  obtain ⟨T, u, hu, hz, ho⟩ :=
    sectionLocal (etale_baseChange hr.flip hY hi) hY s hs (q.hom.base z)
  obtain ⟨L, l, k, hl, hol, hzl⟩ := cut q u z hz
  have := isOpenImmersion_fst_of_isPullback (hl.paste_horiz hwq)
  refine ⟨L, l, hol, hzl, ?_⟩
  rw [← hw, Category.assoc, ← Category.assoc l]
  exact het.isOpenImmersion_comp (l ≫ w)

/-- In a rational subdomain the map on rings has dense image after inverting
one denominator. This form records the approximation property separately. -/
@[expose] public def DenseLocalization {B C : TateChart.{u}} (i : C.space ⟶ B.space) : Prop :=
  ∃ (s : B.R) (e : Localization.Away s →+* C.R), DenseRange e ∧
    e.comp (algebraMap B.R (Localization.Away s)) =
      (ofPairHomEquiv B.sheaf C.sheaf i).toRingHom

private theorem rational {B : TateChart.{u}} [IsStronglyNoetherian B.R]
    (x : B.space.obj) {O : Set B.space.obj} (ho : IsOpen O) (hx : x ∈ O) :
    ∃ (C : TateChart.{u}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R ∧
      IsOpenImmersion i.hom ∧ DenseLocalization i ∧
      x ∈ Set.range i.hom.base ∧ Set.range i.hom.base ⊆ O := by
  let e := ofPairHomeomorph B.pair B.sheaf
  let W : Opens (spa B.pair.plus) := ⟨e.symm ⁻¹' O, ho.preimage e.symm.continuous⟩
  have hx' : e x ∈ W := Set.mem_preimage.mpr (by erw [e.symm_apply_apply]; exact hx)
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_spaRationalOpens B.pair.plus) hx'
  obtain ⟨F, s, hF, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hU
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
  have ht : IsStablySheafyRing.{u,u} (UniformSpace.Completion L) :=
    isStablySheafyRing_of_isStronglyNoetherian
  have hT := ht.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let C : TateChart.{u} := { R := UniformSpace.Completion L, pair := T, sheaf := hT }
  let i := comapOfPair B.sheaf hT φ
  have hi := range_comapOfPair_toCompletionLocHom P B.pair hP F s L hd B.sheaf hT
  refine ⟨C, i, hn, isOpenImmersion_comapOfPair_toCompletionLocHom P B.pair hP F s L hd hF
    B.sheaf hT, ?_, hi.symm ▸ hxU, ?_⟩
  · refine ⟨s, UniformSpace.Completion.coeRingHom, UniformSpace.Completion.denseRange_coe, ?_⟩
    erw [ofPairHomEquiv_comapOfPair B.sheaf hT φ, PairOfDefinition.toRingHom_toCompletionLocHom]
    ext t
    rw [RingHom.comp_apply, PairOfDefinition.toCompletionLoc_apply]
    rfl
  · erw [hi]
    intro y hy
    have hm : e.symm (e y) ∈ O := hUW hy
    erw [e.symm_apply_apply] at hm
    exact hm

/-- Paper: Complete, I.3.5.3.2, p. 104. Simultaneous refinement of two successive
étale maps. The middle open immersion can be chosen to be a completed rational
localization. In particular its algebraic localization has dense image. -/
public theorem composite_charts {f : X ⟶ Y} {g : Y ⟶ S}
    (hS : S.IsLocallyNoetherianAnalytic) (hf : IsEtaleLocalDescription f)
    (hg : IsEtaleLocalDescription g) (x : X.obj) :
    ∃ (A B C D : TateChart.{u}) (V : AdicSpace.{u})
      (v : V ⟶ X) (j : V ⟶ D.space) (a : D.space ⟶ C.space) (i : C.space ⟶ B.space)
      (b : B.space ⟶ A.space) (u : A.space ⟶ S),
      IsStronglyNoetherian A.R ∧ IsStronglyNoetherian B.R ∧ IsStronglyNoetherian C.R ∧
      IsStronglyNoetherian D.R ∧ IsOpenImmersion v.hom ∧ x ∈ Set.range v.hom.base ∧
      IsOpenImmersion j.hom ∧ FiniteChart a ∧ IsOpenImmersion i.hom ∧ DenseLocalization i ∧
      FiniteChart b ∧ IsOpenImmersion u.hom ∧ v ≫ f ≫ g = j ≫ a ≫ i ≫ b ≫ u := by
  obtain ⟨O, ho, hy, H⟩ := refinable hg (f.hom.base x)
  obtain ⟨A, u, hA, hss, hu, hxA, hr⟩ := neighborhood hS _ ho hy
  obtain ⟨B, U, t, k, b, ht, hk, hb, hxU, et⟩ := H A u hu hss hxA hr
  have hB : IsStronglyNoetherian B.R := hb.tft.isStronglyNoetherian
  obtain ⟨W, w, l, hw, hw', z, ez⟩ := cut f t x hxU
  have hU := (hg.isLocallyNoetherianAnalytic_source hS).of_isOpenImmersion t
  have hl := (etale_baseChange hw.flip hU hf).comp_isOpenImmersion k hb.geom.isAnalytic_source
  obtain ⟨P, hp, hz, K⟩ := refinable hl z
  obtain ⟨C, i, hC, hi, hd, hzC, hc⟩ := rational _ hp hz
  obtain ⟨D, V, r, j, a, hvr, hj, ha, ⟨y, ey⟩, er⟩ :=
    K C i hi isStablySheafyRing_of_isStronglyNoetherian hzC hc
  have hD : IsStronglyNoetherian D.R := ha.tft.isStronglyNoetherian
  refine ⟨A, B, C, D, V, r ≫ w, j, a, i, b, u, hA, hB, hC, hD, inferInstance,
    ⟨y, by rw [comp_hom_base_apply, ey, ez]⟩, hj, ha, hi, hd, hb, hu, ?_⟩
  simp only [Category.assoc, reassoc_of% hw.w, et, reassoc_of% er]

/-- Composition reduces to the case of two single finite étale charts separated by
one open immersion with dense localized ring map. -/
public theorem etale_comp_of_middle
    (middle : ∀ {A B C D : TateChart.{u}} (a : D.space ⟶ C.space) (i : C.space ⟶ B.space)
      (b : B.space ⟶ A.space), IsStronglyNoetherian A.R → IsStronglyNoetherian B.R →
      IsStronglyNoetherian C.R → IsStronglyNoetherian D.R → FiniteChart a →
      IsOpenImmersion i.hom → DenseLocalization i → FiniteChart b →
      IsEtaleLocalDescription (a ≫ i ≫ b))
    {f : X ⟶ Y} {g : Y ⟶ S} (hS : S.IsLocallyNoetherianAnalytic)
    (hf : IsEtaleLocalDescription f) (hg : IsEtaleLocalDescription g) :
    IsEtaleLocalDescription (f ≫ g) := by
  apply etaleLocal hS.isAnalytic
  intro x
  obtain ⟨A, B, C, D, V, v, j, a, i, b, u, hA, hB, hC, hD, hv, hx, hj, ha, hi, hd, hb, hu, e⟩ :=
    composite_charts hS hf hg x
  refine ⟨V, v, hv, hx, ?_⟩
  rw [e, ← Category.assoc i, ← Category.assoc a]
  have hm := middle a i b hA hB hC hD ha hi hd hb
  exact (hm.comp_isOpenImmersion u hS.isAnalytic).isOpenImmersion_comp j

end Charts

section Extension

/-- A descent datum for a single finite étale algebra. Only the ordinary ring
pushout is required. The topology and the plus ring are recovered in the proof. -/
@[expose] public def ExtendsAcross {B C D : TateChart.{u}} (a : D.space ⟶ C.space)
    (i : C.space ⟶ B.space) : Prop :=
  ∃ (E : Type u) (_ : CommRing E) (r : B.R →+* E) (s : E →+* D.R),
    r.Finite ∧ r.Etale ∧ IsPushout (CommRingCat.ofHom (ringMap i)) (CommRingCat.ofHom r)
      (CommRingCat.ofHom (ringMap a)) (CommRingCat.ofHom s)

private theorem pushoutPair {B C D : TateChart.{u}} {E : Type u} [CommRing E]
    [TopologicalSpace E] [IsTopologicalRing E] [IsHuberRing E]
    {P : Pair E} (i : Pair.Hom B.pair C.pair) (a : Pair.Hom C.pair D.pair)
    (ha : a.IsFiniteEtale) (r : Pair.Hom B.pair P) (s : Pair.Hom P D.pair)
    (h : IsPushout (CommRingCat.ofHom i.toRingHom) (CommRingCat.ofHom r.toRingHom)
      (CommRingCat.ofHom a.toRingHom) (CommRingCat.ofHom s.toRingHom)) :
    IsCompletedPushout i r a s := by
  apply IsCompletedPushout.of_existsUnique_desc
  · apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp]
    exact congrArg CommRingCat.Hom.hom h.w
  intro T _ _ _ _ _ _ _ U l k e
  have ew : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom l.toRingHom =
      CommRingCat.ofHom r.toRingHom ≫ CommRingCat.ofHom k.toRingHom := by
    apply CommRingCat.hom_ext
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, Pair.Hom.toRingHom_comp] using
      congrArg Pair.Hom.toRingHom e
  let m := h.desc _ _ ew
  have hm : m.hom.comp a.toRingHom = l.toRingHom :=
    congrArg CommRingCat.Hom.hom (h.inl_desc _ _ ew)
  have hn : m.hom.comp s.toRingHom = k.toRingHom :=
    congrArg CommRingCat.Hom.hom (h.inr_desc _ _ ew)
  obtain ⟨t, ht⟩ := ha.exists_hom l m.hom hm
  refine ⟨t, ⟨Pair.Hom.ext ?_, Pair.Hom.ext ?_⟩, ?_⟩
  · rw [Pair.Hom.toRingHom_comp, ht, hm]
  · rw [Pair.Hom.toRingHom_comp, ht, hn]
  · rintro t' ⟨hl, hk⟩
    apply Pair.Hom.ext
    rw [ht]
    suffices comm : CommRingCat.ofHom t'.toRingHom = m from congrArg CommRingCat.Hom.hom comm
    apply h.hom_ext
    · rw [h.inl_desc, ← hl, Pair.Hom.toRingHom_comp, CommRingCat.ofHom_comp]
    · rw [h.inr_desc, ← hk, Pair.Hom.toRingHom_comp, CommRingCat.ofHom_comp]

private theorem extendChart {B C D : TateChart.{u}} [IsStronglyNoetherian B.R]
    {a : D.space ⟶ C.space} (ha : FiniteChart a) {i : C.space ⟶ B.space}
    (h : ExtendsAcross a i) :
    ∃ (F : TateChart.{u}) (r : F.space ⟶ B.space) (s : D.space ⟶ F.space),
      FiniteChart r ∧ IsPullback a s i r := by
  obtain ⟨E, _, r, s, hr, hr', h⟩ := h
  let := r.toAlgebra
  have : Module.Finite B.R E := hr
  have : Algebra.Etale B.R E := hr'
  let : TopologicalSpace E := moduleTopology B.R E
  have : IsModuleTopology B.R E := ⟨rfl⟩
  have : IsTopologicalRing E := IsModuleTopology.isTopologicalRing B.R _
  have : IsHuberRing E := IsHuberRing.of_isModuleTopology (A := B.R)
  let P := B.pair.finiteAlgebra E
  let φ := Pair.finiteAlgebra.algebraHom B.pair E
  have hφ := Pair.finiteAlgebra.isFiniteEtale_algebraHom B.pair E
  have : IsTateRing E := IsTateRing.of_continuous (φ := φ.toRingHom) φ.continuous_toRingHom
  have : Module.FinitePresentation B.R E := .of_finite_of_finitePresentation B.R E
  have : Module.Projective B.R E := Module.Flat.projective_of_finitePresentation
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := isNaturallyComplete_iff.mp (IsNaturallyComplete.of_projective (A := B.R) (M := E))
  have hB : IsStablySheafyRing.{u,u} B.R := isStablySheafyRing_of_isStronglyNoetherian
  have hE := hB.of_isTopologicallyFiniteType
    hφ.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom
  have hP := hE.isSheafyRing.isSheafyForEveryPresentation P.isRingOfIntegralElements
  let F : TateChart.{u} := { R := E, pair := P, sheaf := hP }
  let α := ofPairHomEquiv C.sheaf D.sheaf a
  let β := ofPairHomEquiv B.sheaf C.sheaf i
  have hφr : φ.toRingHom = r := Pair.finiteAlgebra.algebraHom_toRingHom B.pair E
  have hs : s.comp φ.toRingHom = (α.comp β).toRingHom := by
    rw [Pair.Hom.toRingHom_comp, hφr]
    exact congrArg CommRingCat.Hom.hom h.w.symm
  obtain ⟨ψ, hψ⟩ := hφ.exists_hom (α.comp β) s hs
  refine ⟨F, comapOfPair B.sheaf hP φ, comapOfPair hP D.sheaf ψ, ?_, ?_⟩
  · erw [FiniteChart, ofPairHomEquiv_comapOfPair B.sheaf hP φ]
    exact hφ
  · have hp := pushoutPair (B := B) (C := C) (D := D) β α ha φ ψ (by rw [hφr, hψ]; exact h)
    have hs' := isPullback_ofPair_of_isCompletedPushout B.sheaf C.sheaf hP D.sheaf hp
    erw [comapOfPair_ofPairHomEquiv C.sheaf D.sheaf a,
      comapOfPair_ofPairHomEquiv B.sheaf C.sheaf i] at hs'
    exact hs'

/-- Composition through an open subdomain when the first finite étale algebra
extends across that open. No compatibility of completed tensor presentations
is assumed. -/
public theorem etale_middle_of_extension {A B C D : TateChart.{u}} [IsStronglyNoetherian B.R]
    {a : D.space ⟶ C.space} {b : B.space ⟶ A.space} {i : C.space ⟶ B.space}
    (ha : FiniteChart a) (hi : IsOpenImmersion i.hom) (hb : FiniteChart b)
    (h : ExtendsAcross a i) : IsEtaleLocalDescription (a ≫ i ≫ b) := by
  obtain ⟨F, r, s, hF, hp⟩ := extendChart ha h
  have := isOpenImmersion_snd_of_isPullback hp
  rw [← Category.assoc, hp.w, Category.assoc]
  exact (IsEtaleLocalDescription.of_isFiniteEtale (hF.comp hb).geom).isOpenImmersion_comp s

/-- Local algebraic approximation at a prime of the middle open. After inverting
one element outside the prime and passing to a complete Tate algebra, the given
finite étale algebra should come from a finite algebra over the preceding chart.
The latter need only be étale after inverting an element of the original base
away from the given prime. All the squares here are ordinary ring pushouts. -/
@[expose] public def SpreadsAt {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [TopologicalSpace C] (b : A →+* B) (i : B →+* C) (a : C →+* D)
    (P : Ideal C) : Prop :=
  ∃ t : C, t ∉ P ∧ ∀ (L : Type u) [CommRing L] [UniformSpace L] [IsUniformAddGroup L]
    [IsTopologicalRing L] [CompleteSpace L] [T2Space L] [IsTateRing L]
    [IsStronglyNoetherian L] (w : C →+* L), Continuous w → IsUnit (w t) →
    ∀ (M : Type u) [CommRing M] (l : L →+* M) (m : D →+* M),
    IsPushout (CommRingCat.ofHom w) (CommRingCat.ofHom a)
      (CommRingCat.ofHom l) (CommRingCat.ofHom m) →
    ∃ (s : A) (E : Type u) (_ : CommRing E) (e : B →+* E) (k : E →+* M),
      i (b s) ∉ P ∧ e.Finite ∧
      IsPushout (CommRingCat.ofHom (w.comp i)) (CommRingCat.ofHom e)
        (CommRingCat.ofHom l) (CommRingCat.ofHom k) ∧
      ∀ (R : Type u) [CommRing R] (v : B →+* R), IsUnit (v (b s)) →
      ∃ (F : Type u) (_ : CommRing F) (r : R →+* F) (f : E →+* F),
        r.Finite ∧ r.Etale ∧ IsPushout (CommRingCat.ofHom v) (CommRingCat.ofHom e)
          (CommRingCat.ofHom r) (CommRingCat.ofHom f)

private theorem ringMap_comp {A B C : TateChart.{u}} (f : C.space ⟶ B.space)
    (g : B.space ⟶ A.space) : ringMap (f ≫ g) = (ringMap f).comp (ringMap g) := by
  simp only [ringMap]
  erw [ofPairHomEquiv_comp A.sheaf B.sheaf C.sheaf f g, Pair.Hom.toRingHom_comp]

private theorem invert {A : TateChart.{u}} [IsStronglyNoetherian A.R] (x : A.space.obj)
    {t : A.R} (ht : t ∉ (ofPairHomeomorph A.pair A.sheaf x).val.supp) :
    ∃ (U : TateChart.{u}) (w : U.space ⟶ A.space), IsStronglyNoetherian U.R ∧
      IsOpenImmersion w.hom ∧ x ∈ Set.range w.hom.base ∧ IsUnit (ringMap w t) := by
  have ho := (isOpen_setOf_notMem_supp A.pair.plus t).preimage
    (ofPairHomeomorph A.pair A.sheaf).continuous
  obtain ⟨U, w, hU, hw, _, hx, hr⟩ := rational x ho ht
  refine ⟨U, w, hU, hw, hx, ?_⟩
  apply (isUnit_iff_forall_mem_spa_notMem_supp U.pair.plus U.pair.isRingOfIntegralElements _).mpr
  intro v hv
  obtain ⟨y, hy⟩ := (ofPairHomeomorph U.pair U.sheaf).surjective ⟨v, hv⟩
  intro hm
  erw [← show (ofPairHomeomorph U.pair U.sheaf y).val = v from congrArg Subtype.val hy,
    ringMap, support w] at hm
  exact hr ⟨y, rfl⟩ hm

private theorem pushout_refine {B C E L M N R F : CommRingCat.{u}}
    {i : B ⟶ L} {e : B ⟶ E} {l : L ⟶ M} {k : E ⟶ M}
    {w : L ⟶ C} {a : C ⟶ N} {q : M ⟶ N}
    {v : B ⟶ R} {r : R ⟶ F} {f : E ⟶ F} {j : R ⟶ C}
    (h : IsPushout i e l k) (hw : IsPushout w l a q) (hv : IsPushout v e r f)
    (he : v ≫ j = i ≫ w) : ∃ d : F ⟶ N, IsPushout j r a d := by
  have hp := h.paste_horiz hw
  rw [← he] at hp
  have hc : v ≫ j ≫ a = e ≫ k ≫ q := by rw [← Category.assoc, hp.w]
  refine ⟨hv.desc _ _ hc, IsPushout.of_left ?_ (hv.inl_desc _ _ hc).symm hv⟩
  rw [hv.inr_desc]
  exact hp

private theorem shrinkBase {A B L : TateChart.{u}} [IsStronglyNoetherian A.R]
    [IsStronglyNoetherian L.R] {b : B.space ⟶ A.space} (hb : FiniteChart b)
    (i : L.space ⟶ B.space) [IsOpenImmersion i.hom] (x : L.space.obj) {s : A.R}
    (hs : ringMap i (ringMap b s) ∉ (ofPairHomeomorph L.pair L.sheaf x).val.supp) :
    ∃ (U R T : TateChart.{u}) (u : U.space ⟶ A.space) (v : R.space ⟶ B.space)
      (w : T.space ⟶ L.space) (c : R.space ⟶ U.space) (j : T.space ⟶ R.space),
      IsStronglyNoetherian R.R ∧ IsStronglyNoetherian T.R ∧ IsOpenImmersion u.hom ∧
      IsOpenImmersion w.hom ∧ x ∈ Set.range w.hom.base ∧ FiniteChart c ∧
      IsOpenImmersion j.hom ∧ IsUnit (ringMap v (ringMap b s)) ∧
      j ≫ v = w ≫ i ∧ v ≫ b = c ≫ u := by
  have hs' : s ∉ (ofPairHomeomorph A.pair A.sheaf ((i ≫ b).hom.base x)).val.supp := by
    rw [comp_hom_base_apply, ← support b, ← support i]
    exact hs
  obtain ⟨U, u, hU, hu, hx, hsu⟩ := invert _ hs'
  obtain ⟨R, c, v, h, hc, _⟩ := tensor u b isStablySheafyRing_of_isStronglyNoetherian hb
  have hR := hc.tft.isStronglyNoetherian
  have hv := isOpenImmersion_snd_of_isPullback h
  have ho := u.hom.isOpenEmbedding.isOpen_range.preimage
    (show Continuous (i ≫ b).hom.base from (i ≫ b).hom.base.hom.continuous)
  obtain ⟨T, w, hT, hw, _, hxw, hr⟩ := rational x ho hx
  have hwu : Set.range (w ≫ i ≫ b).hom.base ⊆ Set.range u.hom.base := by
    rintro _ ⟨z, rfl⟩
    rw [comp_hom_base_apply]
    exact hr ⟨z, rfl⟩
  let d := liftOfIsOpenImmersion u _ hwu
  have hd : d ≫ u = (w ≫ i) ≫ b := by rw [Category.assoc, liftOfIsOpenImmersion_fac]
  let j := h.lift _ _ hd
  have hj : j ≫ v = w ≫ i := h.lift_snd _ _ _
  refine ⟨U, R, T, u, v, w, c, j, hR, hT, hu, hw, hxw, hc, cancelOpen j v ?_, ?_, hj, h.w.symm⟩
  · rw [hj]
    infer_instance
  · have e := congrArg (fun k : R.space ⟶ A.space ↦ ringMap k s) h.w
    simp only [ringMap_comp, RingHom.comp_apply] at e
    rw [← e]
    exact hsu.map (ringMap c)

private theorem middleAfterShrink {A B L M : TateChart.{u}} [IsStronglyNoetherian A.R]
    [IsStronglyNoetherian L.R] {b : B.space ⟶ A.space} (hb : FiniteChart b)
    (i : L.space ⟶ B.space) [IsOpenImmersion i.hom] {l : M.space ⟶ L.space}
    (hl : FiniteChart l) (x : M.space.obj) {s : A.R}
    (hs : ringMap i (ringMap b s) ∉ (ofPairHomeomorph L.pair L.sheaf (l.hom.base x)).val.supp)
    {E : Type u} [CommRing E] {e : B.R →+* E} {k : E →+* M.R}
    (he : IsPushout (CommRingCat.ofHom (ringMap i)) (CommRingCat.ofHom e)
      (CommRingCat.ofHom (ringMap l)) (CommRingCat.ofHom k))
    (het : ∀ (R : Type u) [CommRing R] (v : B.R →+* R), IsUnit (v (ringMap b s)) →
      ∃ (F : Type u) (_ : CommRing F) (r : R →+* F) (f : E →+* F),
        r.Finite ∧ r.Etale ∧ IsPushout (CommRingCat.ofHom v) (CommRingCat.ofHom e)
          (CommRingCat.ofHom r) (CommRingCat.ofHom f)) :
    ∃ (N : AdicSpace.{u}) (q : N ⟶ M.space), IsOpenImmersion q.hom ∧
      x ∈ Set.range q.hom.base ∧ IsEtaleLocalDescription (q ≫ l ≫ i ≫ b) := by
  obtain ⟨U, R, T, u, v, w, c, j, hR, hT, hu, hw, ⟨z, hz⟩, hc, hj, hvs, ej, ev⟩ :=
    shrinkBase hb i _ hs
  obtain ⟨N, p, q, h, hp, lift, hq⟩ :=
    tensor w l isStablySheafyRing_of_isStronglyNoetherian hl
  obtain ⟨y, _, hy⟩ := lift z x hz
  refine ⟨N.space, q, isOpenImmersion_snd_of_isPullback h, ⟨y, hy⟩, ?_⟩
  obtain ⟨F, _, r, f, hr, hr', hf⟩ := het R.R (ringMap v) hvs
  have eq := congrArg (fun t : T.space ⟶ B.space ↦ CommRingCat.ofHom (ringMap t)) ej
  simp only [ringMap_comp, CommRingCat.ofHom_comp] at eq
  obtain ⟨d, hd⟩ := pushout_refine he hq hf eq
  have hext : ExtendsAcross p j := ⟨F, inferInstance, r, d.hom, hr, hr', hd⟩
  have hmid := etale_middle_of_extension hp hj hc hext
  rw [← Category.assoc q, ← h.w, Category.assoc, ← Category.assoc w, ← ej, Category.assoc, ev,
    ← Category.assoc j, ← Category.assoc p]
  exact hmid.comp_isOpenImmersion u hb.geom.isAnalytic_target

/-- Local extension of the finite algebra suffices. Both the new base and the
middle open are shrunk in this proof. The original middle open need not contain
the full inverse image of any base neighbourhood. -/
public theorem etale_middle_of_spreadsAt {A B C D : TateChart.{u}}
    [IsStronglyNoetherian A.R] [IsStronglyNoetherian C.R]
    {a : D.space ⟶ C.space} {b : B.space ⟶ A.space} {i : C.space ⟶ B.space}
    (ha : FiniteChart a) (hi : IsOpenImmersion i.hom) (hb : FiniteChart b)
    (h : ∀ P : Ideal C.R, P.IsPrime → SpreadsAt (ringMap b) (ringMap i) (ringMap a) P) :
    IsEtaleLocalDescription (a ≫ i ≫ b) := by
  apply etaleLocal hb.geom.isAnalytic_target
  intro x
  obtain ⟨t, ht, H⟩ := h (ofPairHomeomorph C.pair C.sheaf (a.hom.base x)).val.supp inferInstance
  obtain ⟨L, w, hL, hw, ⟨z, hz⟩, hwt⟩ := invert _ ht
  obtain ⟨M, l, m, hm, hl, lift, hp⟩ :=
    tensor w a isStablySheafyRing_of_isStronglyNoetherian ha
  obtain ⟨y, hy, ey⟩ := lift z x hz
  have := isOpenImmersion_snd_of_isPullback hm
  obtain ⟨s, E, _, e, k, hs, _, he, het⟩ := H L.R (ringMap w)
    (ofPairHomEquiv C.sheaf L.sheaf w).continuous_toRingHom hwt M.R (ringMap l) (ringMap m) hp
  have hs' : ringMap (w ≫ i) (ringMap b s) ∉
      (ofPairHomeomorph L.pair L.sheaf (l.hom.base y)).val.supp := by
    erw [ringMap_comp, RingHom.comp_apply, support w, hy, hz]
    exact hs
  rw [← ringMap_comp] at he
  obtain ⟨N, q, hq, ⟨n, hn⟩, he'⟩ := middleAfterShrink hb (w ≫ i) hl y hs' he het
  refine ⟨N, q ≫ m, inferInstance, ⟨n, by rw [comp_hom_base_apply, hn, ey]⟩, ?_⟩
  rw [Category.assoc, ← Category.assoc m, ← hm.w, Category.assoc, ← Category.assoc w]
  exact he'

/-- The remaining input to composition can be stated on rings, with no adic
space morphisms or plus rings. The dense map in this criterion is obtained by
completing a rational localization of the middle chart. -/
public theorem etale_comp_of_spreading
    (spread : ∀ (A B C D : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing D]
      [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A]
      [IsTateRing A] [IsStronglyNoetherian A]
      [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T2Space B]
      [IsTateRing B] [IsStronglyNoetherian B]
      [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [CompleteSpace C] [T2Space C]
      [IsTateRing C] [IsStronglyNoetherian C]
      (b : A →+* B) (i : B →+* C) (a : C →+* D),
      b.Finite → b.Etale → Continuous b → Continuous i → a.Finite → a.Etale →
      (∃ (s : B) (e : Localization.Away s →+* C), DenseRange e ∧
        e.comp (algebraMap B (Localization.Away s)) = i) →
      ∀ P : Ideal C, P.IsPrime → SpreadsAt b i a P)
    {f : X ⟶ Y} {g : Y ⟶ S} (hS : S.IsLocallyNoetherianAnalytic)
    (hf : IsEtaleLocalDescription f) (hg : IsEtaleLocalDescription g) :
    IsEtaleLocalDescription (f ≫ g) := by
  refine etale_comp_of_middle ?_ hS hf hg
  intro A B C D a i b hA hB hC _ ha hi hd hb
  apply etale_middle_of_spreadsAt ha hi hb
  exact spread A.R B.R C.R D.R (ringMap b) (ringMap i) (ringMap a)
    (Pair.Hom.IsFiniteEtale.finite hb) (Pair.Hom.IsFiniteEtale.etale hb)
    (ofPairHomEquiv A.sheaf B.sheaf b).continuous_toRingHom
    (ofPairHomEquiv B.sheaf C.sheaf i).continuous_toRingHom
    (Pair.Hom.IsFiniteEtale.finite ha) (Pair.Hom.IsFiniteEtale.etale ha) hd

end Extension

/-- A locally finite type space over a locally noetherian analytic base
is again locally noetherian analytic. -/
public theorem analytic_source {f : X ⟶ S} (hS : S.IsLocallyNoetherianAnalytic)
    (hf : LocallyOfFiniteType f) : X.IsLocallyNoetherianAnalytic := by
  refine isLocallyNoetherianAnalytic_iff.mpr
    ⟨hS.isLocallyNoetherian.of_locallyOfFiniteType hf, ?_⟩
  rw [isAnalytic_iff_analyticPoints_eq_univ, Set.eq_univ_iff_forall]
  exact fun x ↦ PreAdicSpace.preimage_analyticPoints_subset f.hom
    (hS.isAnalytic.mem_analyticPoints (f.hom.base x))

/-- Existence of the ambient pullback needed for change of base. -/
public theorem hasPullback_etale (f : X ⟶ S) {g : Y ⟶ S} (hX : X.IsLocallyNoetherianAnalytic)
    (hg : IsEtaleLocalDescription g) : HasPullback f g :=
  hasPullback_of_locallyOfFiniteType_right (.of_isAnalytic f hg.isAnalytic_target)
    hg.locallyOfFiniteType hX.isLocallyStablySheafy

end

end Masullo.Foundations.PrismaticSite.AnalyticSite
