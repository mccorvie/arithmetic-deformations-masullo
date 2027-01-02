module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Sheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry

/-!
# Laurent cuts and their intersections with strongly Noetherian charts

Paper: Complete I.3.5.3.1, pp. 102–103.
Rational localization preserves sheafiness. Over a strongly Noetherian
chart each localization is again strongly Noetherian. This lets us track
intersections with such charts throughout a sequence of Laurent cuts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial

open TauCeti.Huber Filter Topology

open CategoryTheory TopologicalSpace TauCeti TauCeti.AdicSpace TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)
open PairOfDefinition AnalyticSite
open scoped Classical

section

variable {A B C : TateChart.{0}}

/-- Points of a Laurent domain in the underlying adic space. -/
@[expose] def domain (A : TateChart.{0}) (a : A.R) (b : Bool) : Set A.space.obj :=
  ofPairHomeomorph A.pair A.sheaf ⁻¹' (laurentCoverOpen A.pair.plus a b : Set _)

private theorem cut (A : TateChart.{0}) (a : A.R) (b : Bool) :
    ∃ (B : TateChart.{0}) (k : B.space ⟶ A.space),
      IsOpenImmersion k.hom ∧ Set.range k.hom.base = domain A a b ∧
      Piece {b} a (ringMap k) := by
  obtain ⟨P, hP, _⟩ := A.sheaf.exists_compatible_isSheaf
  let T := cond b ({a, 1} : Finset A.R) {1}
  let s := cond b (1 : A.R) a
  have ht : 1 ∈ T := by cases b <;> simp [T]
  have hop : IsOpen (Ideal.span (T : Set A.R) : Set A.R) :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ht) ▸ isOpen_univ
  let L := Localization.Away s
  have hd := P.hasDenominatorPower_of_isOpen_span T s L hop
  let _ := P.locUniformSpace T s L hd
  have := P.isUniformAddGroup_locUniformSpace T s L hd
  have := P.isTopologicalRing_locUniformSpace T s L hd
  have := P.isHuberRing_completion_locTopology T s L hd
  let φ := P.toCompletionLocHom A.pair hP T s L hd
  have : IsTateRing (UniformSpace.Completion L) :=
    IsTateRing.of_continuous (φ := φ.toRingHom) φ.continuous_toRingHom
  have hB := isSheafyForEveryPresentation_rationalLocalizationPair P A.pair hP T s L hd hop A.sheaf
  let B : TateChart.{0} := {
    R := UniformSpace.Completion L
    pair := P.rationalLocalizationPair A.pair hP T s L hd, sheaf := hB }
  let k := comapOfPair A.sheaf hB φ
  refine ⟨B, k, isOpenImmersion_comapOfPair_toCompletionLocHom P A.pair hP T s L hd hop
    A.sheaf hB, range_comapOfPair_toCompletionLocHom P A.pair hP T s L hd A.sheaf hB, ?_⟩
  simp only [ringMap]
  erw [ofPairHomEquiv_comapOfPair A.sheaf hB φ, toRingHom_toCompletionLocHom]
  refine pieceLoc P T s L hd ?_
  intro E _ _ _ _ _ _ _ l
  cases b
  · exact fitsOuter a l
  · exact fitsInner a l

private theorem preimage (m : B.space ⟶ A.space) (a : A.R) (b : Bool) :
    m.hom.base ⁻¹' domain A a b = domain B (ringMap m a) b := by
  let φ := ofPairHomEquiv A.sheaf B.sheaf m
  have eq := comapOfPair_base_preimage_spaBasicOpen A.sheaf B.sheaf φ
    (cond b ({a, 1} : Finset A.R) {1}) (cond b 1 a)
  erw [comapOfPair_ofPairHomEquiv A.sheaf B.sheaf m] at eq
  cases b <;> simp only [Bool.cond_true, Bool.cond_false, Finset.image_insert,
    Finset.image_singleton, map_one] at eq <;> exact eq

theorem mapComp (f : C.space ⟶ B.space) (g : B.space ⟶ A.space) :
    ringMap (f ≫ g) = (ringMap f).comp (ringMap g) := by
  simp only [ringMap]
  erw [ofPairHomEquiv_comp A.sheaf B.sheaf C.sheaf f g, Pair.Hom.toRingHom_comp]

theorem mapId (A : TateChart.{0}) : ringMap (𝟙 A.space) = RingHom.id A.R := by
  simp only [ringMap]
  erw [ofPairHomEquiv_id A.pair A.sheaf, Pair.Hom.toRingHom_id]

private theorem strongIso (e : B.space ≅ A.space) (h : IsStronglyNoetherian A.R) :
    IsStronglyNoetherian B.R := by
  let r : A.R ≃+* B.R := RingEquiv.ofRingHom (ringMap e.hom) (ringMap e.inv)
    (by rw [← mapComp, e.hom_inv_id, mapId]) (by rw [← mapComp, e.inv_hom_id, mapId])
  exact (isStronglyNoetherian_congr r
    (ofPairHomEquiv A.sheaf B.sheaf e.hom).continuous_toRingHom
    (ofPairHomEquiv B.sheaf A.sheaf e.inv).continuous_toRingHom).mp h

/-- An open immersion whose intersections with strong affinoid charts are
themselves strong affinoid charts. This is preserved under successive Laurent cuts. -/
@[expose] def Controlled (h : B.space ⟶ A.space) : Prop :=
  IsOpenImmersion h.hom ∧ ∀ (T : TateChart.{0}) (l : T.space ⟶ A.space),
    IsStronglyNoetherian T.R → IsOpenImmersion l.hom →
    ∃ (D : TateChart.{0}) (g : D.space ⟶ A.space), IsStronglyNoetherian D.R ∧
      IsOpenImmersion g.hom ∧ Set.range g.hom.base = Set.range h.hom.base ∩ Set.range l.hom.base

theorem controlledId (A : TateChart.{0}) : Controlled (𝟙 A.space) := by
  refine ⟨inferInstance, fun T l hn hl => ⟨T, l, hn, hl, ?_⟩⟩
  symm
  exact Set.inter_eq_self_of_subset_right (fun x _ => ⟨x, rfl⟩)

theorem Controlled.strong {h : B.space ⟶ A.space} (hc : Controlled h)
    {T : TateChart.{0}} (l : T.space ⟶ A.space) (hn : IsStronglyNoetherian T.R)
    (hl : IsOpenImmersion l.hom) (hs : Set.range h.hom.base ⊆ Set.range l.hom.base) :
    IsStronglyNoetherian B.R := by
  obtain ⟨D, g, hD, hg, he⟩ := hc.2 T l hn hl
  have := hc.1
  rw [Set.inter_eq_self_of_subset_left hs] at he
  exact strongIso (ObjectProperty.isoMk PreAdicSpace.isAdic
    (IsOpenImmersion.isoOfRangeEq h.hom g.hom he.symm)) hD

private theorem ranges {X Y Z W V : Type} {h : Y → X} {k : Z → Y} {g : W → X}
    {m : W → Y} {e : V → W} {U : Set X}
    (hi : Function.Injective h) (hg : Set.range g = Set.range h ∩ U)
    (hm : ∀ w, h (m w) = g w) (he : Set.range e = m ⁻¹' Set.range k) :
    Set.range (g ∘ e) = Set.range (h ∘ k) ∩ U := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have hx := hg.le (Set.mem_range_self (f := g) (e v))
    obtain ⟨z, hz⟩ := he.le (Set.mem_range_self (f := e) v)
    exact ⟨⟨z, (congrArg h hz).trans (hm _)⟩, hx.2⟩
  · rintro ⟨⟨z, rfl⟩, hx⟩
    obtain ⟨w, hw⟩ := hg.ge ⟨⟨k z, rfl⟩, hx⟩
    obtain ⟨v, hv⟩ := he.ge (show m w ∈ Set.range k from ⟨z, hi ((hm w).trans hw).symm⟩)
    exact ⟨v, (congrArg g hv).trans hw⟩

private theorem controlledCut {h : B.space ⟶ A.space} (hc : Controlled h)
    {a : B.R} {b : Bool} (k : C.space ⟶ B.space) (hk : IsOpenImmersion k.hom)
    (he : Set.range k.hom.base = domain B a b) : Controlled (k ≫ h) := by
  have := hc.1
  refine ⟨inferInstance, fun T l hn hl => ?_⟩
  obtain ⟨D, g, hD, hg, eq⟩ := hc.2 T l hn hl
  have sub : Set.range g.hom.base ⊆ Set.range h.hom.base := eq.le.trans Set.inter_subset_left
  let m : D.space ⟶ B.space := ObjectProperty.homMk (IsOpenImmersion.lift h.hom g.hom sub)
  have hm (w : D.space.obj) : h.hom.base (m.hom.base w) = g.hom.base w :=
    congrArg (fun f => f.base w) (IsOpenImmersion.lift_fac h.hom g.hom sub)
  obtain ⟨E, e, ho, hr, hp⟩ := cut D (ringMap m a) b
  have ep : Set.range e.hom.base = m.hom.base ⁻¹' Set.range k.hom.base := by
    rw [he, preimage, hr]
  exact ⟨E, e ≫ g, hp.strong, inferInstance, ranges (h := h.hom.base) (k := k.hom.base)
    (g := g.hom.base) (m := m.hom.base) (e := e.hom.base)
    h.hom.isOpenEmbedding.injective eq hm ep⟩

/-- Failure of strong Noetherianness persists on some side of each Laurent cut. -/
theorem Controlled.shrink {h : B.space ⟶ A.space} (hc : Controlled h)
    (hn : ¬ IsStronglyNoetherian B.R) (a : B.R) :
    ∃ (b : Bool) (C : TateChart.{0}) (k : C.space ⟶ B.space),
      Controlled (k ≫ h) ∧ ¬ IsStronglyNoetherian C.R ∧
      Set.range k.hom.base = domain B a b ∧ Piece {b} a (ringMap k) := by
  by_contra no
  apply hn
  refine strongOfSides B.sheaf a ?_
  intro b E _ _ _ _ _ _ _ i hi
  obtain ⟨C, k, hk, he, hp⟩ := cut B a b
  have hC : IsStronglyNoetherian C.R := by
    by_contra hC
    exact no ⟨b, C, k, controlledCut hc k hk he, hC, he, hp⟩
  obtain ⟨r, hr, hi, _⟩ := hp.compare hi
  exact (isStronglyNoetherian_congr r hr hi).mp hC

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial
