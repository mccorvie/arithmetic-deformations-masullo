module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification
import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Centres_Imports

/-!
# Specialization on a model cover

Paper: Complete, I.3.5.3.1, p. 102 and BMS §§8–9. On each affinoid test
in a unit ball the integral functions give a map from Spec of the plus
ring into the model. On overlaps these maps agree on points by separatedness
and density. No reducedness of the model or of the tests is needed.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits TauCeti TopologicalSpace
open Analytification PreAdicSpace Huber ValuationSpectrum
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

section

open AlgebraicGeometry

private theorem agreeOnPoints {X Y Z W : Scheme.{0}} {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (ι : W ⟶ X) [IsDominant ι] (hU : ι ≫ f = ι ≫ g) (x : X) : f x = g x := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let U' : Over Z := Over.mk (ι ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g
  let ι' : U' ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := ‹_›
  have : IsDominant (equalizer.ι f' g').left := by
    apply +allowSynthFailures IsDominant.of_comp (equalizer.lift ι' ?_).left
    · rwa [← Over.comp_left, equalizer.lift_ι]
    · ext1; exact hU
  have hs := surjective_of_isDominant_of_isClosed_range (equalizer.ι f' g').left
    (Scheme.Hom.isClosedEmbedding _).isClosed_range
  obtain ⟨y, rfl⟩ := hs.1 x
  exact congrArg (fun m : equalizer f' g' ⟶ Y' => m.left y) (equalizer.condition f' g')

end

namespace Specialization

variable {B C : Test}

section

private def prime {R : Type} [CommRing R] [TopologicalSpace R] {S : Subring R}
    (x : spa S) : PrimeSpectrum S :=
  ⟨Valuation.centerIdeal S x.val.valuation
    (fun a => valuation_le_one_of_mem_spa x.property a.property), Valuation.isPrime_centerIdeal _⟩

private theorem mem_prime {R : Type} [CommRing R] [TopologicalSpace R] {S : Subring R}
    (x : spa S) (a : S) : a ∈ (prime x).asIdeal ↔ x.val.valuation a < 1 :=
  Valuation.mem_centerIdeal

private theorem continuous_prime {R : Type} [CommRing R] [TopologicalSpace R] (S : Subring R) :
    Continuous (prime (S := S)) := by
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr ?_
  rintro _ ⟨a, rfl⟩
  have h : prime ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum S)) =
      {x : spa S | x.val.valuation a = 1} := by
    ext x
    rw [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, mem_prime, not_lt,
      Set.mem_ofPred_eq]
    exact ⟨fun h => le_antisymm (valuation_le_one_of_mem_spa x.property a.property) h,
      fun h => h.ge⟩
  rw [h, ← val_preimage_rationalSubset_singleton_one]
  exact isOpen_val_preimage_rationalSubset S {1} a

end

/-- The prime of elements having value strictly less than one. -/
def centre (B : Test) (x : B.space.obj) : PrimeSpectrum B.pair.plus := prime (B.valuations x)

theorem mem_centre (x : B.space.obj) (r : B.pair.plus) :
    r ∈ (centre B x).asIdeal ↔ (B.valuations x).val.valuation r < 1 :=
  mem_prime _ _

theorem continuous_centre (B : Test) : Continuous (centre B) :=
  (continuous_prime _).comp B.valuations.continuous

/-- Restriction to the plus rings of test affinoids. -/
def pullPlus (u : B.space.obj ⟶ C.space.obj) : C.pair.plus →+* B.pair.plus :=
  let a := Test.pull (ObjectProperty.homMk u : B.space ⟶ C.space)
  a.toRingHom.restrict _ _ fun _ => a.map_mem_plus _

theorem centre_pull (u : B.space.obj ⟶ C.space.obj) (x : B.space.obj) :
    sp (pullPlus u) (centre B x) = centre C (u.base x) := by
  let f : B.space ⟶ C.space := ObjectProperty.homMk u
  apply PrimeSpectrum.ext
  ext a
  change pullPlus u a ∈ (centre B x).asIdeal ↔ a ∈ (centre C (f.hom.base x)).asIdeal
  rw [mem_centre, mem_centre, Test.valuations_apply, Pair.Hom.spaComap_val]
  simp only [← not_le]
  conv_rhs =>
    arg 1
    rw [← map_one (comap (Test.pull f).toRingHom (B.valuations x).val).valuation,
      valuation_le_iff, comap_vle, map_one, ← valuation_le_iff, map_one]
  rfl

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])}


section

private theorem plus_ext {a b : Spec (CommRingCat.of B.pair.plus) ⟶ Y}
    [AlgebraicGeometry.IsSeparated p]
    (h : sp B.pair.plus.subtype ≫ a = sp B.pair.plus.subtype ≫ b)
    (x : PrimeSpectrum B.pair.plus) : a x = b x := by
  have : AlgebraicGeometry.IsDominant (sp B.pair.plus.subtype) := by
    rw [AlgebraicGeometry.isDominant_iff]
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical B.pair.plus.subtype).mpr
    intro t ht
    have : t = 0 := Subtype.ext ht
    rw [this]
    exact zero_mem _
  refine agreeOnPoints p ?_ (sp B.pair.plus.subtype) h x
  obtain ⟨u, hu⟩ := AlgebraicGeometry.Spec.map_surjective (a ≫ p)
  obtain ⟨v, hv⟩ := AlgebraicGeometry.Spec.map_surjective (b ≫ p)
  have e := congrArg (fun t => t ≫ p) h
  rw [Category.assoc, Category.assoc, ← hu, ← hv] at e
  rw [← hu, ← hv]
  apply congrArg AlgebraicGeometry.Spec.map
  change sp B.pair.plus.subtype ≫ sp u.hom = sp B.pair.plus.subtype ≫ sp v.hom at e
  rw [← sp_comp, ← sp_comp] at e
  exact CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext (DFunLike.congr_fun (sp_inj e) r))

end

variable (U : ModelOpen p)

local notation "ball" U:max => Window.patch (ModelOpen.window U Side.formal)

/-- Lift the scheme map on a bounded chart to Spec of the plus ring. -/
def integral (u : B.space.obj ⟶ (ball U).X) : Spec (CommRingCat.of B.pair.plus) ⟶ Y := by
  let f : B.space ⟶ (U.domain .formal).space := ObjectProperty.homMk u
  let a := (U.domain .formal).fn f
  have h : ∀ t, a (algebraMap U.R U.A t) ∈ B.pair.plus :=
    (U.M.bounded_iff ((U.domain .formal).over f)).mp ((U.domain .formal).bound f)
  exact sp ((a.comp (algebraMap U.R U.A)).codRestrict B.pair.plus h) ≫ U.j

theorem integral_generic (u : B.space.obj ⟶ (ball U).X) :
    sp B.pair.plus.subtype ≫ integral U u = (ball U).alg u := by
  unfold integral
  rw [← Category.assoc, ← sp_comp]
  change sp (((U.domain .formal).fn (ObjectProperty.homMk u : B.space ⟶ _)).comp
    (algebraMap U.R U.A)) ≫ U.j = _
  rw [sp_comp, Category.assoc]
  rfl

/-- The centre commutes with refinement of a test in a model chart. -/
theorem integral_pull [AlgebraicGeometry.IsSeparated p]
    (u : B.space.obj ⟶ (ball U).X) (v : C.space.obj ⟶ B.space.obj) (x : C.space.obj) :
    integral U u (centre B (v.base x)) = integral U (v ≫ u) (centre C x) := by
  rw [← centre_pull]
  apply plus_ext (p := p) (a := sp (pullPlus v) ≫ integral U u)
  rw [← Category.assoc, ← sp_comp, integral_generic, Patch.res]
  let t := Test.pull (ObjectProperty.homMk v : C.space ⟶ B.space)
  change sp (t.toRingHom.comp B.pair.plus.subtype) ≫ integral U u = _
  rw [sp_comp, Category.assoc, integral_generic]
  rfl

/-- All topologically nilpotent base scalars vanish at the centre. -/
theorem integral_special (u : B.space.obj ⟶ (ball U).X) (x : B.space.obj)
    (a : 𝒪[K]) (ha : IsTopologicallyNilpotent (a : K)) :
    a ∈ (p (integral U u (centre B x))).asIdeal := by
  obtain ⟨c, hc⟩ := (U.window .formal).base_map u
  let k : 𝒪[K] →+* B.pair.plus :=
    (c.toRingHom.comp (𝒪[K]).subtype).codRestrict B.pair.plus fun t =>
      c.map_mem_plus _ (by rw [base_plus]; exact t.property)
  have e : integral U u ≫ p = sp k := by
    obtain ⟨b, hb⟩ := AlgebraicGeometry.Spec.map_surjective (integral U u ≫ p)
    have h : sp B.pair.plus.subtype ≫ sp b.hom = sp B.pair.plus.subtype ≫ sp k := by
      rw [show sp b.hom = _ from hb, ← Category.assoc, integral_generic, hc, ← sp_comp]
      rfl
    rw [← sp_comp, ← sp_comp] at h
    rw [← hb]
    exact congrArg sp (show b.hom = k from RingHom.ext fun r =>
      Subtype.ext (DFunLike.congr_fun (sp_inj h) r))
  change a ∈ ((integral U u ≫ p) (centre B x)).asIdeal
  rw [e]
  apply (mem_centre x (k a)).mpr
  exact ((isContinuous_def _).mp ((mem_spa_iff _ _).mp (B.valuations x).property).1
    ).lt_one_of_isTopologicallyNilpotent (ha.map c.continuous_toRingHom)

variable (D : ModelCover p) (E : ModelCover q)

/-- The chart inclusion with the index type of the model cover. -/
@[expose] def inclusion (i : D.I) : (ball (D.U i)).X ⟶ D.rigid.obj :=
  (D.atlas .formal).incl i

instance inclusion_open (i : D.I) : IsOpenImmersion (inclusion D i) :=
  (D.atlas .formal).incl_open i

section

private theorem match_centre [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]
    (f : Y ⟶ Z) (m : D.rigid ⟶ E.rigid) (hm : (D.atlas .formal).Over (E.atlas .formal) f m)
    {i : D.I} {j : E.I} (a : B.space.obj ⟶ (ball (D.U i)).X)
    (b : C.space.obj ⟶ (ball (E.U j)).X) [IsOpenImmersion b]
    (x : B.space.obj) (y : C.space.obj)
    (e : (a ≫ inclusion D i ≫ m.hom).base x =
      (b ≫ inclusion E j).base y) :
    f (integral (D.U i) a (centre B x)) = integral (E.U j) b (centre C y) := by
  obtain ⟨T, u, v, _, ⟨z, hz⟩, he⟩ := Local.refineAt B.space.property
    (a ≫ inclusion D i ≫ m.hom) (b ≫ inclusion E j) (x := x) ⟨y, e.symm⟩
  have hy : v.base z = y := by
    apply (b ≫ inclusion E j).isOpenEmbedding.injective
    rw [← comp_base_apply, ← he, comp_base_apply, hz, e]
  have hn : (u ≫ a) ≫ inclusion D i ≫ m.hom = (v ≫ b) ≫ inclusion E j := by
    rw [Category.assoc, Category.assoc v, he]
  have hh := hm (i := i) (j := j) T.space.property (u ≫ a) (v ≫ b) hn
  obtain ⟨L, r, _, ⟨w, hw⟩, hr⟩ := hh z
  rw [← hz, ← hy, ← hw, integral_pull, integral_pull, integral_pull, integral_pull]
  apply plus_ext (p := q) (a := integral (D.U i) (r ≫ u ≫ a) ≫ f)
  rw [← Category.assoc, integral_generic, integral_generic]
  exact hr

end

/-- A centre computed in any open affinoid test of the atlas. -/
def Represents (x : D.rigid.obj) (y : Y) : Prop :=
  ∃ (i : D.I) (T : Test) (u : T.space.obj ⟶ (ball (D.U i)).X) (_ : IsOpenImmersion u)
    (z : T.space.obj), (u ≫ inclusion D i).base z = x ∧
    integral (D.U i) u (centre T z) = y

theorem exists_represents (x : D.rigid.obj) : ∃ y, Represents D x y := by
  obtain ⟨i, t, ht⟩ := (D.atlas .formal).cover x
  obtain ⟨B, a, ha, ⟨z, hz⟩, _⟩ :=
    Local.near ((D.atlas .formal).U i).adic isOpen_univ (Set.mem_univ t)
  have h : (a ≫ (D.atlas .formal).incl i).base z = x := by rw [comp_base_apply, hz, ht]
  exact ⟨_, i, B, a, ha, z, h, rfl⟩

/-- The specialization point in the algebraic model. -/
def point (x : D.rigid.obj) : Y := (exists_represents D x).choose

theorem point_chart [AlgebraicGeometry.IsSeparated p] (i : D.I)
    (u : B.space.obj ⟶ (ball (D.U i)).X) (z : B.space.obj) :
    point D ((u ≫ inclusion D i).base z) = integral (D.U i) u (centre B z) := by
  obtain ⟨j, T, v, hv, w, he, ht⟩ :=
    (exists_represents D ((u ≫ inclusion D i).base z)).choose_spec
  change _ = point D _ at ht
  rw [← ht]
  exact (match_centre D D (𝟙 Y) (𝟙 D.rigid) (D.atlas .formal).over_id u v z w
    (by rw [ObjectProperty.FullSubcategory.id_hom, Category.comp_id, he])).symm

theorem continuous_point [AlgebraicGeometry.IsSeparated p] : Continuous (point D) := by
  apply continuous_def.mpr
  intro S hS
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨i, B, u, hu, z, he, _⟩ := (exists_represents D x).choose_spec
  let v := u ≫ inclusion D i
  let T := (integral (D.U i) u ∘ centre B) ⁻¹' S
  have ho : IsOpen T :=
    hS.preimage ((integral (D.U i) u).continuous.comp (continuous_centre B))
  refine ⟨v.base '' T, ?_, v.isOpenEmbedding.isOpenMap _ ho, z, ?_, he⟩
  · rintro _ ⟨t, ht, rfl⟩
    change point D ((u ≫ _).base t) ∈ S
    rw [point_chart D i u t]
    exact ht
  · change integral _ _ _ ∈ S
    rw [← point_chart D i u z, he]
    exact hx

theorem point_special (x : D.rigid.obj) (a : 𝒪[K]) (ha : IsTopologicallyNilpotent (a : K)) :
    a ∈ (p (point D x)).asIdeal := by
  obtain ⟨i, B, u, _, z, _, ht⟩ := (exists_represents D x).choose_spec
  change _ = point D x at ht
  rw [← ht]
  exact integral_special _ _ _ _ ha

theorem point_natural [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsProper q]
    (f : Y ⟶ Z) (hf : f ≫ q = p) (x : D.rigid.obj) :
    f (point D x) = point E ((D.map E .formal f hf).hom.base x) := by
  obtain ⟨i, B, a, _, z, he, ht⟩ := (exists_represents D x).choose_spec
  obtain ⟨j, C, b, hb, w, he', ht'⟩ :=
    (exists_represents E ((D.map E .formal f hf).hom.base x)).choose_spec
  change _ = point D x at ht
  change _ = point E _ at ht'
  rw [← ht, ← ht']
  exact match_centre D E f (D.map E .formal f hf) (D.covered E .formal .formal f hf).over a b z w
    (by rw [← Category.assoc, comp_base_apply, he, he']; rfl)

end Specialization

end Masullo.Foundations.PrismaticSite.AOmega
