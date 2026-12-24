module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Affine
public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.AdicCompletion.Algebra
import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Model_Imports

/-!
# The affine integral model

Use the topology of the image of the completed model, even when the model
has torsion. A map taking the integral polynomial generators to the plus ring
carries the model into a bounded subring. This allows extension to its adic
completion without assuming that the whole target plus ring is bounded.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti Huber ValuationSpectrum CategoryTheory Topology Filter
open scoped NormedField Valued

open scoped Pointwise

variable {K R A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing R] [Algebra 𝒪[K] R] [CommRing A] [Algebra K A] [Algebra R A]

/-- An integral polynomial generating set inducing the chosen generic presentation.
The element inverted on the model is denoted by r. -/
structure Model (P : Presentation K A) (r : R) : Type where
  q : MvPolynomial (Fin P.d) 𝒪[K] →ₐ[𝒪[K]] R
  onto : Function.Surjective q
  scalar : ∀ a : 𝒪[K], algebraMap R A (algebraMap 𝒪[K] R a) = algebraMap K A a.val
  gen : ∀ i, algebraMap R A (q (MvPolynomial.X i)) = P.q (MvPolynomial.X i)
  param : algebraMap R A r = algebraMap K A P.π

namespace Model

variable {P : Presentation K A} {r : R} (M : Model P r)

section Generation
open MvPolynomial

/-- A presentation adapted to any finite type model is obtained by using
the same generators after inverting the pseudouniformizer. -/
theorem exists_presentation [Algebra.FiniteType 𝒪[K] R] [IsLocalization.Away r A]
    {π : K} (hp : IsPseudoUniformizer π)
    (hs : ∀ a : 𝒪[K], algebraMap R A (algebraMap 𝒪[K] R a) = algebraMap K A a.val)
    (hr : algebraMap R A r = algebraMap K A π) :
    ∃ P : Presentation K A, P.π = π ∧ Nonempty (Model P r) := by
  obtain ⟨d, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType 𝒪[K] R)
  let f : MvPolynomial (Fin d) K →ₐ[K] A :=
    aeval (fun i => algebraMap R A (q (X i)))
  have hf (i) : f (X i) = algebraMap R A (q (X i)) := aeval_X _ _
  have lift (x : R) : algebraMap R A x ∈ f.range := by
    obtain ⟨p, rfl⟩ := hq x
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← algebraMap_eq, q.commutes, hs]
      exact f.range.algebraMap_mem _
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul, map_mul, ← hf]
      exact mul_mem ha (AlgHom.mem_range_self f _)
  have onto : Function.Surjective f := by
    intro a
    obtain ⟨⟨x, y, n, rfl⟩, he⟩ := IsLocalization.surj (.powers r) a
    change a * algebraMap R A (r ^ n) = _ at he
    rw [map_pow, hr, ← map_pow] at he
    have h : a = algebraMap R A x * algebraMap K A (π ^ n)⁻¹ := by
      rw [← he, mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero n hp.isUnit.ne_zero),
        map_one, mul_one]
    rw [h]
    exact (show algebraMap R A x * algebraMap K A (π ^ n)⁻¹ ∈ f.range from
      mul_mem (lift x) (f.range.algebraMap_mem _))
  exact ⟨⟨π, hp, d, f, onto⟩, rfl, ⟨q, hq, hs, fun i => (hf i).symm, hr⟩⟩

variable {B : Test} {φ : A →+* B.R}

include M in
/-- At radius one, bounding the coordinates is equivalent to integrality
of the entire affine model. -/
theorem bounded_iff (hφ : OverField (K := K) B φ) :
    P.Bounded 0 B φ ↔ ∀ x : R, φ (algebraMap R A x) ∈ B.pair.plus := by
  obtain ⟨c, hc⟩ := hφ
  have eq (i) : P.coord 0 i = algebraMap R A (M.q (X i)) := by
    rw [M.gen, Presentation.coord, pow_zero, map_one, one_mul]
  refine ⟨fun h x => ?_, fun h i => by rw [eq]; exact h _⟩
  obtain ⟨p, rfl⟩ := M.onto x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, M.q.commutes, M.scalar, hc]
    exact c.map_mem_plus _ (by rw [base_plus]; exact a.property)
  | add a b ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
  | mul_X a i ha => rw [map_mul, map_mul, map_mul, ← eq]; exact mul_mem ha (h i)

include M in
private theorem bounded_image (hφ : OverField (K := K) B φ) (hb : P.Bounded 0 B φ) :
    Huber.IsBounded (Set.range (φ.comp (algebraMap R A))) := by
  have hall := (M.bounded_iff hφ).mp hb
  obtain ⟨c, hc⟩ := hφ
  let t (i) := φ (algebraMap R A (M.q (X i)))
  let S := (𝒪[K]).map c.toRingHom ⊔ Subring.closure (Set.range t)
  have hS : Huber.IsBounded (S : Set B.R) := by
    apply Huber.isBounded_sup
    · apply Huber.IsBounded.image_of_isPseudoUniformizer P.pseudo
        c.continuous_toRingHom.continuousAt
      change Huber.IsBounded (𝒪[K] : Set K)
      rw [← powerBoundedSubring_eq_integer, coe_powerBoundedSubring_eq_closedBall]
      exact isBounded_closedBall_zero _
    · apply isBounded_subringClosure (Set.finite_range t)
      rintro _ ⟨i, rfl⟩
      exact B.pair.isRingOfIntegralElements.isPowerBounded_of_mem (hall _)
  apply hS.subset
  rintro _ ⟨x, rfl⟩
  rw [RingHom.comp_apply]
  obtain ⟨p, rfl⟩ := M.onto x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, M.q.commutes, M.scalar, hc]
    exact (le_sup_left : (𝒪[K]).map c.toRingHom ≤ S) ⟨_, a.property, rfl⟩
  | add a b ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul]
    exact mul_mem ha ((le_sup_right : Subring.closure (Set.range t) ≤ S)
      (Subring.subset_closure ⟨i, rfl⟩))

end Generation

end Model

local notation "Hat" x:max D:max => AdicCompletion (Ideal.span {x}) D
local notation "par" x:max D:max => algebraMap D (Hat x D) x

namespace Formal

variable {R : Type} [CommRing R] (r : R)

variable {G : Type} [CommRing G] [Algebra (Hat r R) G] [IsLocalization.Away (par r R) G]
  [UniformSpace G] [IsUniformAddGroup G] [IsTopologicalRing G] [IsTateRing G]

/-- The topology of the formal generic ring is defined by the images of
the ideals rⁿ in the completed model. -/
@[expose] def Basis (G : Type) [CommRing G] [Algebra (Hat r R) G] [TopologicalSpace G] :=
  (𝓝 (0 : G)).HasBasis (fun _ : ℕ => True) (fun n => (awayNhd (par r R) G n : Set G))


/-- The actual plus ring, taking integral closure after localization. -/
@[expose] def pair (h : Basis r G) : Pair G where
  plus := (integralClosure (algebraMap (Hat r R) G).range G).toSubring
  isRingOfIntegralElements := Pair.isRingOfIntegralElements_integralClosure
    (isOpen_range_algebraMap_of_hasBasis h)
    (fun _ hx => mem_powerBoundedSubring.mpr <| isPowerBounded_iff.mpr <|
      (isBounded_range_algebraMap_of_hasBasis h).subset
        (Set.range_subset_iff.mpr fun n => pow_mem hx n))

/-- The coefficient of an integral algebraic function on the generic chart. -/
@[expose] def coeff : R →+* G := (algebraMap (Hat r R) G).comp (algebraMap R (Hat r R))

theorem coeff_mem (h : Basis r G) (x : R) : coeff r (G := G) x ∈ (pair r h).plus :=
  isIntegral_algebraMap (x := (⟨_, ⟨(algebraMap R (Hat r R)) x, rfl⟩⟩ : (algebraMap (Hat r R) G).range))

theorem param_unit : IsUnit (coeff r (G := G) r) :=
  IsLocalization.Away.algebraMap_isUnit (par r R)

section Extension

variable {T : Test} (u : R →+* T.R)

private theorem continuous_lift (h : Basis r G) (hp : IsPseudoUniformizer (u r)) (Q : PairOfDefinition T.R)
    (f : G →+* T.R) (hf : ∀ b : (Hat r R), f (algebraMap (Hat r R) G b) ∈ Q.ringOfDefinition)
    (he : f (coeff r r) = u r) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero]
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨k, hk⟩ := Q.isBounded_ringOfDefinition.exists_pow_mul_subset
    hp.isTopologicallyNilpotent hU
  refine h.mem_iff.mpr ⟨k, trivial, fun z hz => ?_⟩
  obtain ⟨b, rfl⟩ := mem_awayNhd.mp hz
  change f (algebraMap (Hat r R) G ((par r R) ^ k * b)) ∈ U
  rw [map_mul, map_pow, map_mul, map_pow, show f (algebraMap (Hat r R) G (par r R)) = u r from he]
  exact hk ⟨_, rfl, _, hf b, rfl⟩

/-- Extension through completion and localization of an integral model map
whose image is bounded. -/
theorem extend (h : Basis r G) (hp : IsPseudoUniformizer (u r)) (hu : Huber.IsBounded (Set.range u))
    (hi : ∀ a, u a ∈ T.pair.plus) :
    ∃ f : Pair.Hom (pair r h) T.pair, ∀ x, f.toRingHom (coeff r x) = u x := by
  obtain ⟨Q, hQ, hT⟩ := exists_pairOfDefinition_le_le (B := u.range) hu
    T.pair.isRingOfIntegralElements.isOpen (by rintro _ ⟨x, rfl⟩; exact hi x)
  let v := u.codRestrict Q.ringOfDefinition (fun x => hQ ⟨x, rfl⟩)
  have := Q.isAdicComplete_span_singleton (v r) hp
  have hm : (Ideal.span {r}).map v ≤ Ideal.span {v r} := by
    rw [Ideal.map_span, Set.image_singleton]
  let w := AdicCompletion.liftOfComplete v hm
  let z := Q.ringOfDefinition.subtype.comp w
  have hz (x : R) : z ((algebraMap R (Hat r R)) x) = u x := congrArg Subtype.val
    (AdicCompletion.liftOfComplete_algebraMap v hm x)
  have hs : IsUnit (z (par r R)) := by rw [hz]; exact hp.isUnit
  let f : G →+* T.R := IsLocalization.Away.lift (par r R) hs
  have hf (b : (Hat r R)) : f (algebraMap (Hat r R) G b) = z b := IsLocalization.Away.lift_eq _ hs b
  have he (x : R) : f (coeff r x) = u x := (hf _).trans (hz x)
  have hmem (b : (Hat r R)) : f (algebraMap (Hat r R) G b) ∈ Q.ringOfDefinition := by
    rw [hf]
    exact (w b).property
  refine ⟨⟨f, continuous_lift r u h hp Q f hmem (he _), ?_⟩, he⟩
  intro a ha
  have hh : ∀ b ∈ (algebraMap (Hat r R) G).range, f b ∈ T.pair.plus := by
    rintro _ ⟨b, rfl⟩
    exact hT (hmem b)
  apply Subring.isIntegrallyClosedIn_iff.mp T.pair.isRingOfIntegralElements.isIntegrallyClosedIn
  have ha' : IsIntegral (algebraMap (Hat r R) G).range a := ha
  exact ha'.map_of_comp_eq (f.restrict _ T.pair.plus hh) f (RingHom.ext fun _ => rfl)

end Extension

/-- Density in the completed lattice, sufficient for uniqueness after inversion. -/
theorem coeff_dense (h : Basis r G) (b : Hat r R) :
    algebraMap (Hat r R) G b ∈ closure (Set.range (coeff r (G := G))) := by
  let i := algebraMap (Hat r R) G
  let j := algebraMap R (Hat r R)
  apply mem_closure_iff_nhds.mpr
  intro V hV
  have hv : (fun z => i b - z) ⁻¹' V ∈ 𝓝 (0 : G) :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨n, -, hn⟩ := h.mem_iff.mp hv
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton r) n b
  rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow,
    Ideal.mem_span_singleton] at ha
  obtain ⟨d, hd⟩ := ha
  refine ⟨i (j a), ?_, a, rfl⟩
  have hm : i b - i (j a) ∈ awayNhd (par r R) G n :=
    mem_awayNhd.mpr ⟨d, by rw [← map_sub, hd]⟩
  have hw := hn hm
  change i b - (i b - i (j a)) ∈ V at hw
  rwa [sub_sub_cancel] at hw

theorem ext (h : Basis r G) {D : Type} [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D] [IsHuberRing D] [T2Space D] {S : Pair D}
    {f g : Pair.Hom (pair r h) S}
    (he : ∀ x, f.toRingHom (coeff r x) = g.toRingHom (coeff r x)) : f = g := by
  apply Pair.Hom.ext
  apply IsLocalization.ringHom_ext (.powers (par r R))
  refine RingHom.ext fun b => ?_
  exact closure_minimal (t := {x | f.toRingHom x = g.toRingHom x})
    (by rintro _ ⟨x, rfl⟩; exact he x)
    (isClosed_eq f.continuous_toRingHom g.continuous_toRingHom) (coeff_dense r h b)

end Formal

namespace Model

open Formal
variable {P : Presentation K A} {r : R} (M : Model P r) [IsLocalization.Away r A]

variable {G : Type} [CommRing G] [Algebra (Hat r R) G] [IsLocalization.Away (par r R) G]
  [UniformSpace G] [IsUniformAddGroup G] [IsTopologicalRing G] [IsTateRing G]

/-- Algebraic functions on the formal generic ring. -/
def generic (r : R) [IsLocalization.Away r A] [Algebra (Hat r R) G]
    [IsLocalization.Away (par r R) G] : A →+* G :=
  IsLocalization.Away.lift r (param_unit (G := G) r)

theorem generic_apply (x : R) :
    generic (A := A) (G := G) r (algebraMap R A x) = coeff r x :=
  IsLocalization.Away.lift_eq r (param_unit (G := G) r) x

include M in
private theorem generic_scalars (h : Formal.Basis r G) :
    ∃ c : Pair.Hom (base K) (pair r h),
      ∀ k : K, generic (A := A) r (algebraMap K A k) = c.toRingHom k := by
  let φ := (generic (G := G) r).comp (algebraMap K A)
  have hc (a : 𝒪[K]) : φ a.val = coeff r (algebraMap 𝒪[K] R a) := by
    rw [RingHom.comp_apply, ← M.scalar, generic_apply]
  have hp : φ P.π = coeff r r := by
    rw [RingHom.comp_apply, ← M.param, generic_apply]
  refine ⟨⟨φ, ?_, ?_⟩, fun _ => rfl⟩
  · apply continuous_of_continuousAt_zero φ
    rw [ContinuousAt, map_zero]
    apply h.tendsto_right_iff.mpr
    intro n _
    have hO : (𝒪[K] : Set K) ∈ 𝓝 (0 : K) := by
      rw [← powerBoundedSubring_eq_integer]
      exact (isOpen_powerBoundedSubring K).mem_nhds (zero_mem _)
    apply mem_of_superset ((set_smul_mem_nhds_zero_iff
      (pow_ne_zero n P.pseudo.isUnit.ne_zero)).mpr hO)
    rintro _ ⟨a, ha, rfl⟩
    apply mem_awayNhd.mpr
    refine ⟨algebraMap R (Hat r R) (algebraMap 𝒪[K] R ⟨a, ha⟩), ?_⟩
    dsimp only
    rw [smul_eq_mul, map_mul φ, map_pow φ, hp, show φ a = _ from hc ⟨a, ha⟩,
      map_mul, map_pow]
    rfl
  · intro k hk
    rw [base_plus] at hk
    rw [show φ k = _ from hc ⟨k, hk⟩]
    exact coeff_mem r h _

include M in
/-- The canonical map from the bounded quotient to the separated completion
of the formal generic ring. -/
theorem toFormal (h : Formal.Basis r G) :
    ∃ f : Pair.Hom (P.chart 0).pair (pair r h).completion,
      ∀ x : R, f.toRingHom (P.point 0 (algebraMap R A x)) =
        (pair r h).completionHom.toRingHom (coeff r x) := by
  let t := (pair r h).completionHom
  let φ := t.toRingHom.comp (generic (A := A) r)
  obtain ⟨c, hc⟩ := M.generic_scalars h
  have hb (i) : φ (P.coord 0 i) ∈ (pair r h).completion.plus := by
    rw [Presentation.coord, pow_zero, map_one, one_mul, ← M.gen,
      RingHom.comp_apply, generic_apply]
    exact t.map_mem_plus _ (coeff_mem r h _)
  obtain ⟨f, hf⟩ := P.lift_exists 0 (S := (pair r h).completion) φ
    ⟨t.comp c, fun k => by rw [RingHom.comp_apply, hc, Pair.Hom.toRingHom_comp,
      RingHom.comp_apply]⟩ hb
  refine ⟨f, fun x => ?_⟩
  rw [← RingHom.comp_apply, hf, RingHom.comp_apply, generic_apply]

include M in
/-- In the reverse direction, extend the integral polynomial generators. -/
theorem fromFormal (h : Formal.Basis r G) :
    ∃ f : Pair.Hom (pair r h) (P.chart 0).pair,
      ∀ x : R, f.toRingHom (coeff r x) = P.point 0 (algebraMap R A x) := by
  let u := (P.point 0).comp (algebraMap R A)
  have hp : IsPseudoUniformizer (u r) := by
    obtain ⟨c, hc⟩ := P.point_over 0
    rw [RingHom.comp_apply, M.param, hc]
    exact P.pseudo.map c.continuous_toRingHom
  exact Formal.extend r (T := P.chart 0) u h hp
    (M.bounded_image (P.point_over 0) (P.point_bounded 0))
    ((M.bounded_iff (P.point_over 0)).mp (P.point_bounded 0))

end Model

end Masullo.Foundations.PrismaticSite.Analytification
