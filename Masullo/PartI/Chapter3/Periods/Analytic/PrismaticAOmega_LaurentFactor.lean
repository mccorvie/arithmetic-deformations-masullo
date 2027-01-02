module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentUntilt_Chart
import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Theta.Kernel
import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom

/-!
# Factoring mixed pair maps through primitive rational charts

Paper: Complete I.3.5.3.1, pp. 102–103. For the rational step of Sch1,
Lemma 4.5, pp. 32–33, we extend a map into a mixed perfectoid pair
by first extending its tilt. The zeroth coordinate tests the unit and
plus conditions. Naturality of Fontaine’s map identifies the resulting
composite on Witt vectors, hence on the mixed base by localization.
No sheaf condition on the mixed chart is needed.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt

open TauCeti Huber Perfectoid SharpResidue UniformSpace
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {B : MixedPair p} [IsTateRing (uniformTilt p B.carrier)]

local notation "A" => uniformTilt p B.carrier
local notation "Q" => B.pair.tilt (p := p)

namespace Base

variable (b : Base B)

section Theta

variable [Nontrivial B.carrier]

/-- The sharp identity in a base presentation determines its value on
every Witt vector by uniqueness of Fontaine’s map. -/
theorem equiv_algebraMap (w : WittVector p (Q).plus) :
    b.equiv (algebraMap _ _ w) = (B.pair.tiltTheta p w : B.carrier) := by
  let F := b.equiv.toRingHom.comp (algebraMap (WittVector p (Q).plus) _)
  let θ := F.codRestrict B.pair.plus fun a =>
    (b.plus _).mp (untilt.algebraMap_mem_untiltPlus _ a)
  have hθ : θ = B.pair.tiltTheta p := by
    apply B.pair.tiltTheta_unique
    intro x
    have h := b.sharp x
    rw [untilt.sharp_coe, untilt.sharpPlus_apply] at h
    exact h
  exact congrArg Subtype.val (DFunLike.congr_fun hθ w)

/-- The primitive element of any base presentation generates the kernel of θ. -/
theorem ker_tiltTheta : RingHom.ker (B.pair.tiltTheta p) = Ideal.span {b.ξ} := by
  refine (B.pair.ker_tiltTheta_eq_span_iff_isPrimitive ?_).mpr b.primitive
  rw [RingHom.mem_ker]
  apply Subtype.ext
  rw [← b.equiv_algebraMap, untilt.algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self b.ξ), map_zero, map_zero, ZeroMemClass.coe_zero]

end Theta

/-- Choose the presentation supplied by `existsBase`, with the kernel and
Witt identities whenever θ is defined. The presentation exists even for
the zero ring. -/
theorem existsWithTheta (B : MixedPair p) [IsTateRing (uniformTilt p B.carrier)] :
    ∃ a : Base B, ∀ [Nontrivial B.carrier],
      RingHom.ker (B.pair.tiltTheta p) = Ideal.span {a.ξ} ∧
      ∀ w : WittVector p (B.pair.tilt (p := p)).plus,
        a.equiv (algebraMap _ _ w) = (B.pair.tiltTheta p w : B.carrier) := by
  obtain ⟨a⟩ := existsBase B
  refine ⟨a, ?_⟩
  intro h
  exact ⟨a.ker_tiltTheta, a.equiv_algebraMap⟩

variable {P : MixedPair p} [IsTateRing (uniformTilt p P.carrier)]

section Recovery

local notation "R" => P.pair.tilt (p := p)

-- Transport the comparison along equality of ideals before taking the localization.
private theorem recoverChart [Nontrivial B.carrier] [Nontrivial P.carrier]
    (u : Pair.Hom B.pair P.pair)
    (J : Ideal (WittVector p (R).plus))
    (hJ : J = Ideal.span {(b.chart (u.tilt (p := p))).ξ})
    (e : untilt p (R) J ≃+* P.carrier)
    (hc : Continuous e)
    (hm : ∀ x, x ∈ untiltPlus p (R) J ↔ e x ∈ P.pair.plus)
    (hw : ∀ w : WittVector p (R).plus, e (algebraMap _ _ w) = (P.pair.tiltTheta p w : P.carrier)) :
    ∃ v : Pair.Hom (b.chart (u.tilt (p := p))).mixed.pair P.pair,
      v.toRingHom.comp (b.structureMap (u.tilt (p := p))).toRingHom = u.toRingHom := by
  subst J
  let k := u.tilt (p := p)
  let l := untilt.map k.toRingHom k.map_mem_plus (spanLe k (ξ := b.ξ) rfl)
  have he : e.toRingHom.comp l = u.toRingHom.comp b.equiv.toRingHom := by
    apply IsLocalization.ringHom_ext
      ((untiltDenominators p (Q)).map (Ideal.Quotient.mk (Ideal.span {b.ξ})))
    apply RingHom.ext
    intro a
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmapped := untilt.map_algebraMap k.toRingHom k.map_mem_plus
      (spanLe k (ξ := b.ξ) rfl) w
    have hbase := b.equiv_algebraMap w
    have htarget := hw (WittVector.map (k.toRingHom.restrict _ _ k.map_mem_plus) w)
    rw [untilt.algebraMap_apply] at hbase htarget
    exact (congrArg e hmapped).trans (htarget.trans ((u.tiltTheta_map w).trans
      (congrArg u.toRingHom hbase.symm)))
  refine ⟨⟨e.toRingHom, hc, fun x hx => (hm x).mp hx⟩, RingHom.ext fun x => ?_⟩
  exact (DFunLike.congr_fun he (b.equiv.symm x)).trans
    (congrArg u.toRingHom (b.equiv.apply_symm_apply x))

-- The chart over the target tilt is the target itself, with its chosen plus ring.
private theorem factorTilt [Nontrivial P.carrier] (u : Pair.Hom B.pair P.pair) :
    ∃ v : Pair.Hom (b.chart (u.tilt (p := p))).mixed.pair P.pair,
      v.toRingHom.comp (b.structureMap (u.tilt (p := p))).toRingHom = u.toRingHom := by
  have := u.toRingHom.domain_nontrivial
  have hJ : RingHom.ker (P.pair.tiltTheta p) = Ideal.span {(b.chart (u.tilt (p := p))).ξ} := by
    rw [← u.map_ker_tiltTheta, b.ker_tiltTheta, Ideal.map_span, Set.image_singleton]
    rfl
  have hF := P.pair.isRingOfIntegralElements.exists_natCast_dvd_sub_pow (p := p)
  exact b.recoverChart u _ hJ (P.pair.untiltTiltEquiv hF)
    (P.pair.isHomeomorph_untiltTiltEquiv hF).continuous
    (fun _ => P.pair.mem_untiltPlus_iff_untiltTiltEquiv_mem hF)
    (P.pair.untiltTiltEquiv_algebraMap hF)

end Recovery

variable {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D] [PerfectRing D p]
  {U : Pair D}

/-- A factorization of the tilted map through a perfect chart gives a
continuous plus-preserving factorization over the original mixed base.
This includes maps into the zero ring. -/
theorem factorOfTilt (f : Pair.Hom (Q) U) (u : Pair.Hom B.pair P.pair)
    (g : Pair.Hom U (P.pair.tilt (p := p)))
    (h : g.toRingHom.comp f.toRingHom = (u.tilt (p := p)).toRingHom) :
    ∃ v : Pair.Hom (b.chart f).mixed.pair P.pair,
      v.toRingHom.comp (b.structureMap f).toRingHom = u.toRingHom := by
  rcases subsingleton_or_nontrivial P.carrier with hP | hP
  · let z : (b.chart f).mixed.carrier →+* P.carrier :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _ }
    exact ⟨⟨z, continuous_const, fun _ _ => zero_mem _⟩, RingHom.ext fun _ =>
      Subsingleton.elim _ _⟩
  obtain ⟨v, hv⟩ := b.factorTilt u
  let k := u.tilt (p := p)
  refine ⟨v.comp ((b.chart f).map (b.chart k) g (b.image_eq f k g h)), ?_⟩
  -- The chart square is the composition law for `untilt.map`.
  rw [Pair.Hom.toRingHom_comp, RingHom.comp_assoc, b.map_commutes f k g h]
  exact hv

end Base

section LocalLift

open TauCeti.Localization

variable {K E : Type*} [CommRing K] [UniformSpace K] [IsUniformAddGroup K]
  [IsTopologicalRing K] [IsTateRing K] [CompleteSpace K] [T2Space K]
  [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
  [IsTateRing E] [CompleteSpace E] [T2Space E]

-- First extend to the completion. The image of each distinguished fraction
-- then controls the closed integral subring, including its integral closure.
private theorem localLift (D : PairOfDefinition K) (U : Pair K) (V : Pair E)
    (T : Finset K) (s : K) (S : Type*) [CommRing S] [Algebra K S] [IsLocalization.Away s S]
    (hI : ∀ j : D.ringOfDefinition, j ∈ D.idealOfDefinition → (j : K) ∈ U.plus)
    (d : D.HasDenominatorPower T s S) (φ : Pair.Hom U V)
    (hs : IsUnit (φ.toRingHom s))
    (hT : ∀ t ∈ T, φ.toRingHom t * Ring.inverse (φ.toRingHom s) ∈ V.plus) :
    letI := D.locUniformSpace T s S d
    letI := D.isUniformAddGroup_locUniformSpace T s S d
    letI := D.isTopologicalRing_locUniformSpace T s S d
    letI := D.isTateRing_completion_locTopology_of_isTateRing T s S d
    ∃ g : Pair.Hom (localPair D U T s S hI d) V,
      g.toRingHom.comp (toLocal D U T s S hI d).toRingHom = φ.toRingHom := by
  let _ := D.locUniformSpace T s S d
  have := D.isUniformAddGroup_locUniformSpace T s S d
  have := D.isTopologicalRing_locUniformSpace T s S d
  have := D.isTateRing_completion_locTopology_of_isTateRing T s S d
  have hb (t : K) (ht : t ∈ T) : IsPowerBounded (φ.toRingHom t * ↑hs.unit⁻¹) := by
    rw [← Ring.inverse_of_isUnit hs]
    exact V.isRingOfIntegralElements.isPowerBounded_of_mem (hT t ht)
  obtain ⟨g, ⟨hc, he⟩, _⟩ := D.existsUnique_continuous_ringHom_completion_locTopology
    T s S d φ.continuous_toRingHom.continuousAt hs hb
  have heq (a : K) : g (D.toCompletionLoc T s S d a) = φ.toRingHom a :=
    DFunLike.congr_fun he a
  have hdiv (t : K) :
      g ((divBy t s : S) : Completion S) = φ.toRingHom t * Ring.inverse (φ.toRingHom s) := by
    rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ hs, ← heq s, ← heq t, ← map_mul,
      D.toCompletionLoc_apply, D.toCompletionLoc_apply, ← Completion.coe_mul, divBy_mul_algebraMap]
  have := V.isRingOfIntegralElements.isIntegrallyClosedIn
  have hclosed : IsClosed (V.plus : Set E) :=
    V.plus.toAddSubgroup.isClosed_of_isOpen V.isRingOfIntegralElements.isOpen
  have hplus := D.completedPlusSubring_le_comap U.plus T s S d hclosed hc
    (fun a ha => (heq a).symm ▸ φ.map_mem_plus a ha)
    (fun t ht => (hdiv t).symm ▸ hT t ht)
  exact ⟨⟨g, hc, fun _ ha => hplus ha⟩, he⟩

end LocalLift

section Sharp

variable {P : MixedPair p}

private theorem mapInverse {K E : Type*} [CommRing K] [CommRing E]
    (σ : K →* E) (s : K) (hs : IsUnit s) :
    σ (Ring.inverse s) = Ring.inverse (σ s) := by
  apply (hs.map σ).mul_left_cancel
  rw [← map_mul, Ring.mul_inverse_cancel _ hs, map_one, Ring.mul_inverse_cancel _ (hs.map σ)]

private theorem tiltFractions [IsTateRing (uniformTilt p P.carrier)]
    (u : Pair.Hom B.pair P.pair) (T : Finset (A)) (s : A)
    (hs : IsUnit (u.toRingHom (uniformTilt.coeff p B.carrier 0 s)))
    (hT : ∀ t ∈ T, u.toRingHom (uniformTilt.coeff p B.carrier 0 t) *
      Ring.inverse (u.toRingHom (uniformTilt.coeff p B.carrier 0 s)) ∈ P.pair.plus) :
    let φ := (u.tilt (p := p)).toRingHom
    IsUnit (φ s) ∧ ∀ t ∈ T, φ t * Ring.inverse (φ s) ∈ (P.pair.tilt (p := p)).plus := by
  intro φ
  let σ := uniformTilt.coeff p P.carrier 0
  have hσ (a : A) : σ (φ a) = u.toRingHom (uniformTilt.coeff p B.carrier 0 a) := by
    simp only [σ, φ, Pair.Hom.toRingHom_tilt, uniformTilt.coeff_map]
  have hu : IsUnit (φ s) := uniformTilt.isUnit_iff_coeff_zero.mpr ((hσ s).symm ▸ hs)
  refine ⟨hu, fun t ht => ?_⟩
  rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero, map_mul,
    mapInverse σ _ hu, hσ, hσ]
  exact hT t ht

end Sharp

section Rational

variable (b : Base B) (D : PairOfDefinition (uniformTilt p B.carrier))
  {P : MixedPair p}

local notation "σ" => uniformTilt.coeff p B.carrier 0

/-- Paper: Complete I.3.5.3.1, pp. 102–103. A map to any mixed perfectoid pair
factors through the primitive chart over the completed rational localization
`T/s` if the image of `s♯` is a unit and every image fraction `t♯/s♯` is in
the specified plus ring. -/
theorem toLocalFactor (T : Finset (A)) (s : A) (S : Type*) [CommRing S]
    [Algebra (A) S] [IsLocalization.Away s S]
    (hI : ∀ j : D.ringOfDefinition, j ∈ D.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : D.HasDenominatorPower T s S) (u : Pair.Hom B.pair P.pair)
    (hs : IsUnit (u.toRingHom (σ s)))
    (hT : ∀ t ∈ T, u.toRingHom (σ t) * Ring.inverse (u.toRingHom (σ s)) ∈ P.pair.plus) :
    letI := D.locUniformSpace T s S d
    letI := D.isUniformAddGroup_locUniformSpace T s S d
    letI := D.isTopologicalRing_locUniformSpace T s S d
    letI := D.isTateRing_completion_locTopology_of_isTateRing T s S d
    letI := D.perfectRing_completion_locTopology T s S d (tiltZero B)
    let f := toLocal D Q T s S hI d
    ∃ v : Pair.Hom (b.chart f).mixed.pair P.pair,
      v.toRingHom.comp (b.structureMap f).toRingHom = u.toRingHom := by
  let _ := D.locUniformSpace T s S d
  have := D.isUniformAddGroup_locUniformSpace T s S d
  have := D.isTopologicalRing_locUniformSpace T s S d
  have := D.isTateRing_completion_locTopology_of_isTateRing T s S d
  have := D.perfectRing_completion_locTopology T s S d (tiltZero B)
  intro f
  have := u.toRingHom.isTateRing_uniformTilt (p := p) u.continuous_toRingHom
  obtain ⟨hu, ht⟩ := tiltFractions u T s hs hT
  obtain ⟨g, hg⟩ := localLift D Q (P.pair.tilt (p := p)) T s S hI d
    (u.tilt (p := p)) hu ht
  exact b.factorOfTilt f u g hg

variable (s : uniformTilt p B.carrier) (S : Type*) [CommRing S] [Algebra (uniformTilt p B.carrier) S]

local notation "Tl" => (Singleton.singleton s : Finset (A))
local notation "Tr" => ({1} : Finset (A))
local notation "To" => ({1, s * s} : Finset (A))
local notation "Ts" => (insert s {1} : Finset (A))

/-- For the left chart `{s}/1` the only test is integrality of the image of `s♯`. -/
theorem toLocalFactorLeft [IsLocalization.Away (1 : A) S]
    (hI : ∀ j : D.ringOfDefinition, j ∈ D.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : D.HasDenominatorPower Tl 1 S) (u : Pair.Hom B.pair P.pair)
    (hl : u.toRingHom (σ s) ∈ P.pair.plus) :
    letI := D.locUniformSpace Tl 1 S d
    letI := D.isUniformAddGroup_locUniformSpace Tl 1 S d
    letI := D.isTopologicalRing_locUniformSpace Tl 1 S d
    letI := D.isTateRing_completion_locTopology_of_isTateRing Tl 1 S d
    letI := D.perfectRing_completion_locTopology Tl 1 S d (tiltZero B)
    let f := toLocal D Q Tl 1 S hI d
    ∃ v : Pair.Hom (b.chart f).mixed.pair P.pair,
      v.toRingHom.comp (b.structureMap f).toRingHom = u.toRingHom := by
  refine toLocalFactor b D Tl 1 S hI d u ?_ ?_
  · rw [map_one, map_one]
    exact isUnit_one
  intro t ht
  rw [Finset.mem_singleton.mp ht, map_one, map_one, Ring.inverse_one, mul_one]
  exact hl

variable [IsLocalization.Away s S]

/-- For the right chart `{1}/s` the image of `s♯` must be a unit with integral inverse. -/
theorem toLocalFactorRight
    (hI : ∀ j : D.ringOfDefinition, j ∈ D.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : D.HasDenominatorPower Tr s S) (u : Pair.Hom B.pair P.pair)
    (hs : IsUnit (u.toRingHom (σ s))) (hr : Ring.inverse (u.toRingHom (σ s)) ∈ P.pair.plus) :
    letI := D.locUniformSpace Tr s S d
    letI := D.isUniformAddGroup_locUniformSpace Tr s S d
    letI := D.isTopologicalRing_locUniformSpace Tr s S d
    letI := D.isTateRing_completion_locTopology_of_isTateRing Tr s S d
    letI := D.perfectRing_completion_locTopology Tr s S d (tiltZero B)
    let f := toLocal D Q Tr s S hI d
    ∃ v : Pair.Hom (b.chart f).mixed.pair P.pair,
      v.toRingHom.comp (b.structureMap f).toRingHom = u.toRingHom := by
  refine toLocalFactor b D Tr s S hI d u hs ?_
  intro t ht
  rw [Finset.mem_singleton.mp ht, map_one, map_one, one_mul]
  exact hr

/-- The overlap in the Laurent square has numerators `1` and `s * s` over `s`.
Its two fractions test integrality of the inverse and the element itself. -/
theorem toLocalFactorOverlap
    (hI : ∀ j : D.ringOfDefinition, j ∈ D.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : D.HasDenominatorPower To s S) (u : Pair.Hom B.pair P.pair)
    (hs : IsUnit (u.toRingHom (σ s))) (hl : u.toRingHom (σ s) ∈ P.pair.plus)
    (hr : Ring.inverse (u.toRingHom (σ s)) ∈ P.pair.plus) :
    letI := D.locUniformSpace To s S d
    letI := D.isUniformAddGroup_locUniformSpace To s S d
    letI := D.isTopologicalRing_locUniformSpace To s S d
    letI := D.isTateRing_completion_locTopology_of_isTateRing To s S d
    letI := D.perfectRing_completion_locTopology To s S d (tiltZero B)
    let f := toLocal D Q To s S hI d
    ∃ v : Pair.Hom (b.chart f).mixed.pair P.pair,
      v.toRingHom.comp (b.structureMap f).toRingHom = u.toRingHom := by
  refine toLocalFactor b D To s S hI d u hs ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · rw [map_one, map_one, one_mul]
    exact hr
  rw [map_mul, map_mul, Ring.mul_inverse_cancel_right _ _ hs]
  exact hl

/-- For the presentation `{s, 1}/s` retain both Laurent hypotheses explicitly.
Here `s/s` is one, so this presentation alone would only test the inverse. -/
theorem toLocalFactorSelfOne
    (hI : ∀ j : D.ringOfDefinition, j ∈ D.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : D.HasDenominatorPower Ts s S) (u : Pair.Hom B.pair P.pair)
    (hs : IsUnit (u.toRingHom (σ s))) (hl : u.toRingHom (σ s) ∈ P.pair.plus)
    (hr : Ring.inverse (u.toRingHom (σ s)) ∈ P.pair.plus) :
    letI := D.locUniformSpace Ts s S d
    letI := D.isUniformAddGroup_locUniformSpace Ts s S d
    letI := D.isTopologicalRing_locUniformSpace Ts s S d
    letI := D.isTateRing_completion_locTopology_of_isTateRing Ts s S d
    letI := D.perfectRing_completion_locTopology Ts s S d (tiltZero B)
    let f := toLocal D Q Ts s S hI d
    ∃ v : Pair.Hom (b.chart f).mixed.pair P.pair,
      v.toRingHom.comp (b.structureMap f).toRingHom = u.toRingHom := by
  refine toLocalFactor b D Ts s S hI d u hs ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact mul_mem hl hr
  rw [map_one, map_one, one_mul]
  exact hr

end Rational

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt
