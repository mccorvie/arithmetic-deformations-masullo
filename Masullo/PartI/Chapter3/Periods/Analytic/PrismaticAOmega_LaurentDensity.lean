module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentUntilt_Chart

/-!
# Density in the primitive mixed Laurent chart

Paper: Complete I.3.5.3.1, pp. 102–103, Sch1 Lemma 4.5, pp. 32–33,
and SchPS Lemma 6.4, pp. 31–33.

Ordinary fractions are dense on the tilt. Pulling a closed subring back
as a closed set along sharp transfers this density to all sharp values.
The Witt presentation then gives successive approximations in the mixed
plus ring, and the mixed base supplies the inverse of p.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt

open TauCeti Huber Perfectoid SharpResidue UniformSpace Filter Topology

section Approximation

variable {R : Type*} [CommRing R] (O H : Subring R) (p : ℕ)

private theorem approximate
    (step : ∀ x ∈ O, ∃ y ∈ O, x - (p : R) * y ∈ H)
    (x : R) (hx : x ∈ O) (n : ℕ) :
    ∃ y ∈ O, x - (p : R) ^ n * y ∈ H := by
  induction n with
  | zero => exact ⟨x, hx, by rw [pow_zero, one_mul, sub_self]; exact H.zero_mem⟩
  | succ n ih =>
    obtain ⟨y, hy, hxy⟩ := ih
    obtain ⟨z, hz, hyz⟩ := step y hy
    refine ⟨z, hz, ?_⟩
    have h := H.add_mem hxy (H.mul_mem (H.pow_mem (natCast_mem H p) n) hyz)
    rwa [mul_sub, ← mul_assoc, ← pow_succ, sub_add_sub_cancel] at h

variable [TopologicalSpace R] [IsTopologicalRing R]

private theorem eqTopOfApproximation
    (ho : IsOpen (O : Set R)) (hb : Huber.IsBounded (O : Set R))
    (hc : IsClosed (H : Set R)) (hp : IsTopologicallyNilpotent (p : R))
    (hi : ∃ u ∈ H, (p : R) * u = 1)
    (step : ∀ x ∈ O, ∃ y ∈ O, x - (p : R) * y ∈ H) : H = ⊤ := by
  have le : O ≤ H := by
    intro x hx
    choose y hy hxy using approximate O H p step x hx
    have ht : Tendsto (fun n : ℕ => (p : R) ^ n * y n) atTop (𝓝 0) :=
      hb.tendsto_mul hp (Eventually.of_forall hy)
    have hxlim := (tendsto_const_nhds (x := x)).sub ht
    rw [sub_zero] at hxlim
    exact hc.mem_of_tendsto hxlim (Eventually.of_forall hxy)
  obtain ⟨u, hu, hpu⟩ := hi
  apply top_unique
  intro x _
  have h : {z : R | z * x ∈ O} ∈ 𝓝 0 :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by change 0 * x ∈ O; rw [zero_mul]; exact O.zero_mem))
  obtain ⟨n, hn⟩ := hp.exists_pow_mem_of_mem_nhds h
  have hmem := H.mul_mem (H.pow_mem hu n) (le (show (p : R) ^ n * x ∈ O from hn))
  rwa [← mul_assoc, ← mul_pow, mul_comm u, hpu, one_pow, one_mul] at hmem

end Approximation

section Witt

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] [TopologicalSpace D]
  [IsTopologicalRing D] [IsTateRing D] [PerfectRing D p] {Q : Pair D}

/-- A Teichmüller digit represents the given integral element modulo p,
with the quotient of the error still in the specified plus ring. -/
private theorem sharpDigit [CharP D p] (J : Ideal (WittVector p Q.plus))
    (x : untilt p Q J) (hx : x ∈ untiltPlus p Q J) :
    ∃ y ∈ untiltPlus p Q J, ∃ a : Q.plus, x - p * y = untilt.sharp p Q J a := by
  obtain ⟨w, hw⟩ := untilt.exists_algebraMap_eq J ⟨x, hx⟩
  have he : algebraMap (WittVector p Q.plus) (untilt p Q J) w = x :=
    congrArg Subtype.val hw
  obtain ⟨v, hv, _⟩ := WittVector.exists_eq_teichmuller_add_natCast_mul w
  refine ⟨_, untilt.algebraMap_mem_untiltPlus J v, w.teichmullerCoeff 0, ?_⟩
  rw [untilt.sharp_coe, untilt.sharpPlus_apply, sub_eq_iff_eq_add, ← he]
  exact (congrArg (algebraMap (WittVector p Q.plus) (untilt p Q J)) hv).trans
    (by rw [map_add, map_mul, map_natCast])

end Witt

section Fractions

variable {K S R : Type*} [CommRing K] [CommRing S] [Algebra K S]
  [UniformSpace S] [IsTopologicalRing S] [IsUniformAddGroup S]
  [CommRing R] [TopologicalSpace R]

/-- Pull back only as a closed set. Multiplicativity suffices on fractions. -/
private theorem sharpMem (s : K) [IsLocalization.Away s S]
    (σ : Completion S →*₀ R) (hc : Continuous σ)
    (H : Subring R) (hH : IsClosed (H : Set R))
    (ha : ∀ a : K, σ (algebraMap K S a) ∈ H)
    (u : R) (hu : u ∈ H) (hs : σ (algebraMap K S s) * u = 1)
    (z : Completion S) : σ z ∈ H := by
  refine Completion.induction_on z (hH.preimage hc) ?_
  intro x
  obtain ⟨n, a, he⟩ := IsLocalization.Away.surj s x
  have hm := congrArg (fun y : S => σ (Completion.coeRingHom y)) he
  rw [map_mul, map_pow, map_mul, map_pow] at hm
  have h := H.mul_mem (ha a) (H.pow_mem hu n)
  rw [← Completion.coeRingHom_apply, ← hm, mul_assoc, ← mul_pow,
    Completion.coeRingHom_apply (algebraMap K S s), hs, one_pow, mul_one] at h
  exact h

end Fractions

section Chart

variable {p : ℕ} [hp : Fact p.Prime] {B : MixedPair p} [IsTateRing (uniformTilt p B.carrier)]
  {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D] [PerfectRing D p]
  {Q : Pair D} (b : Base B) (f : Pair.Hom (B.pair.tilt (p := p)) Q)

local notation "J" => Ideal.span (Singleton.singleton (Datum.ξ (b.chart f)))
local notation "σ" => untilt.sharp p Q J

private theorem chartEqTop (H : Subring (b.chart f).mixed.carrier)
    (hc : IsClosed (H : Set (b.chart f).mixed.carrier))
    (hB : ∀ x, (b.structureMap f).toRingHom x ∈ H)
    (hσ : Continuous σ → ∀ x, σ x ∈ H) : H = ⊤ := by
  rcases subsingleton_or_nontrivial D with h | h
  · have : Subsingleton (untilt p Q J) := subsingleton_of_zero_eq_one
      ((map_zero σ).symm.trans ((congrArg σ (Subsingleton.elim (0 : D) 1)).trans (map_one σ)))
    have : Subsingleton (b.chart f).mixed.carrier := this
    exact top_unique fun x _ => (Subsingleton.elim (0 : (b.chart f).mixed.carrier) x) ▸ H.zero_mem
  have : CharP D p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (b.chart f).zero
  have hs := hσ (untilt.continuous_sharp (b.chart f).primitive)
  refine eqTopOfApproximation (untiltPlus p Q J) H p untilt.isOpen_untiltPlus
    untilt.isBounded_untiltPlus hc (untilt.isTopologicallyNilpotent_natCast (b.chart f).primitive)
    ?_ ?_
  · refine ⟨_, hB (Ring.inverse (p : B.carrier)), ?_⟩
    let g := (b.structureMap f).toRingHom
    exact (show (p : (b.chart f).mixed.carrier) * g (Ring.inverse (p : B.carrier)) = 1 by
      rw [← map_natCast g, ← map_mul, Ring.mul_inverse_cancel _ B.unit, map_one])
  · intro x hx
    obtain ⟨y, hy, a, ha⟩ := sharpDigit J x hx
    exact ⟨y, hy, ha.symm ▸ hs a⟩

end Chart

section Local

open TauCeti.Localization

variable {p : ℕ} [Fact p.Prime] {B : MixedPair p} [IsTateRing (uniformTilt p B.carrier)]
  (b : Base B) (P : PairOfDefinition (uniformTilt p B.carrier))

local notation "A" => uniformTilt p B.carrier
local notation "Q" => B.pair.tilt (p := p)

variable (T : Finset (uniformTilt p B.carrier)) (s : uniformTilt p B.carrier)
  (S : Type*) [CommRing S] [Algebra (uniformTilt p B.carrier) S] [IsLocalization.Away s S]

/-- The inverse of the image of the sharp denominator is the sharp of
the ordinary fraction 1/s in the completion of the tilt. -/
theorem toLocalSharpInverse
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : P.HasDenominatorPower T s S) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
    letI := P.perfectRing_completion_locTopology T s S d (tiltZero B)
    let f := toLocal P Q T s S hI d
    let g := (b.structureMap f).toRingHom
    let sharp := uniformTilt.coeff p B.carrier 0
    IsUnit (g (sharp s)) ∧
      Ring.inverse (g (sharp s)) =
        untilt.sharp p (localPair P Q T s S hI d) (Ideal.span {(b.chart f).ξ})
          ((divBy 1 s : S) : Completion S) := by
  let _ := P.locUniformSpace T s S d
  have := P.isUniformAddGroup_locUniformSpace T s S d
  have := P.isTopologicalRing_locUniformSpace T s S d
  have := P.isTateRing_completion_locTopology_of_isTateRing T s S d
  have := P.perfectRing_completion_locTopology T s S d (tiltZero B)
  intro f g sharp
  let σ := untilt.sharp p (localPair P Q T s S hI d) (Ideal.span {(b.chart f).ξ})
  have he (a : A) : g (sharp a) = σ (algebraMap (A) S a) :=
    (b.structureMap_sharp f a).trans (congrArg σ (P.toCompletionLoc_apply T s S d a))
  have hu : IsUnit (g (sharp s)) := (b.structureMap_sharp f s).symm ▸
    (P.isUnit_toCompletionLoc_of_dvd T s S d dvd_rfl).map σ
  refine ⟨hu, hu.mul_right_inj.mp ?_⟩
  have hmul : σ (algebraMap (A) S s) * σ (divBy 1 s : S) = 1 := by
    rw [← map_mul, ← Completion.coe_mul, algebraMap_mul_divBy, map_one,
      Completion.coe_one, map_one]
  exact (Ring.mul_inverse_cancel _ hu).trans (by rw [he]; exact hmul.symm)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. A closed subring of the mixed
chart containing the mixed base image and the inverse sharp denominator
is the entire chart. The localization topology is the one defined by P. -/
theorem toLocalClosedSubring_eq_top
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : P.HasDenominatorPower T s S) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
    letI := P.perfectRing_completion_locTopology T s S d (tiltZero B)
    let f := toLocal P Q T s S hI d
    let g := (b.structureMap f).toRingHom
    let sharp := uniformTilt.coeff p B.carrier 0
    ∀ H : Subring (b.chart f).mixed.carrier, IsClosed (H : Set (b.chart f).mixed.carrier) →
      (∀ x, g x ∈ H) → Ring.inverse (g (sharp s)) ∈ H → H = ⊤ := by
  let _ := P.locUniformSpace T s S d
  have := P.isUniformAddGroup_locUniformSpace T s S d
  have := P.isTopologicalRing_locUniformSpace T s S d
  have := P.isTateRing_completion_locTopology_of_isTateRing T s S d
  have := P.perfectRing_completion_locTopology T s S d (tiltZero B)
  intro f g sharp
  let σ := untilt.sharp p (localPair P Q T s S hI d) (Ideal.span {(b.chart f).ξ})
  have he (a : A) : g (sharp a) = σ (algebraMap (A) S a) :=
    (b.structureMap_sharp f a).trans (congrArg σ (P.toCompletionLoc_apply T s S d a))
  intro H hc hB hi
  apply chartEqTop b f H hc hB
  intro hσ
  refine sharpMem s σ hσ H hc (fun a => (he a) ▸ hB (sharp a)) _ hi ?_
  rw [← he]
  exact Ring.mul_inverse_cancel _ (toLocalSharpInverse b P T s S hI d).1

/-- The closure of a subring is the whole mixed chart if it contains
the base image and the inverse of the sharp denominator. -/
theorem toLocalTopologicalClosure_eq_top
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : P.HasDenominatorPower T s S) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
    letI := P.perfectRing_completion_locTopology T s S d (tiltZero B)
    let f := toLocal P Q T s S hI d
    let g := (b.structureMap f).toRingHom
    let sharp := uniformTilt.coeff p B.carrier 0
    ∀ H : Subring (b.chart f).mixed.carrier, (∀ x, g x ∈ H.topologicalClosure) →
      Ring.inverse (g (sharp s)) ∈ H.topologicalClosure → H.topologicalClosure = ⊤ := by
  intro f g sharp H
  exact toLocalClosedSubring_eq_top b P T s S hI d H.topologicalClosure
    H.isClosed_topologicalClosure

/-- It suffices to check the base image on a dense subset, in particular
on any dense subring of the mixed base. -/
theorem toLocalTopologicalClosure_eq_top_of_dense
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : P.HasDenominatorPower T s S) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
    letI := P.perfectRing_completion_locTopology T s S d (tiltZero B)
    let f := toLocal P Q T s S hI d
    let g := (b.structureMap f).toRingHom
    let sharp := uniformTilt.coeff p B.carrier 0
    ∀ H : Subring (b.chart f).mixed.carrier, ∀ E : Set B.carrier, Dense E →
      (∀ x ∈ E, g x ∈ H.topologicalClosure) →
      Ring.inverse (g (sharp s)) ∈ H.topologicalClosure → H.topologicalClosure = ⊤ := by
  let _ := P.locUniformSpace T s S d
  have := P.isUniformAddGroup_locUniformSpace T s S d
  have := P.isTopologicalRing_locUniformSpace T s S d
  have := P.isTateRing_completion_locTopology_of_isTateRing T s S d
  have := P.perfectRing_completion_locTopology T s S d (tiltZero B)
  intro f g sharp H E hE hB hi
  refine toLocalTopologicalClosure_eq_top b P T s S hI d H ?_ hi
  intro x
  exact closure_minimal (show E ⊆ Set.preimage g (H.topologicalClosure : Set _) from hB)
    (H.isClosed_topologicalClosure.preimage (b.structureMap f).continuous_toRingHom) (hE x)

end Local

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt
