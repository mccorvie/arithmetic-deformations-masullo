module

public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
public import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
import TauCeti.RingTheory.Huber.Perfect

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open TauCeti.Huber TauCeti.Localization UniformSpace Filter Topology
open scoped Classical

section Algebra

variable {A S D L R : Type*} [CommRing A] [CommRing S] [CommRing D]
  [CommRing L] [CommRing R]

private theorem monomials (u v : D) (hu : u * v = 1) (m n : ℕ) :
    (∃ k : ℕ, u ^ m * v ^ n = u ^ k) ∨ (∃ k : ℕ, u ^ m * v ^ n = v ^ k) := by
  rcases le_total n m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact .inl ⟨k, by rw [pow_add, mul_right_comm, ← mul_pow, hu, one_pow, one_mul]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact .inr ⟨k, by rw [pow_add, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]⟩

private theorem splitPolynomial (B : Subring A) (f : A) [Algebra A S]
    [IsLocalization.Away f S] (ρ : S →+* D) (l : L →+* D) (r : R →+* D)
    (hB : ∀ a : B, ρ (algebraMap B S a) ∈ l.range ∧ ρ (algebraMap B S a) ∈ r.range)
    (hl : ρ (algebraMap A S f) ∈ l.range) (hr : ρ (divBy 1 f) ∈ r.range)
    {z : S} (hz : z ∈ Algebra.adjoin B
      (Set.range fun t : (↑({1, f * f} : Finset A) : Set A) => (divBy (t : A) f : S))) :
    ∃ a b, ρ z = l a - r b := by
  let u := ρ (algebraMap A S f)
  let v := ρ (divBy 1 f)
  have huv : u * v = 1 := by
    dsimp only [u, v]
    rw [mul_comm, ← map_mul, divBy_mul_algebraMap, map_one, map_one]
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hz
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, 0, by rw [map_zero, map_zero, map_zero, sub_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, ha⟩ := hx
    obtain ⟨c, d, hc⟩ := hy
    exact ⟨a+c, b+d, by rw [map_add, ha, hc, map_add, map_add, add_sub_add_comm]⟩
  | smul a x _ hx =>
    obtain ⟨c, d, hc⟩ := hx
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hB a
    exact ⟨s*c, t*d, by rw [Algebra.smul_def, map_mul, hc, mul_sub, map_mul, map_mul, hs, ht]⟩
  | mem x hx =>
    have hw : ∃ m n : ℕ, ρ x = u ^ m * v ^ n := by
      induction hx using Submonoid.closure_induction with
      | one => exact ⟨0, 0, by rw [map_one, pow_zero, pow_zero, one_mul]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a,b,ha⟩ := hx
        obtain ⟨c,d,hc⟩ := hy
        exact ⟨a+c, b+d, by rw [map_mul, ha, hc, pow_add, pow_add, mul_mul_mul_comm]⟩
      | mem x hx =>
        obtain ⟨⟨t, ht⟩, rfl⟩ := hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ⟨0, 1, by rw [pow_zero, pow_one, one_mul]⟩
        · exact ⟨1, 0, by simp only [pow_one, pow_zero, mul_one, divBy_mul_cancel_left, u]⟩
    obtain ⟨m,n,hm⟩ := hw
    rcases monomials u v huv m n with ⟨k,hk⟩ | ⟨k,hk⟩
    · obtain ⟨a,ha⟩ := l.range.pow_mem hl k
      exact ⟨a,0, by rw [map_zero, sub_zero]; exact (hm.trans hk).trans ha.symm⟩
    · obtain ⟨b,hb⟩ := r.range.pow_mem hr k
      exact ⟨0,-b, by rw [map_zero, map_neg, zero_sub, neg_neg]; exact (hm.trans hk).trans hb.symm⟩

end Algebra

section Roots

variable {D L R : Type*} [CommRing D] [CommRing L] [CommRing R]
  [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
  [CompleteSpace D] [T2Space D]

private theorem rootClosure (p : ℕ) [hp : Fact p.Prime] [PerfectRing D p]
    [PerfectRing L p] [PerfectRing R p] (hp0 : (p : D) = 0)
    (l : L →+* D) (r : R →+* D)
    (ho : closure {y | ∃ a b, y = l a - r b} ∈ 𝓝 (0 : D))
    (x : D) (hx : IsTopologicallyNilpotent x) :
    x ∈ closure {y | ∃ a b, y = l a - r b} := by
  rcases subsingleton_or_nontrivial D with h | h
  · exact subset_closure ⟨0, 0, h.elim _ _⟩
  have : CharP D p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hx ho)
  let e := iterateFrobeniusEquiv D p n
  let E := {y | ∃ a b, y = l a - r b}
  have he : Set.MapsTo e.symm E E := by
    rintro _ ⟨a,b,rfl⟩
    refine ⟨(powMulEquiv L (p^n)).symm a, (powMulEquiv R (p^n)).symm b, ?_⟩
    apply e.injective
    rw [RingEquiv.apply_symm_apply, map_sub]
    rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← map_pow l, ← map_pow r,
      powMulEquiv_symm_pow_p, powMulEquiv_symm_pow_p]
  have hz : e x ∈ closure E := hn _ (Nat.lt_pow_self hp.out.one_lt).le
  exact e.symm_apply_apply x ▸ he.closure (continuous_iterateFrobeniusEquiv_symm p n) hz

end Roots

section Overlap

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (B : Subring A) (f : A)
  (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away f S]

local notation "T" => ({1, f * f} : Finset A)

section
local notation "W" h:max => P.completedPlusSubring B T f S h
local notation "ρ" => (Completion.coeRingHom : S →+* Completion S)

variable {L R : Type*} [CommRing L] [CommRing R]

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via BMS §5.
On the characteristic p Laurent intersection, any locally constant quotient
of the plus ring sees every multiple by a topologically nilpotent scalar
as a difference. The two maps need only contain the indicated constants
and coordinates. This includes the zero localization. -/
theorem laurentDifference (p : ℕ) [Fact p.Prime] [PerfectRing A p]
    [PerfectRing L p] [PerfectRing R p] (hp0 : (p : A) = 0)
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ B)
    (hb : ∀ ⦃a⦄, a ∈ B → IsPowerBounded a)
    (hden : P.HasDenominatorPower T f S) :
    letI := P.locUniformSpace T f S hden
    letI := P.isUniformAddGroup_locUniformSpace T f S hden
    letI := P.isTopologicalRing_locUniformSpace T f S hden
    ∀ (l : L →+* W hden) (r : R →+* W hden)
    (_hB : ∀ a : B, ρ (algebraMap B S a) ∈ ((W hden).subtype.comp l).range ∧
      ρ (algebraMap B S a) ∈ ((W hden).subtype.comp r).range)
    (_hl : ρ (algebraMap A S f) ∈ ((W hden).subtype.comp l).range)
    (_hr : ρ (divBy 1 f) ∈ ((W hden).subtype.comp r).range)
    {D : Type*} (σ : W hden → D) (_hs : IsLocallyConstant σ)
    (x : W hden) (_hx : IsTopologicallyNilpotent (x : Completion S)) (z : W hden),
    ∃ a b, σ (x * z) = σ (l a - r b) := by
  let _ := P.locUniformSpace T f S hden
  have _ := P.isUniformAddGroup_locUniformSpace T f S hden
  have _ := P.isTopologicalRing_locUniformSpace T f S hden
  intro l r hB hl hr D σ hs x hx z
  let F := (W hden).subtype.comp l
  let G := (W hden).subtype.comp r
  let E := {y | ∃ a b, y = F a - G b}
  let J := (Algebra.adjoin B
    (Set.range fun t : (↑T : Set A) => (divBy (t : A) f : S))).toSubring
  have hJ : IsOpen (J : Set S) := by
    change @IsOpen S (P.locUniformSpace T f S hden).toTopologicalSpace _
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.isOpen_adjoin_plus_toSubring B hI T f S hden
  have ho : closure E ∈ 𝓝 (0 : Completion S) := by
    have hj := Completion.isOpen_topologicalClosure_map_coeRingHom hJ
    have hz := hj.mem_nhds (Subring.zero_mem _)
    rw [Completion.coe_topologicalClosure_map_coeRingHom] at hz
    refine mem_of_superset hz (closure_mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact splitPolynomial B f ρ F G hB hl hr hy
  have := P.isTateRing_completion_locTopology_of_isTateRing T f S hden
  have := P.perfectRing_completion_locTopology T f S hden hp0
  have hpS : (p : Completion S) = 0 := by
    rw [← map_natCast (P.toCompletionLoc T f S hden), hp0, map_zero]
  have ht := (P.isPowerBounded_of_mem_completedPlusSubring B hb T f S hden
    z.property).isTopologicallyNilpotent_mul hx
  rw [mul_comm (z : Completion S)] at ht
  have hc : x * z ∈ closure {y | ∃ a b, y = l a - r b} := by
    rw [closure_subtype]
    refine closure_mono ?_ (rootClosure p hpS F G ho _ ht)
    rintro _ ⟨a,b,rfl⟩
    exact ⟨_, ⟨a,b,rfl⟩, rfl⟩
  obtain ⟨_, he, a, b, rfl⟩ := mem_closure_iff.mp hc _ (hs.isOpen_fiber (σ (x*z))) rfl
  exact ⟨a,b,he.symm⟩

end
end Overlap

section Refinement

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (B : Subring A)

/-- Restriction for a refinement of rational data descends to the completed
plus subrings. The two range assertions retain the base and fraction formulas. -/
theorem plusRefinement
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ B)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (d : P.HasDenominatorPower T s S)
    (U : Finset A) (u : A) (H : Type*) [CommRing H] [Algebra A H] [IsLocalization.Away u H]
    (e : P.HasDenominatorPower U u H) (m : A) (hu : u = s * m)
    (ht : ∀ t ∈ T, t * m ∈ U) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := P.locUniformSpace U u H e
    letI := P.isUniformAddGroup_locUniformSpace U u H e
    letI := P.isTopologicalRing_locUniformSpace U u H e
    let V := P.completedPlusSubring B T s S d
    let W := P.completedPlusSubring B U u H e
    ∃ l : V →+* W,
      W.subtype.comp l = (P.restrictionRingHom T s S d U u H e m hu ht).comp V.subtype ∧
      (∀ a : B, (Completion.coeRingHom : H →+* Completion H) (algebraMap B H a) ∈
        (W.subtype.comp l).range) ∧
      ∀ t ∈ T, ((divBy (t * m) u : H) : Completion H) ∈ (W.subtype.comp l).range := by
  let _ := P.locUniformSpace T s S d
  have _ := P.isUniformAddGroup_locUniformSpace T s S d
  have _ := P.isTopologicalRing_locUniformSpace T s S d
  let _ := P.locUniformSpace U u H e
  have _ := P.isUniformAddGroup_locUniformSpace U u H e
  have _ := P.isTopologicalRing_locUniformSpace U u H e
  let V := P.completedPlusSubring B T s S d
  let W := P.completedPlusSubring B U u H e
  let g := P.restrictionRingHom T s S d U u H e m hu ht
  have hbase (a : A) : g (P.toCompletionLoc T s S d a) = P.toCompletionLoc U u H e a :=
    DFunLike.congr_fun (P.restrictionRingHom_comp_toCompletionLoc T s S d U u H e m hu ht) a
  have hfrac (t : A) : g ((divBy t s : S) : Completion S) =
      ((divBy (t * m) u : H) : Completion H) := by
    have hunit := P.isUnit_toCompletionLoc_of_dvd U u H e (a := s) ⟨m,hu⟩
    apply hunit.mul_left_cancel
    rw [← hbase, ← map_mul, P.toCompletionLoc_apply, ← Completion.coe_mul,
      algebraMap_mul_divBy, ← P.toCompletionLoc_apply, hbase, ← P.toCompletionLoc_apply, hbase]
    rw [P.toCompletionLoc_apply, P.toCompletionLoc_apply, ← Completion.coe_mul,
      ← divBy_mul, show s * (t * m) = u * t by rw [hu, mul_assoc, mul_comm t m],
      divBy_mul_cancel_left]
  have := P.isIntegrallyClosedIn_completedPlusSubring B hI U u H e
  have hm : V ≤ W.comap g :=
    P.completedPlusSubring_le_comap B T s S d (P.isClosed_completedPlusSubring B U u H e)
      (P.continuous_restrictionRingHom T s S d U u H e m hu ht)
      (fun a ha => hbase a ▸ P.toCompletionLoc_mem_completedPlusSubring B U u H e ha)
      (fun t h => hfrac t ▸ P.divBy_mem_completedPlusSubring B U u H e (ht t h))
  let l := (g.comp V.subtype).codRestrict W (fun a => hm a.property)
  refine ⟨l, rfl, ?_, ?_⟩
  · intro a
    refine ⟨⟨_, P.toCompletionLoc_mem_completedPlusSubring B T s S d a.property⟩, ?_⟩
    rw [IsScalarTower.algebraMap_apply B A H, Algebra.algebraMap_ofSubsemiring_apply,
      Completion.coe_coeRingHom, ← P.toCompletionLoc_apply]
    exact hbase a
  · intro t h
    exact ⟨⟨_, P.divBy_mem_completedPlusSubring B T s S d h⟩, hfrac t⟩

end Refinement

section Model

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (B : Subring A) (f : A)
  (L R S : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away (1 : A) L]
  [CommRing R] [Algebra A R] [IsLocalization.Away f R]
  [CommRing S] [Algebra A S] [IsLocalization.Away f S]

local notation "T" => ({1, f * f} : Finset A)
local notation "Tl" => (Singleton.singleton f : Finset A)
local notation "Tr" => ({1} : Finset A)

/-- The characteristic p Laurent pair with coordinates f and 1/f.
The overlap has presentation {1,f²}/f. Both plus restrictions are
the restrictions of the canonical continuous maps on the completions. -/
theorem laurentModel (p : ℕ) [Fact p.Prime] [PerfectRing A p] (hp0 : (p : A) = 0)
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ B)
    (hb : ∀ ⦃a⦄, a ∈ B → IsPowerBounded a)
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr f R)
    (w : P.HasDenominatorPower T f S) {D : Type*} :
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.locUniformSpace Tr f R e
    letI := P.isUniformAddGroup_locUniformSpace Tr f R e
    letI := P.isTopologicalRing_locUniformSpace Tr f R e
    letI := P.locUniformSpace T f S w
    letI := P.isUniformAddGroup_locUniformSpace T f S w
    letI := P.isTopologicalRing_locUniformSpace T f S w
    let V := P.completedPlusSubring B Tl 1 L d
    let U := P.completedPlusSubring B Tr f R e
    let W := P.completedPlusSubring B T f S w
    ∃ (l : V →+* W) (r : U →+* W),
      W.subtype.comp l = (P.restrictionRingHom Tl 1 L d T f S w f
        (one_mul f).symm (by simp)).comp V.subtype ∧
      W.subtype.comp r = (P.restrictionRingHom Tr f R e T f S w 1
        (mul_one f).symm (by simp)).comp U.subtype ∧
      ∀ σ : W → D, IsLocallyConstant σ → ∀ x : W,
        IsTopologicallyNilpotent (x : Completion S) → ∀ z : W,
        ∃ a b, σ (x * z) = σ (l a - r b) := by
  let _ := P.locUniformSpace Tl 1 L d
  have _ := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  have _ := P.isTopologicalRing_locUniformSpace Tl 1 L d
  let _ := P.locUniformSpace Tr f R e
  have _ := P.isUniformAddGroup_locUniformSpace Tr f R e
  have _ := P.isTopologicalRing_locUniformSpace Tr f R e
  let _ := P.locUniformSpace T f S w
  have _ := P.isUniformAddGroup_locUniformSpace T f S w
  have _ := P.isTopologicalRing_locUniformSpace T f S w
  obtain ⟨l, hl, cl, fl⟩ := plusRefinement P B hI Tl 1 L d T f S w f (one_mul f).symm
    (by simp)
  obtain ⟨r, hr, cr, fr⟩ := plusRefinement P B hI Tr f R e T f S w 1 (mul_one f).symm
    (by simp)
  have := P.perfectRing_completedPlusSubring Tl 1 L d hp0 hI
  have := P.perfectRing_completedPlusSubring Tr f R e hp0 hI
  specialize fl f (Finset.mem_singleton_self _)
  specialize fr 1 (Finset.mem_singleton_self _)
  rw [divBy_mul_cancel_left] at fl
  rw [one_mul] at fr
  exact ⟨l,r,hl,hr,fun σ hs x hx z => laurentDifference P B f S p hp0 hI hb w l r
    (fun a => ⟨cl a, cr a⟩) fl fr σ hs x hx z⟩

end Model

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
