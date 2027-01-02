module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulSeparated_Coefficient
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedWeights
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Coefficients
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.Perfectoid.IsAlgClosed
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-!
# The integral summand over a principal open is topologically free

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2 and Lemma 9.13, pp. 76–77. Let `f` be an
arbitrary function in `𝒪_C ⊗ R` and `x` a lift of `f` to the framed period algebra. We show that the
integral summand `LiftAway I x` is topologically free over `𝔸_inf(𝒪_C)`. BMS use this over `R`, where
freeness comes from a basis of `R / p`. Over `D(f)` we use in addition that `𝒪_C / p` contains a field of
representatives.

* `summand_basis` is topological freeness.
* `summand_coefficients` are the conditions on `μ` used for the Koszul complexes.
* `summandQuotient`, `summandQuotient_regular`, `summandQuotient_complete`: for every divisor `s` of `μ`
  the quotient of the integral summand by `s` is `p`-regular and `p`-adically complete.

The case in which the localized limit is zero is included.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid LocalizedTower AOmega
open AOmega.FormalLeg EnlargedKummer Masullo.ADI.Scholze AOmega.ModMuBypass
open scoped TensorProduct NormedField Valued Polynomial

section Lift

variable {k : Type} [CommRing k] {I : Ideal k}

/-- The reduction of the `I`-completion of `(k ⊗ R)[1/x]` is a localization of `(k ⧸ I) ⊗ R`. -/
private theorem awayFibre (fg : I.FG) (R : Type) [CommRing R]
    (x : AdicCompletion (I.map (algebraMap k (k ⊗[ℤ] R))) (k ⊗[ℤ] R)) :
    ∃ (f : (k ⧸ I) ⊗[ℤ] R) (t : LiftAway I x →ₗ[k] Localization.Away f), Function.Surjective t ∧
      ∀ y, t y = 0 ↔ y ∈ I • (⊤ : Submodule k (LiftAway I x)) := by
  let J := I.map (algebraMap k (k ⊗[ℤ] R))
  let M := AdicCompletion J (k ⊗[ℤ] R)
  let e := Algebra.TensorProduct.quotientTensorEquiv (R := ℤ) k R k I
  let r : M →ₐ[k] (k ⧸ I) ⊗[ℤ] R :=
    e.symm.toAlgHom.comp ((AdicCompletion.evalOneₐ J).restrictScalars k)
  have hr : Function.Surjective r := e.symm.surjective.comp (AdicCompletion.evalOneₐ_surjective J)
  have kr (y : M) : r y = 0 ↔ y ∈ I • (⊤ : Submodule k M) := by
    change e.symm (AdicCompletion.evalOneₐ J y) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective, Ideal.smul_top_eq_map]
    change y ∈ RingHom.ker (AdicCompletion.evalOneₐ J).toRingHom ↔ _
    rw [AdicCompletion.ker_evalOneₐ_eq_map J (fg.map _), Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
    rfl
  let E := Localization.Away (r x)
  let l := IsScalarTower.toAlgHom k ((k ⧸ I) ⊗[ℤ] R) E
  have hI : I.map (algebraMap k E) = ⊥ := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro a ha
    have h₀ : algebraMap k ((k ⧸ I) ⊗[ℤ] R) a = 0 := by
      refine (AlgHom.commutes r a).symm.trans ((kr _).mpr ?_)
      rw [Ideal.smul_top_eq_map]
      exact Ideal.mem_map_of_mem _ ha
    exact (IsScalarTower.algebraMap_apply k ((k ⧸ I) ⊗[ℤ] R) E a).trans
      ((congrArg (algebraMap ((k ⧸ I) ⊗[ℤ] R) E) h₀).trans (map_zero _))
  have : IsAdicComplete I E := by
    apply (IsAdicComplete.map_algebraMap_iff (S := E) I E).mp
    rw [hI]; infer_instance
  let t : LiftAway I x →ₐ[k] E :=
    liftAwayDescAlg (l.comp r) (IsLocalization.Away.algebraMap_isUnit (S := E) (r x))
  have ht (y : M) : t (toLiftAway I x y) = l (r y) := liftAwayDescAlg_apply _ _ y
  refine ⟨r x, t.toLinearMap, ?_, ?_⟩
  · refine residue_surjective (r := r.toRingHom) hr (l := l.toRingHom) (r₁ := t.toRingHom) ?_ ht
    intro z
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (r x) z
    exact ⟨n, a, (congrArg (z * ·) (map_pow l (r x) n).symm).trans
      ((congrArg (z * ·) (map_pow (algebraMap _ E) (r x) n)).trans ha)⟩
  · refine residue_kernel (r := r.toRingHom) fg (fun y => (kr y).mp) (l := l.toRingHom) ?_
      (r₁ := t.toRingHom) ?_ ht
    · intro a ha
      obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (.powers (r x)) E a).mp ha
      exact ⟨n, h⟩
    · intro y hy
      rw [Ideal.smul_top_eq_map] at hy
      have h := Ideal.mem_map_of_mem t.toRingHom hy
      rw [Ideal.map_map] at h
      have e : t.toRingHom.comp (algebraMap k (LiftAway I x)) = algebraMap k E :=
        RingHom.ext t.commutes
      rw [e, hI] at h
      exact h

/-- Lift a basis of the reduction. -/
private theorem liftBasis (fg : I.FG) [IsAdicComplete I k] (a b : k) (he : I = span {a, b})
    (R : Type) [CommRing R] (x : AdicCompletion (I.map (algebraMap k (k ⊗[ℤ] R))) (k ⊗[ℤ] R))
    (hF : ∀ f : (k ⧸ I) ⊗[ℤ] R, Module.Free (k ⧸ I) (Localization.Away f))
    (rel : ∀ y z : LiftAway I x, a • y + b • z = 0 → ∃ w, y = b • w ∧ z = -(a • w)) :
    ∃ J : Type, Nonempty (LiftAway I x ≃ₗ[k] adicRestrictedSum I J k) := by
  have := liftAway_complete x fg
  obtain ⟨f, t, ht, kt⟩ := awayFibre fg R x
  have := hF f
  let v := Module.Free.chooseBasis (k ⧸ I) (Localization.Away f)
  choose y hy using fun i => ht (v i)
  let u := fun i => LinearMap.toSpanSingleton k (LiftAway I x) (y i)
  have hb := FrameLift.expansion_bijective fg a b he rel u (Ideal.Quotient.mk I).toAddMonoidHom
    Ideal.Quotient.mk_surjective (by
      intro z
      rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
      exact Ideal.Quotient.eq_zero_iff_mem)
    (v.repr.toLinearMap.toAddMonoidHom.comp t.toAddMonoidHom)
    (by
      intro z
      change v.repr (t z) = 0 ↔ _
      rw [map_eq_zero_iff _ v.repr.injective, kt])
    (by
      intro i z
      change v.repr (t (z • y i)) = Finsupp.single i (Ideal.Quotient.mk I z)
      rw [map_smul, hy, ← IsScalarTower.algebraMap_smul (k ⧸ I) z, map_smul,
        Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl)
  exact ⟨_, ⟨(LinearEquiv.ofBijective _ hb).symm.trans (FrameLift.series fg)⟩⟩

end Lift

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic localWittAlgebra

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "N" => LiftAway I
local notation "θ" => WittVector.fontaineTheta O q

section Base

private theorem integer_dvd (x y : O) : x ∣ y ↔ ‖(y : c.C)‖ ≤ ‖(x : c.C)‖ := by
  rw [(Valuation.integer.integers (NormedField.valuation (K := c.C))).dvd_iff_le]
  rfl

private theorem integer_pow (x : O) (hx : ¬ IsUnit x) : ∃ n : ℕ, (q : O) ∣ x ^ n := by
  have h1 : ‖(x : c.C)‖ < 1 := by
    refine lt_of_le_of_ne ((Valued.integer.mem_iff).mp x.2) fun h => hx ?_
    rw [isUnit_iff_dvd_one, integer_dvd, Subring.coe_one, norm_one]
    exact h.ge
  have hq : 0 < ‖((q : O) : c.C)‖ := by
    rw [norm_pos_iff, Subring.coe_natCast, ← map_natCast (algebraMap ℚ_[q] c.C)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hq h1
  refine ⟨n, ?_⟩
  rw [integer_dvd, Subring.coe_pow, norm_pow]
  exact hn.le

private theorem integer_split (P : O[X]) (hP : P.Monic) :
    ∃ s : Multiset O, P = (s.map fun r => Polynomial.X - Polynomial.C r).prod := by
  have hv := Valuation.integer.integers (NormedField.valuation (K := c.C))
  have : IsIntegrallyClosed O := hv.isIntegrallyClosed
  have hf := hv.1
  let i := algebraMap O c.C
  have hr : ∀ z ∈ (P.map i).roots, ∃ r, i r = z := by
    intro z hz
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨P, hP, ?_⟩
    rw [← Polynomial.eval_map]
    exact (Polynomial.mem_roots'.mp hz).2
  obtain ⟨s, hs⟩ : ∃ s : Multiset O, s.map i = (P.map i).roots := by
    choose! r hr using hr
    refine ⟨(P.map i).roots.map r, ?_⟩
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun z hz => hr z hz).trans (Multiset.map_id _)
  refine ⟨s, Polynomial.map_injective i hf ?_⟩
  rw [(IsAlgClosed.splits (P.map i)).eq_prod_roots, (hP.map i).leadingCoeff, map_one, one_mul,
    ← hs, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => by simp)

private theorem quotientMap [PeriodPair c] : ∃ π : O →+* W₀ ⧸ I, Function.Surjective π := by
  have hl : ∀ a ∈ RingHom.ker θ, Ideal.Quotient.mk I a = 0 := by
    rw [PeriodPair.kernel (c := c)]
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) ha)
  refine ⟨(Ideal.Quotient.lift _ (Ideal.Quotient.mk I) hl).comp
    (RingHom.quotientKerEquivOfSurjective (PeriodPair.onto (c := c))).symm.toRingHom, ?_⟩
  exact (Ideal.Quotient.lift_surjective_of_surjective _ hl Ideal.Quotient.mk_surjective).comp
    (RingHom.quotientKerEquivOfSurjective (PeriodPair.onto (c := c))).symm.surjective

private theorem quotient_away_free [PeriodPair c] (f : (W₀ ⧸ I) ⊗[ℤ] R) :
    Module.Free (W₀ ⧸ I) (Localization.Away f) := by
  rcases subsingleton_or_nontrivial (W₀ ⧸ I) with h | h
  · exact Module.Free.of_subsingleton' _ _
  obtain ⟨π, hπ⟩ := quotientMap c
  have h0 : ((q : ℕ) : W₀ ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert ..))
  obtain ⟨L, hL, hL'⟩ := exists_coefficientField q hp.out h0 (A := W₀ ⧸ I) (fun a => by
      obtain ⟨a, rfl⟩ := hπ a
      by_cases ha : IsUnit a
      · exact .inl (ha.map π)
      · obtain ⟨n, b, hb⟩ := integer_pow c a ha
        exact .inr ⟨n, by rw [← map_pow, hb, map_mul, map_natCast, h0, zero_mul]⟩)
    (fun P hP => by
      obtain ⟨P', rfl, -, hP'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
        ((Polynomial.mem_lifts _).mpr (Polynomial.map_surjective π hπ P)) hP
      obtain ⟨s, rfl⟩ := integer_split c P' hP'
      refine ⟨s.map π, ?_⟩
      rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => by simp))
  exact away_free L hL hL' R f

private theorem baseComplete [PeriodPair c] : IsAdicComplete I W₀ := by
  have : IsPerfectoidTateRing q c.C := by
    apply isPerfectoidTateRing_of_isAlgClosed
    rw [← map_natCast (algebraMap ℚ_[q] c.C), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have : IsIntegralPerfectoid q O :=
    (Huber.isRingOfIntegralElements_integer c.C).isIntegralPerfectoid
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero (PeriodPair.kernel (c := c))
  exact WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := c.ξ.coeff 0)
    (by rw [WittVector.coeff_p_zero]; exact dvd_zero _) dvd_rfl

/-- The prime `p` lies in the ideal `(p, ξ)`. -/
theorem summandIdeal_prime : (q : W₀) ∈ I := Ideal.subset_span (Set.mem_insert ..)

/-- Modulo `p` and `μ` the ideal `(p, ξ)` is nilpotent. -/
theorem summandIdeal_bound : I ^ 3 ≤ Ideal.span {(q : W₀)} ⊔ Ideal.span {μ} := by
  rw [Ideal.span_insert, ← frameXi]
  exact cyclotomic_ideal_pow_le c

end Base

section Summand

variable {f : 𝒪[Cyclo.C c] ⊗[ℤ] R}
  {x : AdicCompletion (Ideal.map (algebraMap (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R))
      (Ideal.span {((p : ℕ) : WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p)), Cyclo.ξ c}))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R)}

/-- The integral summand is derived `p`-complete. -/
theorem summand_derivedComplete (x : M) :
    IsDerivedComplete (Ideal.span {(q : W₀)}) (N x) := by
  have := summand_complete c x
  exact (IsDerivedComplete.of_isAdicComplete («I» := I) («M» := N x)).of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (summandIdeal_prime c))

variable [PeriodPair c]

private theorem relation_of_nonunit
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
    (h : IsLift c F x f) (y z : N x) (e : (q : W₀) • y + c.ξ • z = 0) :
    ∃ w, y = c.ξ • w ∧ z = -((q : W₀) • w) := by
  let P := localCoordinate c F h (origin q F.d)
  have hP (y : N x) : P (summandToWitt c F h y) = y := localCoordinate_origin c F h y
  obtain ⟨v, hy, hz⟩ := localWitt_relation c F f (summandToWitt c F h y) (summandToWitt c F h z)
    (by rw [← map_smul, ← map_smul, ← map_add, e, map_zero])
  exact ⟨P v, by rw [← map_smul, ← hy, hP], by rw [← map_smul, ← map_neg, ← hz, hP]⟩

/-- The Koszul relations of `p` and `ξ` on the integral summand over `D(f)` are trivial. -/
theorem summand_koszul_relation (h : IsLift c F x f) (y z : N x) (e : (q : W₀) • y + c.ξ • z = 0) :
    ∃ w, y = c.ξ • w ∧ z = -((q : W₀) • w) := by
  rcases localized_zero_or_nonunit c F f with h₀ | h₀
  · have := summand_empty c F h
    exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · exact relation_of_nonunit c F h y z e

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 9.13, pp. 76–77. The integral summand
over every principal open `D(f)` is topologically free over `𝔸_inf(𝒪_C)`. The function `f` in
`𝒪_C ⊗ R` is arbitrary. -/
theorem summand_basis (h : IsLift c F x f) :
    ∃ J : Type, Nonempty (N x ≃ₗ[W₀] adicRestrictedSum I J W₀) :=
  have := baseComplete c
  liftBasis (frameIdeal_fg c) (q : W₀) c.ξ rfl R x (quotient_away_free c) (summand_koszul_relation c F h)

/-- Paper: BMS Lemma 9.13, p. 77. On the integral summand over every principal open `μ` is regular,
the submodule generated by `μ` is the intersection of those generated by the divided factors, and it
is saturated for `p`. -/
theorem summand_coefficients (h : IsLift c F x f) : DividedCoefficients c (N x) := by
  obtain ⟨J, ⟨e⟩⟩ := summand_basis c F h
  exact DividedCoefficients.of_equiv c ((dividedCoefficients_ainf c).restricted c I
    (summandIdeal_prime c) (frameMu c) ⟨3, summandIdeal_bound c⟩ J) e

/-- Paper: BMS Lemma 9.13, p. 77. Let `s` be a divisor of `μ`. The quotient of the integral summand
by `s` is `p`-regular, `p`-adically complete, and has no simultaneous torsion. This holds over every
principal open. -/
theorem summandQuotient (h : IsLift c F x f) (s : W₀) (hs : s ∣ μ) :
    IsSMulRegular (QuotSMulTop s (N x)) (q : W₀) ∧
      IsAdicComplete (Ideal.span {(q : W₀)}) (QuotSMulTop s (N x)) ∧
        NoSimultaneousTorsion c (QuotSMulTop s (N x)) :=
  factorQuotient c (summand_coefficients c F h) (summand_derivedComplete c x) s hs

/-- Multiplication by `p` is injective on the quotient of the integral summand by a divisor of
`μ`. -/
theorem summandQuotient_regular (h : IsLift c F x f) (s : W₀) (hs : s ∣ μ) :
    IsSMulRegular (QuotSMulTop s (N x)) (q : W₀) := (summandQuotient c F h s hs).1

/-- The quotient of the integral summand by a divisor of `μ` is `p`-adically complete. -/
theorem summandQuotient_complete (h : IsLift c F x f) (s : W₀) (hs : s ∣ μ) :
    IsAdicComplete (Ideal.span {(q : W₀)}) (QuotSMulTop s (N x)) := (summandQuotient c F h s hs).2.1

end Summand

end Masullo.Foundations.PrismaticSite.LocalizedWeights
