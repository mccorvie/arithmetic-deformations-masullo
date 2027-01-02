module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Bound
public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Pair
import TauCeti.RingTheory.WittVector.Primitive.Quotient
import TauCeti.RingTheory.Huber.Pair.Complete
import TauCeti.RingTheory.Huber.Perfect

/-!
# The untilt of an Artin–Schreier algebra along a primitive element

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `(R, R⁺)` be a perfect
complete Tate–Huber pair of characteristic `p`, let `ξ ∈ 𝕎 R⁺` be primitive, and let `D` be an
`R`-algebra with basis the powers of `y`, where `y ^ p - y = b`. We prove that the untilt of
`(D, D⁺)` is finite étale over the untilt of `(R, R⁺)`, with basis the powers of `(δ y)♯`, once `δ`
clears the pole of `b` and `δ ^ (2 p)` divides `ξ₀`.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology WittVector
open scoped nonZeroDivisors

section Divisibility

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [CommRing K] [CharP K p] [PerfectRing K p]
  {ξ : WittVector p K} {ϖ : K}

/-- Divisibility by `[ϖ]` modulo `ξ` is divisibility by `ϖ` of the zeroth Witt coordinate. -/
theorem mk_dvd_iff (hξ : ξ.IsDistinguished) (h : ϖ ∣ ξ.coeff 0) (w : WittVector p K) :
    Ideal.Quotient.mk (Ideal.span {ξ}) (teichmuller p ϖ) ∣ Ideal.Quotient.mk (Ideal.span {ξ}) w ↔
      ϖ ∣ constantCoeff w := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    ← map_eq_zero_iff _ (hξ.quotientTeichmullerEquiv h).injective,
    hξ.quotientTeichmullerEquiv_mk_mk h, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    constantCoeff_apply]

end Divisibility

section Plus

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [IsTateRing R] {D : Type*} [CommRing D] [Algebra R D]
  [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [Module.Finite R D]
  [IsModuleTopology R D]

omit hp in
theorem algebraMap_mem_plus (P : Pair R) (D : Type*) [CommRing D] [Algebra R D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [Module.Finite R D]
    [IsModuleTopology R D] (x : R) (hx : x ∈ P.plus) :
    algebraMap R D x ∈ (P.finiteAlgebra D).plus := by
  have h := (Pair.finiteAlgebra.algebraHom P D).map_mem_plus x hx
  rwa [Pair.finiteAlgebra.algebraHom_toRingHom] at h

/-- The structure map on rings of integral elements. -/
@[expose] def plusMap (P : Pair R) (D : Type*) [CommRing D] [Algebra R D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [Module.Finite R D]
    [IsModuleTopology R D] : P.plus →+* (P.finiteAlgebra D).plus :=
  (algebraMap R D).restrict P.plus (P.finiteAlgebra D).plus (algebraMap_mem_plus P D)

variable {P : Pair R}

omit hp in
theorem continuous_plusMap : Continuous (plusMap P D) :=
  ((continuous_algebraMap R D).comp continuous_subtypeVal).subtype_mk _

/-- A primitive element stays primitive in the Witt vectors of `D⁺`. -/
theorem primitive_map {ξ : WittVector p P.plus} (hξ : ξ.IsPrimitive) :
    (WittVector.map (plusMap P D) ξ).IsPrimitive :=
  hξ.map continuous_plusMap

/-- The scaled root `z = δ y` lies in `D⁺`. -/
theorem scaled_mem_plus {b : R} {y : D} {δ : P.plus} (hy : y ^ p - y = algebraMap R D b) (hb : (δ : R) * b ∈ P.plus) :
    algebraMap R D δ * y ∈ (P.finiteAlgebra D).plus := by
  let Q := P.finiteAlgebra D
  have := Q.isRingOfIntegralElements.isIntegrallyClosedIn
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  let β : P.plus := δ ^ (p - 1) * ⟨(δ : R) * b, hb⟩
  have hint : IsIntegral Q.plus (algebraMap R D δ * y) := by
    refine ⟨Polynomial.X ^ p - (Polynomial.C (plusMap P D (δ ^ (p - 1))) * Polynomial.X +
      Polynomial.C (plusMap P D β)), Polynomial.monic_X_pow_sub ?_, ?_⟩
    · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by exact_mod_cast hp.out.one_lt)
      · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
      have h1 : algebraMap Q.plus D (plusMap P D (δ ^ (p - 1))) = algebraMap R D δ ^ (p - 1) := by
        rw [← map_pow]; rfl
      have h2 : algebraMap Q.plus D (plusMap P D β) =
          algebraMap R D δ ^ (p - 1) * (algebraMap R D δ * algebraMap R D b) := by
        rw [← map_pow, ← map_mul, ← map_mul]; rfl
      have h3 : algebraMap R D δ ^ p = algebraMap R D δ ^ (p - 1) * algebraMap R D δ := by
        rw [← pow_succ, hp1]
      rw [h1, h2, mul_pow, sub_eq_iff_eq_add.mp hy, h3]
      ring
  obtain ⟨x, hx⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  exact hx ▸ x.property

/-- The comap condition for `untilt.map`. -/
theorem span_le_comap (P : Pair R) (D : Type*) [CommRing D] [Algebra R D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [Module.Finite R D]
    [IsModuleTopology R D] (ξ : WittVector p P.plus) :
    Ideal.span {ξ} ≤ (Ideal.span {WittVector.map (plusMap P D) ξ}).comap
      (WittVector.map ((algebraMap R D).restrict P.plus (P.finiteAlgebra D).plus
        (algebraMap_mem_plus P D))) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  exact Ideal.mem_span_singleton_self _

end Plus

section Untilt

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [UniformSpace R]
  [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
  [CharP R p] [PerfectRing R p] {P : Pair R}

/-- The quotient of the Witt vectors by a primitive element is nonzero. -/
theorem quotient_nontrivial [Nontrivial R] {ξ : WittVector p P.plus}
    (hξ : ξ.IsPrimitive) : Nontrivial (WittVector p P.plus ⧸ Ideal.span {ξ}) := by
  have := IsUniform.of_perfectRing (R := R) p
  obtain ⟨ϖ, hϖ, hdvd⟩ := hξ.exists_isPseudoUniformizer_pow_dvd_coeff_zero
  refine not_subsingleton_iff_nontrivial.mp fun h => ?_
  have h1 : ϖ ∣ constantCoeff (1 : WittVector p P.plus) :=
    (mk_dvd_iff hξ.isDistinguished ((dvd_pow_self ϖ hp.out.ne_zero).trans hdvd) 1).mp
      ⟨0, Subsingleton.elim _ _⟩
  rw [map_one] at h1
  exact P.isRingOfIntegralElements.not_isUnit_of_isTopologicallyNilpotent
    hϖ.isTopologicallyNilpotent (isUnit_of_dvd_one h1)

variable {D : Type*} [CommRing D] [Algebra R D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D] [CharP D p]
  [PerfectRing D p] [Module.Finite R D] [IsModuleTopology R D]
  {ξ : WittVector p P.plus} {b : R} {y : D} {δ : P.plus} (e : Module.Basis (Fin p) R D)

/-- Paper: Sch1 Theorem 9.3; Complete Theorem I.3.5.3.2, pp. 103–104. **The untilt of an
Artin–Schreier algebra is finite étale.** The powers of `(δ y)♯` are a basis of the untilt of
`(D, D⁺)` over the untilt of `(R, R⁺)`, and the extension is étale. No almost purity theorem is
used. -/
theorem untilt_basis_etale [Nontrivial R] (hξ : ξ.IsPrimitive) (he : ∀ i, e i = y ^ (i : ℕ))
    (hy : y ^ p - y = algebraMap R D b) (hδ : IsPseudoUniformizer (δ : R))
    (hδξ : δ ^ (p + p) ∣ ξ.coeff 0) (hb : (δ : R) * b ∈ P.plus) :
    letI := (untilt.map (algebraMap R D) (algebraMap_mem_plus P D)
      (span_le_comap P D ξ)).toAlgebra
    (∃ E : Module.Basis (Fin p) (untilt p P (Ideal.span {ξ}))
        (untilt p (P.finiteAlgebra D) (Ideal.span {WittVector.map (plusMap P D) ξ})),
      ∀ i, E i = untilt.sharp p (P.finiteAlgebra D) _ (algebraMap R D δ * y) ^ (i : ℕ)) ∧
      Algebra.Etale (untilt p P (Ideal.span {ξ}))
        (untilt p (P.finiteAlgebra D) (Ideal.span {WittVector.map (plusMap P D) ξ})) := by
  let Q := P.finiteAlgebra D
  let f : P.plus →+* Q.plus := plusMap P D
  let ξ' : WittVector p Q.plus := WittVector.map f ξ
  have hξ' : ξ'.IsPrimitive := primitive_map hξ
  let A := WittVector p P.plus ⧸ Ideal.span {ξ}
  let B := WittVector p Q.plus ⧸ Ideal.span {ξ'}
  let S := untilt p P (Ideal.span {ξ})
  let T := untilt p Q (Ideal.span {ξ'})
  let algST : Algebra S T := (untilt.map (algebraMap R D) (algebraMap_mem_plus P D)
      (span_le_comap P D ξ)).toAlgebra
  let algAB : Algebra A B :=
    (Ideal.quotientMap (Ideal.span {ξ'}) (WittVector.map f) (span_le_comap P D ξ)).toAlgebra
  let algAT : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  have tow1 : IsScalarTower A B T := .of_algebraMap_eq fun _ => rfl
  have hAB (w : WittVector p P.plus) :
      algebraMap A B (Ideal.Quotient.mk _ w) = Ideal.Quotient.mk _ (WittVector.map f w) :=
    Ideal.quotientMap_mk
  have tow2 : IsScalarTower A S T := .of_algebraMap_eq fun x => by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (untilt.map_algebraMap (algebraMap R D) (algebraMap_mem_plus P D)
      (span_le_comap P D ξ) w).symm
  let δ' : Q.plus := f δ
  have hδ' : IsPseudoUniformizer (δ' : D) := hδ.map (continuous_algebraMap R D)
  let z : Q.plus := ⟨algebraMap R D δ * y, scaled_mem_plus hy hb⟩
  let d : A := Ideal.Quotient.mk _ (teichmuller p δ)
  let Z : B := Ideal.Quotient.mk _ (teichmuller p z)
  have hd' : algebraMap A B d = Ideal.Quotient.mk _ (teichmuller p δ') := by
    rw [hAB, WittVector.map_teichmuller]
  -- Divisibility in the two quotients is read off from the zeroth Witt coordinate.
  have hδξ' : δ' ^ (p + p) ∣ ξ'.coeff 0 := by
    rw [WittVector.map_coeff, ← map_pow]
    exact _root_.map_dvd f hδξ
  have hdvdA (n : ℕ) (hn : n ≤ p + p) (w : WittVector p P.plus) :
      d ^ n ∣ (Ideal.Quotient.mk _ w : A) ↔ δ ^ n ∣ constantCoeff w := by
    rw [← map_pow, ← map_pow]
    exact mk_dvd_iff hξ.isDistinguished ((pow_dvd_pow δ hn).trans hδξ) w
  have hdvdB (n : ℕ) (hn : n ≤ p + p) (w : WittVector p Q.plus) :
      algebraMap A B d ^ n ∣ (Ideal.Quotient.mk _ w : B) ↔ δ' ^ n ∣ constantCoeff w := by
    rw [hd', ← map_pow, ← map_pow]
    exact mk_dvd_iff hξ'.isDistinguished ((pow_dvd_pow δ' hn).trans hδξ') w
  have hcoef (w : WittVector p P.plus) :
      constantCoeff (WittVector.map f w) = f (constantCoeff w) := by
    rw [constantCoeff_apply, constantCoeff_apply, WittVector.map_coeff]
  have hteich (x : P.plus) : constantCoeff (teichmuller p x) = x := teichmuller_coeff_zero p x
  have hteich' (x : Q.plus) : constantCoeff (teichmuller p x) = x := teichmuller_coeff_zero p x
  have hsum (g : Fin p → Q.plus) : ((∑ i, g i : Q.plus) : D) = ∑ i, (g i : D) :=
    map_sum Q.plus.subtype _ _
  -- The bound on denominators, inside `D⁺`.
  have hbound (t : Q.plus) : ∃ r : Fin p → P.plus,
      δ' ^ p * t = ∑ i, f (r i) * z ^ (i : ℕ) := by
    obtain ⟨r, hr⟩ := exists_coefficients e he hy hδ hb
      (Q.isRingOfIntegralElements.isPowerBounded_of_mem t.property)
    refine ⟨r, Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_pow, hsum]
    exact hr
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hple : p ≤ p + p := Nat.le_add_right _ _
  have _ : IsLocalization.Away d S := untilt.isLocalizationAway hδ
  have _ : IsLocalization.Away (algebraMap A B d) T := by
    rw [hd']; exact untilt.isLocalizationAway hδ'
  have _ : IsAdicComplete (Ideal.span {d}) A := untilt.isAdicComplete_quotient hξ hδ
  have _ : IsAdicComplete (Ideal.span {algebraMap A B d}) B := by
    rw [hd']; exact untilt.isAdicComplete_quotient hξ' hδ'
  have _ : Nontrivial A := quotient_nontrivial hξ
  have _ : Nontrivial S := (untilt.algebraMap_injective hξ).nontrivial
  have hreg : algebraMap A B d ∈ B⁰ := by
    rw [hd']; exact untilt.mk_teichmuller_mem_nonZeroDivisors hξ' hδ'
  have hcomb (w : Fin p → WittVector p P.plus) :
      combination Z (fun i => (Ideal.Quotient.mk _ (w i) : A)) =
        Ideal.Quotient.mk _ (∑ i, WittVector.map f (w i) * teichmuller p z ^ (i : ℕ)) := by
    rw [combination, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hAB, map_mul, map_pow]
  have key := exists_basis_etale (A := A) (B := B) (S := S) (T := T) (d := d) (Z := Z) (p := p)
    hreg ?_ ?_ ?_ (Ideal.Quotient.mk _ (teichmuller p (δ ^ (p - 1) * ⟨(δ : R) * b, hb⟩))) ?_
  · obtain ⟨⟨E, hE⟩, het⟩ := key
    refine ⟨⟨E, fun i => (hE i).trans ?_⟩, het⟩
    congr 1
    exact (untilt.sharp_apply (J := Ideal.span {ξ'}) z).symm
  · rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {ξ})), hdvdA p hple, map_natCast,
      CharP.cast_eq_zero]
    exact dvd_zero _
  · intro x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r, hr⟩ := hbound (constantCoeff w)
    have h0 : algebraMap A B d ^ (p + p) ∣ (Ideal.Quotient.mk _ (teichmuller p δ' ^ p * w -
        ∑ i, WittVector.map f (teichmuller p (r i)) * teichmuller p z ^ (i : ℕ)) : B) := by
      rw [hdvdB _ le_rfl, map_sub, map_mul, map_pow, hteich', map_sum]
      simp only [map_mul, map_pow, hcoef, hteich, hteich']
      rw [hr, sub_self]
      exact dvd_zero _
    obtain ⟨x', hx'⟩ := h0
    refine ⟨fun i => Ideal.Quotient.mk _ (teichmuller p (r i)), algebraMap A B d ^ (p - 1) * x', ?_⟩
    rw [map_sub, map_mul, map_pow, ← hd', sub_eq_iff_eq_add] at hx'
    rw [hcomb, map_pow, hx', pow_add]
    have h1 : algebraMap A B d ^ p = algebraMap A B d ^ (p - 1) * algebraMap A B d := by
      rw [← pow_succ, hp1]
    rw [h1]
    ring
  · intro m hm i
    choose w hw using fun i => Ideal.Quotient.mk_surjective (m i)
    obtain rfl : (fun i => (Ideal.Quotient.mk _ (w i) : A)) = m := funext hw
    rw [hcomb, ← pow_succ, map_pow, hdvdB (p + 1) (Nat.add_le_add_left hp.out.one_le p), map_sum]
      at hm
    simp only [map_mul, map_pow, hcoef, hteich'] at hm
    obtain ⟨t, ht⟩ := hm
    obtain ⟨r, hr⟩ := hbound t
    have h1 : ∑ i, f (constantCoeff (w i) - δ * r i) * z ^ (i : ℕ) = 0 := by
      simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc]
      rw [ht, ← Finset.mul_sum, ← hr, pow_succ]
      ring
    have h2 : ∑ i, (((constantCoeff (w i) - δ * r i : P.plus) : R) * (δ : R) ^ (i : ℕ)) • e i =
        0 := by
      have h3 := congrArg (Subtype.val : Q.plus → D) h1
      rw [hsum] at h3
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h3
      rw [he, Algebra.smul_def, map_mul, map_pow, mul_assoc, ← mul_pow]
      rfl
    have h4 := Fintype.linearIndependent_iff.mp e.linearIndependent _ h2 i
    have h5 := Subtype.ext (((hδ.isUnit.pow (i : ℕ)).mul_left_eq_zero).mp h4)
      (a2 := (0 : P.plus))
    have h6 := hdvdA 1 (hp.out.one_le.trans hple) (w i)
    rw [pow_one, pow_one] at h6
    exact h6.mpr ⟨r i, sub_eq_zero.mp h5⟩
  · have hE : Z ^ p - algebraMap A B (d ^ (p - 1)) * Z - algebraMap A B (Ideal.Quotient.mk _
        (teichmuller p (δ ^ (p - 1) * ⟨(δ : R) * b, hb⟩))) =
        Ideal.Quotient.mk _ (teichmuller p z ^ p - teichmuller p δ' ^ (p - 1) * teichmuller p z -
          WittVector.map f (teichmuller p (δ ^ (p - 1) * ⟨(δ : R) * b, hb⟩))) := by
      rw [hAB, map_sub, map_sub, map_mul (Ideal.Quotient.mk (Ideal.span {ξ'})) (_ ^ (p - 1)),
        map_pow (algebraMap A B), hd', map_pow (Ideal.Quotient.mk (Ideal.span {ξ'})),
        map_pow (Ideal.Quotient.mk (Ideal.span {ξ'}))]
    rw [hE, ← pow_add, map_pow, hdvdB _ le_rfl]
    simp only [map_sub, map_mul, map_pow, hcoef, hteich, hteich']
    convert dvd_zero _
    apply Subtype.ext
    have h3 : algebraMap R D δ ^ p = algebraMap R D δ ^ (p - 1) * algebraMap R D δ := by
      rw [← pow_succ, hp1]
    change (algebraMap R D δ * y) ^ p - algebraMap R D δ ^ (p - 1) * (algebraMap R D δ * y) -
      algebraMap R D δ ^ (p - 1) * algebraMap R D ((δ : R) * b) = 0
    rw [mul_pow, sub_eq_iff_eq_add.mp hy, h3, map_mul]
    ring

end Untilt

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
