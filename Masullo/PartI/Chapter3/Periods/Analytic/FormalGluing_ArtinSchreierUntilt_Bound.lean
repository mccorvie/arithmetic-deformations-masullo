module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Cover
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Lift
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Basic
public import Mathlib.Algebra.CharP.Subring

/-!
# Denominators of integral elements in an Artin–Schreier algebra

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `(R, R⁺)` be a perfect
Tate–Huber pair of characteristic `p`, and let `D` be an algebra with basis the powers of a solution
`y` of `y ^ p - y = b`. If `δ ∈ R⁺` is a pseudouniformizer with `δ b ∈ R⁺`, put `z = δ y`. We prove
that `δ ^ p t` is a combination of `1, …, z ^ (p - 1)` with coefficients in `R⁺` for every
power-bounded `t ∈ D` (`exists_coefficients`).

This bound replaces almost purity. In characteristic `p` it follows from perfectness: a large
`p ^ k`-th power of `δ t` has integral coefficients, and we take `p ^ k`-th roots. By
`Cover.exists_root_basis` and `exists_small_pole` the element `δ` can be any small root of a given
pseudouniformizer, for arbitrary `a ∈ R`.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open TauCeti TauCeti.Huber Filter Topology

section SmallPole

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [IsTateRing R] [CharP R p] [PerfectRing R p] {P : Pair R}

/-- Paper: Sch1 Theorem 9.3. The pole of a general `a ∈ R` becomes small after replacing `a` by
`a ^ (1 / p ^ k)`: there is a pseudouniformizer `δ` with `δ ^ (2 p) ∣ ξ₀` which clears it. -/
theorem exists_small_pole {ξ : WittVector p P.plus} (hξ : ξ.IsPrimitive) (a : R) :
    ∃ (k : ℕ) (δ : P.plus), IsPseudoUniformizer (δ : R) ∧ δ ^ (p + p) ∣ ξ.coeff 0 ∧
      (δ : R) * (iterateFrobeniusEquiv R p k).symm a ∈ P.plus := by
  obtain ⟨ϖ, hϖ, hdvd⟩ := hξ.exists_isPseudoUniformizer_pow_dvd_coeff_zero
  obtain ⟨N, hN⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent
    (P.isRingOfIntegralElements.isOpen.mem_nhds P.plus.zero_mem) a
  have hp0 := hp.out.ne_zero
  let δ : P.plus := (frobeniusEquiv P.plus p).symm ϖ
  have hδ : δ ^ p = ϖ := frobeniusEquiv_symm_pow_p P.plus p ϖ
  have hδR : (δ : R) ^ p = ϖ := by rw [← Subring.coe_pow, hδ]
  refine ⟨N + 1, δ, ?_, ?_, ?_⟩
  · exact isPseudoUniformizer_iff.mpr ⟨(isUnit_pow_iff hp0).mp (hδR ▸ hϖ.isUnit),
      (isTopologicallyNilpotent_pow_iff hp0).mp (hδR ▸ hϖ.isTopologicallyNilpotent)⟩
  · refine dvd_trans ?_ hdvd
    rw [pow_add, hδ, ← sq]
    exact pow_dvd_pow _ hp.out.two_le
  · refine P.isRingOfIntegralElements.mem_of_pow_mem (pow_pos hp.out.pos (N + 1)) ?_
    rw [mul_pow, ← iterateFrobeniusEquiv_def R p (N + 1) ((iterateFrobeniusEquiv R p (N + 1)).symm a),
      RingEquiv.apply_symm_apply, pow_succ', pow_mul, hδR,
      ← Nat.sub_add_cancel (Nat.lt_pow_self (n := N) hp.out.one_lt).le, pow_add, mul_assoc,
      mul_comm _ a]
    exact P.plus.mul_mem (P.plus.pow_mem ϖ.property _) hN

end SmallPole

section Bound

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [IsTateRing R] [CharP R p] [PerfectRing R p] {P : Pair R}
  {D : Type*} [CommRing D] [Algebra R D] [CharP D p] [PerfectRing D p] {b : R} {y : D}
  {δ : P.plus}

omit [CharP R p] [PerfectRing R p] hp [IsTateRing R] [IsTopologicalRing R] in
private theorem plus_smul {S : Subring R} (c : S) (x : D) : c • x = algebraMap R D c * x :=
  Algebra.smul_def (R := R) (c : R) x

omit [CharP R p] [PerfectRing R p] [PerfectRing D p] in
/-- The span of the powers of `z = δ y` is stable under multiplication by `z`. -/
private theorem mul_mem_span (hy : y ^ p - y = algebraMap R D b) (hb : (δ : R) * b ∈ P.plus)
    {x : D} (hx : x ∈ Submodule.span P.plus
      (Set.range fun i : Fin p => (algebraMap R D δ * y) ^ (i : ℕ))) :
    (algebraMap R D δ * y) * x ∈ Submodule.span P.plus
      (Set.range fun i : Fin p => (algebraMap R D δ * y) ^ (i : ℕ)) := by
  set z := algebraMap R D δ * y with hz
  have hmem (i : ℕ) (hi : i < p) : z ^ i ∈ Submodule.span P.plus
      (Set.range fun i : Fin p => z ^ (i : ℕ)) := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add x x' _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul a x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp only
    rw [← pow_succ']
    obtain hi | hi := Nat.lt_or_ge ((i : ℕ) + 1) p
    · exact hmem _ hi
    · have hip : (i : ℕ) + 1 = p := le_antisymm i.isLt hi
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
      have e : z ^ ((i : ℕ) + 1) = (δ ^ (p - 1)) • z ^ 1 +
          (δ ^ (p - 1) * ⟨(δ : R) * b, hb⟩ : P.plus) • z ^ 0 := by
        have h1 : algebraMap R D δ ^ p = algebraMap R D δ ^ (p - 1) * algebraMap R D δ := by
          rw [← pow_succ, hp1]
        rw [hip, hz, mul_pow, sub_eq_iff_eq_add.mp hy, plus_smul, plus_smul]
        simp only [Subring.coe_mul, Subring.coe_pow,
          map_mul, map_pow, pow_one, pow_zero, mul_one, h1]
        ring
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ (hmem 1 hp.out.one_lt))
        (Submodule.smul_mem _ _ (hmem 0 hp.out.pos))

omit [CharP R p] [PerfectRing R p] [PerfectRing D p] in
private theorem sub_pow_mem_span (hy : y ^ p - y = algebraMap R D b)
    (hb : (δ : R) * b ∈ P.plus) (c : P.plus) (n : ℕ) :
    (algebraMap R D δ * y - algebraMap R D c) ^ n ∈ Submodule.span P.plus
      (Set.range fun i : Fin p => (algebraMap R D δ * y) ^ (i : ℕ)) := by
  induction n with
  | zero => exact Submodule.subset_span ⟨⟨0, hp.out.pos⟩, by simp only [pow_zero]⟩
  | succ n ih =>
    rw [pow_succ', sub_mul]
    refine sub_mem (mul_mem_span hy hb ih) ?_
    rw [← plus_smul c]
    exact Submodule.smul_mem _ c ih

omit [CharP R p] [PerfectRing R p] [PerfectRing D p] in
private theorem root_pow (hy : y ^ p - y = algebraMap R D b) (k : ℕ) :
    y ^ p ^ k = y + algebraMap R D (∑ j ∈ Finset.range k, b ^ p ^ j) := by
  induction k with
  | zero => rw [pow_zero, pow_one, Finset.sum_range_zero, map_zero, add_zero]
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, sub_eq_iff_eq_add.mp hy, Finset.sum_range_succ',
      map_sum, map_add, map_sum, sum_pow_char, pow_zero, pow_one]
    simp only [← map_pow, ← pow_mul, ← pow_succ]
    ring

variable [TopologicalSpace D] [IsTopologicalRing D] [IsModuleTopology R D]
  (e : Module.Basis (Fin p) R D)

/-- Paper: Sch1 Theorem 9.3. **The characteristic-`p` replacement for almost purity.** For every
power-bounded `t`, the element `δ ^ p t` has coefficients in `R⁺` in terms of the powers of
`z = δ y`. The exponent `p` does not depend on `t`, and `δ` may be chosen arbitrarily small. -/
theorem exists_coefficients (he : ∀ i, e i = y ^ (i : ℕ)) (hy : y ^ p - y = algebraMap R D b)
    (hδ : IsPseudoUniformizer (δ : R)) (hb : (δ : R) * b ∈ P.plus) {t : D}
    (ht : IsPowerBounded t) :
    ∃ r : Fin p → P.plus, algebraMap R D (δ : R) ^ p * t =
      ∑ i, algebraMap R D (r i) * (algebraMap R D δ * y) ^ (i : ℕ) := by
  have hint := P.isRingOfIntegralElements
  let u : Rˣ := hδ.isUnit.unit
  have hu : (u : R) = δ := hδ.isUnit.unit_spec
  -- A large power of `δ t` has coefficients in `R⁺`.
  have hcont (i : Fin p) : Continuous fun x : D => (↑u⁻¹ : R) ^ (i : ℕ) * e.equivFun x i :=
    continuous_const.mul ((continuous_apply i).comp
      (IsModuleTopology.continuous_of_linearMap e.equivFun.toLinearMap))
  have hnil : IsTopologicallyNilpotent (algebraMap R D δ * t) := by
    rw [mul_comm]
    exact ht.isTopologicallyNilpotent_mul
      (hδ.isTopologicallyNilpotent.map (continuous_algebraMap R D))
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i : Fin p,
      (↑u⁻¹ : R) ^ (i : ℕ) * e.equivFun ((algebraMap R D δ * t) ^ n) i ∈ P.plus := by
    refine eventually_all.mpr fun i => ?_
    refine (((hcont i).tendsto 0).comp hnil).eventually_mem (hint.isOpen.mem_nhds ?_)
    rw [map_zero, Pi.zero_apply, mul_zero]
    exact P.plus.zero_mem
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually hev).exists
  let w (i : Fin p) : P.plus := ⟨_, hk i⟩
  have hw : (algebraMap R D δ * t) ^ p ^ k =
      ∑ i, algebraMap R D (w i) * (algebraMap R D δ * y) ^ (i : ℕ) := by
    conv_lhs => rw [← e.sum_equivFun ((algebraMap R D δ * t) ^ p ^ k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hui : (↑u⁻¹ : R) ^ (i : ℕ) * (δ : R) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, ← hu, Units.inv_mul, one_pow]
    rw [he, Algebra.smul_def, mul_pow (algebraMap R D δ) y, ← mul_assoc, ← map_pow (algebraMap R D),
      ← map_mul (algebraMap R D)]
    congr 2
    change _ = (↑u⁻¹ : R) ^ (i : ℕ) * _ * (δ : R) ^ (i : ℕ)
    rw [mul_right_comm, hui, one_mul]
  -- Take `p ^ k`-th roots.
  let ρ (x : P.plus) : P.plus := (iterateFrobeniusEquiv P.plus p k).symm x
  have hρ (x : P.plus) : algebraMap R D (ρ x) ^ p ^ k = algebraMap R D x := by
    rw [← map_pow, ← Subring.coe_pow, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  let s : R := (iterateFrobeniusEquiv R p k).symm (∑ j ∈ Finset.range k, b ^ p ^ j)
  have hs : s ^ p ^ k = ∑ j ∈ Finset.range k, b ^ p ^ j := by
    rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  have hsP : (δ : R) * s ∈ P.plus := by
    refine hint.mem_of_pow_mem (pow_pos hp.out.pos k) ?_
    rw [mul_pow, hs, Finset.mul_sum]
    refine P.plus.sum_mem fun j hj => ?_
    have hjk : p ^ j ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos (Finset.mem_range.mp hj).le
    rw [← Nat.sub_add_cancel hjk, pow_add, mul_assoc, ← mul_pow]
    exact P.plus.mul_mem (P.plus.pow_mem δ.property _) (P.plus.pow_mem hb _)
  have hroot : (y - algebraMap R D s) ^ p ^ k = y := by
    rw [sub_pow_char_pow, root_pow hy, ← map_pow, hs, add_sub_cancel_right]
  have hfrob : algebraMap R D δ * t =
      ∑ i, algebraMap R D (ρ (w i)) * (algebraMap R D (ρ δ) * (y - algebraMap R D s)) ^ (i : ℕ) := by
    apply (iterateFrobeniusEquiv D p k).injective
    rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, hw, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [mul_pow, hρ, ← pow_mul, mul_comm (i : ℕ), pow_mul, mul_pow, hρ, hroot]
  have hmem : algebraMap R D (δ : R) ^ p * t ∈ Submodule.span P.plus
      (Set.range fun i : Fin p => (algebraMap R D δ * y) ^ (i : ℕ)) := by
    have e1 : algebraMap R D (δ : R) ^ p * t = ∑ i : Fin p,
        (δ ^ (p - 1 - (i : ℕ)) * ρ (w i) * ρ δ ^ (i : ℕ) : P.plus) •
          (algebraMap R D δ * y - algebraMap R D (⟨(δ : R) * s, hsP⟩ : P.plus)) ^ (i : ℕ) := by
      have hp1 : p = p - 1 + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
      conv_lhs => rw [hp1, pow_succ, mul_assoc, hfrob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : p - 1 = p - 1 - (i : ℕ) + (i : ℕ) :=
        (Nat.sub_add_cancel (Nat.le_sub_one_of_lt i.isLt)).symm
      conv_lhs => rw [hi]
      rw [plus_smul]
      simp only [Subring.coe_mul, Subring.coe_pow,
        map_mul, map_pow]
      rw [← mul_sub, mul_pow, mul_pow, pow_add]
      ring
    rw [e1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (sub_pow_mem_span hy hb _ _)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun P.plus).mp hmem
  exact ⟨r, hr.symm.trans (Finset.sum_congr rfl fun i _ => plus_smul _ _)⟩

end Bound

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
