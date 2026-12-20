module

public import Masullo.PartIV.Chapter1.PerfectedDisc
import Masullo.PartIV.Chapter1.LocalChartTorsion_Products_Imports

/-! Bounded products over closed subsets of a normalized rank-one spectrum. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.Torsion

open TauCeti Filter CategoryTheory
open scoped Topology

universe u

open scoped ENNReal

private theorem continuous_of_pow_mul_basis {R A : Type*} [CommRing R] [CommRing A]
    [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace A] [IsTopologicalRing A]
    {P : Subring R} (hP : IsOpen (P : Set R)) {t : R} (ht : IsUnit t) (φ : R →+* A)
    (hφ : ∀ U ∈ 𝓝 (0 : A), ∃ n : ℕ, ∀ a ∈ P, φ (t ^ n * a) ∈ U) : Continuous φ := by
  refine continuous_of_continuousAt_zero φ ?_
  intro U hU
  rw [map_zero] at hU
  obtain ⟨n, hn⟩ := hφ U hU
  obtain ⟨w, hw⟩ := ht.pow n
  let W : Set R := {a | (↑w⁻¹ : R) * a ∈ P}
  have hopen : IsOpen W := hP.preimage (continuous_const.mul continuous_id)
  have hzero : (0 : R) ∈ W := by
    show (↑w⁻¹ : R) * 0 ∈ P
    rw [mul_zero]
    exact P.zero_mem
  refine Filter.mem_map.2 <| mem_of_superset (hopen.mem_nhds hzero) fun a ha ↦ ?_
  have ha' : a = t ^ n * ((↑w⁻¹ : R) * a) := by rw [← hw, Units.mul_inv_cancel_left]
  exact ha'.symm ▸ hn _ ha

private def lpCoordinate {J : Type u} (K : J → Type u) [∀ j, NormedField (K j)] (j : J) :
    lp K ∞ →+* K j where
  toFun f := f j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem lp_norm_le_iff {J : Type u} (K : J → Type u) [∀ j, NormedField (K j)]
    (f : lp K ∞) {r : ℝ} (hr : 0 ≤ r) : ‖f‖ ≤ r ↔ ∀ j, ‖lpCoordinate K j f‖ ≤ r :=
  ⟨fun h j ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero f j).trans h,
    fun h ↦ lp.norm_le_of_forall_le hr h⟩

private def lpTateTest {B J : Type u} [CommRing B] (K : J → Type u)
    [∀ j, NormedField (K j)] [∀ j, CompleteSpace (K j)] [∀ j, IsUltrametricDist (K j)]
    {t : lp K ∞} (hu : IsUnit t) (ht : ‖t‖ < 1) (μ : B →+* lp K ∞)
    (hμ : ∀ b j, ‖lpCoordinate K j (μ b)‖ ≤ 1) : UniformTateTest B := by
  let π := lpCoordinate K
  have hnorm := lp_norm_le_iff K
  have hpow : IsPowMul (‖·‖ : lp K ∞ → ℝ) := by
    intro f n hn
    show ‖f ^ n‖ = ‖f‖ ^ n
    rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup,
      Real.iSup_pow_of_ne_zero (fun j ↦ norm_nonneg (f j)) (Nat.ne_of_gt hn)]
    congr 1
    funext j
    exact (norm_pow (f j) n)
  have : IsUltrametricDist (lp K ∞) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun f g ↦ (hnorm _ ((norm_nonneg f).trans (le_max_left _ _))).2 fun j ↦ by
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero f j)
          (lp.norm_apply_le_norm ENNReal.top_ne_zero g j))
  have : Huber.IsTateRing (lp K ∞) := Huber.IsTateRing.of_isUnit_norm_lt_one hu ht
  have : Huber.IsUniform (lp K ∞) :=
    Huber.IsUniform.of_isPowMul (Huber.IsPseudoUniformizer.of_norm_lt_one hu ht) hpow
  let Aplus : Subring (lp K ∞) := {
    carrier := {f | ∀ j, ‖π j f‖ ≤ 1}
    zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, norm_zero, zero_le_one, implies_true]
    one_mem' := by simp only [Set.mem_ofPred_eq, map_one, norm_one, le_refl, implies_true]
    add_mem' hf hg j := by
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf j) (hg j))
    neg_mem' hf j := by rw [map_neg, norm_neg]; exact hf j
    mul_mem' hf hg j := by
      rw [map_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg j)).trans (hf j) }
  have hplus (f : lp K ∞) : f ∈ Aplus ↔ ∀ j, ‖π j f‖ ≤ 1 := Iff.rfl
  exact
    { carrier := lp K ∞
      plus := Aplus
      isOpen_plus := Aplus.toAddSubgroup.isOpen_of_mem_nhds
        (mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun f hf ↦
          (hplus _).2 ((hnorm _ zero_le_one).1 (mem_ball_zero_iff.1 hf).le))
      le_powerBounded := fun f hf ↦ Huber.mem_powerBoundedSubring.2
        (Huber.IsPowerBounded.of_norm_le_one ((hnorm _ zero_le_one).2 ((hplus _).1 hf)))
      isIntegrallyClosed_plus := fun f hf ↦ (hplus _).2 fun j ↦ by
        let r : Aplus →+* normedFieldPlus (K j) :=
          ((π j).comp Aplus.subtype).codRestrict _ (fun a ↦ (hplus _).1 a.property j)
        exact normedFieldPlus_isIntegrallyClosed (K j) (π j f)
          (IsIntegral.map_of_comp_eq r (π j) rfl hf)
      algebraMapB := μ
      map_mem_plus := fun b ↦ (hplus _).2 (hμ b) }

private theorem exists_pow_mul_mem {B : Type u} [CommRing B] {S : UniformTateTest B}
    {ϖ : S.carrier} (hϖ : Huber.IsPseudoUniformizer ϖ) (a : S.carrier) :
    ∃ n : ℕ, ϖ ^ n * a ∈ S.plus := by
  have h : Tendsto (fun n : ℕ ↦ ϖ ^ n * a) atTop (𝓝 0) := by
    simpa only [zero_mul] using Tendsto.mul_const a hϖ.isTopologicallyNilpotent
  exact (h.eventually (S.isOpen_plus.mem_nhds S.plus.zero_mem)).exists

/-- A test where the given element is a unit, with points above every point
where its norm is at least the prescribed positive lower bound. -/
theorem bounded_product {B : Type u} [CommRing B] {S : UniformTateTest B}
    {t : S.carrier} {ρ δ : ℝ} (ht : Huber.IsPseudoUniformizer t)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (a : S.carrier) (hδ : 0 < δ) :
    ∃ (W : UniformTateTest B) (f : S ⟶ W), IsUnit (f.toRingHom a) ∧
      ∀ x : RankOneSpectrum S t ρ, δ ≤ x.seminorm a →
        ∃ q : RankOneSpectrum W (f.toRingHom t) ρ,
          ∀ b, q.seminorm (f.toRingHom b) = x.seminorm b := by
  let J := {x : RankOneSpectrum S t ρ // δ ≤ x.seminorm a}
  let x : J → RankOneSpectrum S t ρ := Subtype.val
  have hu := ht.isUnit
  let K (j : J) := (x j).CompletedResidueField
  let _ (j : J) : NormedField (K j) := inferInstanceAs (NormedField (x j).CompletedResidueField)
  have _ (j : J) : CompleteSpace (K j) := inferInstanceAs (CompleteSpace (x j).CompletedResidueField)
  have _ (j : J) : IsUltrametricDist (K j) := (x j).isUltrametricDist_completedResidueField
  let π := lpCoordinate K
  let η : S.carrier →+* lp K ∞ :=
    (RingHom.pi fun j ↦ (x j).residueMap).codRestrict (lpInftySubring K) (by
      intro a
      obtain ⟨n, hn⟩ := exists_pow_mul_mem ht a
      refine memℓp_infty_iff.2 ⟨(ρ ^ n)⁻¹, ?_⟩
      rintro _ ⟨j, rfl⟩
      have h := (x j).le_one_on_plus _ hn
      rw [map_mul, map_pow, (x j).normalized] at h
      show ‖(x j).residueMap a‖ ≤ (ρ ^ n)⁻¹
      rw [(x j).norm_residueMap, ← one_div,
        le_div_iff₀ (pow_pos hρ n), mul_comm]
      exact h)
  have hη (j : J) (a : S.carrier) : π j (η a) = (x j).residueMap a := rfl
  have hnorm := lp_norm_le_iff K
  have hh : ‖η t‖ < 1 := by
    refine ((hnorm _ hρ.le).2 fun j ↦ ?_).trans_lt hρ'
    rw [hη, (x j).norm_residueMap, (x j).normalized]
  have hunit := hu.map η
  have hηplus (a : S.carrier) (ha : a ∈ S.plus) : ∀ j, ‖π j (η a)‖ ≤ 1 :=
    fun j ↦ by
      rw [hη, (x j).norm_residueMap]
      exact (x j).le_one_on_plus a ha
  let A := lpTateTest K hunit hh (η.comp S.algebraMapB)
    (fun b ↦ hηplus _ (S.map_mem_plus b))
  have hplus (f : lp K ∞) : f ∈ A.plus ↔ ∀ j, ‖π j f‖ ≤ 1 := Iff.rfl
  let φ : S ⟶ A :=
    { toRingHom := η
      continuous_toRingHom := continuous_of_pow_mul_basis S.isOpen_plus hu η (by
        intro U hU
        obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ'
        refine ⟨n, fun a ha ↦ hsub (mem_ball_zero_iff.2 ?_)⟩
        refine ((hnorm _ (pow_nonneg hρ.le n)).2 fun j ↦ ?_).trans_lt hn
        have hle := hηplus _ ha j
        rw [map_mul, map_mul, map_pow, map_pow, hη, norm_mul, norm_pow,
          (x j).norm_residueMap, (x j).normalized]
        exact mul_le_of_le_one_right (pow_nonneg hρ.le n) hle)
      map_mem_plus := fun a ha ↦ (hplus _).2 (hηplus a ha)
      commutes := rfl }
  refine ⟨A, φ, ?_, fun y hy ↦ ?_⟩
  · let z : lp K ∞ := ⟨fun j ↦ ((x j).residueMap a)⁻¹, memℓp_infty_iff.mpr ⟨δ⁻¹, by
      rintro _ ⟨j, rfl⟩
      show ‖((x j).residueMap a)⁻¹‖ ≤ δ⁻¹
      rw [norm_inv, (x j).norm_residueMap]
      exact inv_anti₀ hδ j.property⟩⟩
    refine isUnit_iff_exists_inv.mpr ⟨z, ?_⟩
    apply lp.ext
    funext j
    show (x j).residueMap a * ((x j).residueMap a)⁻¹ = 1
    exact mul_inv_cancel₀ (norm_pos_iff.mp ((hδ.trans_le j.property).trans_eq ((x j).norm_residueMap a).symm))
  · let j : J := ⟨y, hy⟩
    let q : MulRingSeminorm (lp K ∞) :=
      { toFun := fun b ↦ ‖π j b‖
        map_zero' := by rw [map_zero, norm_zero]
        map_one' := by rw [map_one, norm_one]
        add_le' := fun b c ↦ by rw [map_add]; exact norm_add_le _ _
        neg' := fun b ↦ by rw [map_neg, norm_neg]
        map_mul' := fun b c ↦ by rw [map_mul, norm_mul] }
    have hc : Continuous (π j) := (lp.lipschitzWith_one_eval ∞ j).continuous
    refine ⟨⟨q, continuous_norm.comp hc,
      fun b hb ↦ (hplus _).mp hb j, (y.norm_residueMap t).trans y.normalized⟩,
      fun b ↦ y.norm_residueMap b⟩

end Masullo.PartIV.Chapter1.Torsion
