module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Norm
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Perfectoid
public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# The generic torus and its integral elements

BS Theorem 17.2, p. 118. We work with any model of the localization
carrying the topology with basis the images of p^k A.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open TauCeti TauCeti.Huber TauCeti.Perfectoid Ideal Topology
open scoped NormedField Valued nonZeroDivisors Pointwise

section Localization

variable {p : ℕ} {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B]
  [IsLocalization.Away (p : A) B]

local notation "ι" => algebraMap A B

theorem away_injective (h : (p : A) ∈ A⁰) : Function.Injective ι :=
  IsLocalization.injective (M := Submonoid.powers (p : A)) B (Submonoid.powers_le.mpr h)

/-- The localization norm is computed by clearing any power of p. -/
theorem awayNorm [Nontrivial A] (h : (p : A) ∈ A⁰)
    (v : AbsoluteValue A ℝ) (hu : IsNonarchimedean v) :
    ∃ w : AbsoluteValue B ℝ, IsNonarchimedean w ∧ ∀ x, w (ι x) = v x := by
  have hp := v.pos (nonZeroDivisors.ne_zero h)
  choose n a ha using IsLocalization.Away.surj (p : A) (S := B)
  let w (x : B) := v (a x) / v p ^ n x
  have eq (x : B) (m : ℕ) (b : A) (he : x * ι p ^ m = ι b) :
      w x * v p ^ m = v b := by
    have e : a x * (p : A) ^ m = b * (p : A) ^ n x := by
      apply away_injective B h
      rw [map_mul, map_pow, map_mul, map_pow, ← ha, ← he, mul_right_comm]
    have e' := congrArg v e
    rw [map_mul, map_pow, map_mul, map_pow] at e'
    rw [show w x = _ from rfl, div_mul_eq_mul_div, e', mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]
  have nn (x) : 0 ≤ w x := div_nonneg (v.nonneg _) (pow_nonneg hp.le _)
  have pos (x) : w x = 0 ↔ x = 0 := by
    rw [show w x = _ from rfl, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hp.ne'), v.eq_zero]
    rw [← map_eq_zero_iff _ (away_injective B h), ← ha]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := B) (p : A)).pow _).mul_left_eq_zero
  have mul (x y) : w (x*y) = w x * w y := by
    apply mul_right_cancel₀ (pow_ne_zero (n x + n y) hp.ne')
    rw [eq _ _ (a x * a y) (by rw [pow_add, mul_mul_mul_comm, ha, ha, map_mul]),
      map_mul, pow_add, mul_mul_mul_comm, eq x _ _ (ha x), eq y _ _ (ha y)]
  have na : IsNonarchimedean w := by
    intro x y
    apply le_of_mul_le_mul_right _ (pow_pos hp (n x + n y))
    rw [eq _ _ (a x * (p : A) ^ n y + a y * (p : A) ^ n x) (by
      rw [add_mul, pow_add, ← mul_assoc, ha, mul_comm (ι p ^ n x), ← mul_assoc, ha,
        map_add, map_mul, map_mul, map_pow, map_pow]), max_mul_of_nonneg _ _ (pow_nonneg hp.le _)]
    apply (hu _ _).trans
    rw [map_mul, map_mul, map_pow, map_pow, pow_add, ← mul_assoc, eq x _ _ (ha x),
      mul_comm (v p ^ n x), ← mul_assoc, eq y _ _ (ha y)]
  let W : AbsoluteValue B ℝ := ⟨⟨w, mul⟩, nn, fun {x} => pos x,
    fun x y => (na x y).trans (max_le_add_of_nonneg (nn x) (nn y))⟩
  exact ⟨W, na, fun x => by
    change w (ι x) = _
    simpa only [pow_zero, mul_one] using eq (ι x) 0 x (by rw [pow_zero, mul_one])⟩

/-- The unit ball in the generic fibre is exactly the image of A. -/
theorem unitBall [Nontrivial A] (h : (p : A) ∈ A⁰) (w : AbsoluteValue B ℝ)
    (hv : ∀ k : ℕ, ∀ a, w (ι a) ≤ w (ι p) ^ k ↔ (p : A) ^ k ∣ a) (x : B) :
    w x ≤ 1 ↔ x ∈ (algebraMap A B).range := by
  have : Nontrivial B := (away_injective B h).nontrivial
  constructor
  · intro hx
    obtain ⟨k,a,ha⟩ := IsLocalization.Away.surj (p : A) x
    have hd : (p : A) ^ k ∣ a := (hv k a).mp (by
      rw [← ha, map_mul, map_pow]
      exact mul_le_of_le_one_left (pow_nonneg (w.nonneg _) _) hx)
    obtain ⟨b,hb⟩ := hd
    refine ⟨b, ((IsLocalization.Away.algebraMap_isUnit (S := B) (p : A)).pow k).mul_left_inj.mp ?_⟩
    rw [ha, hb, map_mul, map_pow, mul_comm]
  · rintro ⟨a,rfl⟩
    simpa only [pow_zero] using (hv 0 a).mpr (by rw [pow_zero]; exact one_dvd _)

variable [TopologicalSpace B] [NonarchimedeanRing B]

/-- Multiplicativity rules out every element of norm greater than one
from the power-bounded subring. -/
theorem powerBounded (h : (p : A) ∈ A⁰) [Nontrivial A]
    (hb : (𝓝 (0 : B)).HasBasis (fun _ : ℕ => True)
      (fun n => (awayNhd (p : A) B n : Set B)))
    (w : AbsoluteValue B ℝ) (hw : ∀ x, w x ≤ 1 ↔ x ∈ (algebraMap A B).range) :
    powerBoundedSubring B = (algebraMap A B).range := by
  have : Nontrivial B := (away_injective B h).nontrivial
  apply le_antisymm
  · intro x hx
    have ht := isPseudoUniformizer_algebraMap_of_hasBasis hb
    obtain ⟨m, hm⟩ := (isPowerBounded_iff.mp (mem_powerBoundedSubring.mp hx)).exists_pow_mul_subset
      ht.isTopologicallyNilpotent ((isOpen_range_algebraMap_of_hasBasis hb).mem_nhds (zero_mem _))
    apply (hw x).mp
    by_contra! h1
    have h0 := pow_pos (w.pos ht.isUnit.ne_zero) m
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (w (ι p) ^ m)⁻¹ h1
    have he := (hw _).mpr (hm (Set.mul_mem_mul (Set.mem_singleton (ι p ^ m))
      (Set.mem_range_self (f := fun n : ℕ => x ^ n) n)))
    rw [map_mul, map_pow, map_pow] at he
    rw [mul_comm] at he
    exact (not_lt_of_ge he) ((inv_lt_iff_one_lt_mul₀ h0).mp hn)
  · exact fun _ hx => mem_powerBoundedSubring.mpr
      ((isBounded_range_algebraMap_of_hasBasis hb).isPowerBounded_of_mem hx)

/-- Integral closedness follows from the corresponding property of the
power-bounded subring. -/
theorem closed_of_powerBounded (h : (p : A) ∈ A⁰) (he : powerBoundedSubring B = (algebraMap A B).range) :
    IsIntegrallyClosedIn A B := by
  refine ⟨away_injective B h, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
  · have hi : IsIntegral (powerBoundedSubring B) x := by
      rw [he]
      exact hx.map_of_comp_eq (algebraMap A B).rangeRestrict (RingHom.id B) rfl
    have hm := mem_powerBoundedSubring.mpr (isPowerBounded_of_isIntegral hi)
    rw [he] at hm
    exact hm
  · rintro ⟨a, rfl⟩
    exact isIntegral_algebraMap

end Localization

section Tate

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
  [IsIntegralPerfectoid p A] (B : Type) [CommRing B] [Algebra A B]
  [IsLocalization.Away (p : A) B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]

/-- The p-adic generic fibre criterion, using a p-th root in the integral
model and the identification of the power-bounded subring. -/
theorem tate (hb : (𝓝 (0 : B)).HasBasis (fun _ : ℕ => True)
      (fun n => (awayNhd (p : A) B n : Set B)))
    (he : powerBoundedSubring B = (algebraMap A B).range)
    (a : A) (ha : a ^ p = p) : IsPerfectoidTateRing p B := by
  let f := (algebraMap A B).rangeRestrict
  have h : f a ^ p = p := by rw [← map_pow, ha, map_natCast]
  have ht : IsPseudoUniformizer (algebraMap A B a) := by
    have ht := isPseudoUniformizer_algebraMap_of_hasBasis hb
    rw [← ha, map_pow] at ht
    exact isPseudoUniformizer_iff.mpr
      ⟨(isUnit_pow_iff hp.out.ne_zero).mp ht.isUnit,
        (isTopologicallyNilpotent_pow_iff hp.out.ne_zero).mp ht.isTopologicallyNilpotent⟩
  have : IsIntegrallyClosedIn (algebraMap A B).range B := by rw [← he]; infer_instance
  refine IsPerfectoidTateRing.of_bijective_frobeniusModPow
    (isOpen_range_algebraMap_of_hasBasis hb) (isBounded_range_algebraMap_of_hasBasis hb)
    (π := f a) ht (dvd_of_eq h) ⟨(frobeniusModPow_injective_iff _).mpr fun y =>
      (IsIntegrallyClosedIn.pow_dvd_pow_iff (R := (algebraMap A B).range) (a := f a) (A := B) hp.out.ne_zero ht.isUnit).mp,
      (frobeniusModPow_surjective_iff _).mpr ?_⟩
  rintro ⟨_, x, rfl⟩
  obtain ⟨y, hy⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p) x
  refine ⟨f y, ?_⟩
  rw [h]
  simpa only [map_natCast, map_sub, map_pow] using! map_dvd f hy

end Tate

section Tori

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  (M : Type) [AddCommGroup M] [UniqueSums M]

local notation "A" => Torus(p, 𝒪[K], M)

omit [UniqueSums M] in
theorem regular (h0 : 0 < ‖(p : K)‖) : (p : A) ∈ A⁰ := by
  apply prime_regular
  apply mem_nonZeroDivisors_of_ne_zero
  intro e
  exact (norm_pos_iff.mp h0) (by
    simpa only [Subring.coe_natCast, Subring.coe_zero] using congrArg (fun a : 𝒪[K] => (a : K)) e)

/-- The generic Gauss absolute value and the identification of integral
elements, uniformly for every lattice of the tower. -/
theorem genericGauss (h0 : 0 < ‖(p : K)‖) (h1 : ‖(p : K)‖ < 1)
    (B : Type) [CommRing B] [Algebra A B] [IsLocalization.Away (p : A) B]
    [TopologicalSpace B] [NonarchimedeanRing B]
    (hb : (𝓝 (0 : B)).HasBasis (fun _ : ℕ => True)
      (fun n => (awayNhd (p : A) B n : Set B))) :
    (∃ w : AbsoluteValue B ℝ, IsNonarchimedean w ∧
      (∀ a : AddMonoidAlgebra 𝒪[K] M, w (algebraMap A B (algebraMap _ _ a)) =
        AddMonoidAlgebra.gaussNorm (coeffNorm K) a) ∧
      (∀ x, w x ≤ 1 ↔ x ∈ (algebraMap A B).range) ∧
      ∀ n, (awayNhd (p : A) B n : Set B) = {x | w x ≤ ‖(p : K)‖ ^ n}) ∧
    powerBoundedSubring B = (algebraMap A B).range ∧ IsIntegrallyClosedIn A B := by
  have hr := regular M h0
  obtain ⟨v,hu,he,hv⟩ := gauss M p h0 h1
  have hp : v p = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap (AddMonoidAlgebra 𝒪[K] M) A), he,
      AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.gaussNorm_single]
    change ‖((p : 𝒪[K]) : K)‖ = _
    rw [Subring.coe_natCast]
  have : Nontrivial A := ⟨p, 0, fun e => h0.ne' (by rw [← hp, e, map_zero])⟩
  obtain ⟨w,hw,hw'⟩ := awayNorm B hr v hu
  have hball := unitBall B hr w (fun k a => by rw [hw', hw', hp, hv])
  have hpb := powerBounded B hr hb w hball
  refine ⟨⟨w, hw, fun a => (hw' _).trans (he a), hball, ?_⟩, hpb,
    closed_of_powerBounded B hr hpb⟩
  intro n
  ext x
  change x ∈ awayNhd (p : A) B n ↔ w x ≤ _
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := mem_awayNhd.mp hx
    rw [hw', hv]
    exact dvd_mul_right _ a
  · intro hx
    obtain ⟨a, rfl⟩ := (hball x).mp (hx.trans (pow_le_one₀ h0.le h1.le))
    rw [algebraMap_mem_awayNhd_iff hr, ← hv, ← hw']
    exact hx

end Tori

end Masullo.Foundations.PrismaticSite.KummerTorus
