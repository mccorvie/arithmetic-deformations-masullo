module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulSeparated_Summand
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Restricted
import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Expansion
import TauCeti.RingTheory.WittVector.Units
import Masullo.Foundations.PrismaticSite.QCrystallinePeriod

/-!
# Boundaries modulo `μ` on the localized Witt vectors are detected on weights

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2 and Lemma 9.13, pp. 76–77. Let `f` be an
arbitrary function in `𝒪_C ⊗ R`. The Witt vectors `𝕎 f` of the tilt of the localized Kummer limit are the
completed sum of the integral summands over the fractional exponent vectors. We consider the Koszul
differentials of the operators `γᵢ - 1`.

* `character_weight`: modulo `μ` the operators on a summand are scalars of a special form.
* `localDifference`, `weightDifference`: the operators on `𝕎 f` and on the summands.
* `localWitt_coefficients`, `localWitt_mu_detect`: regularity and divisibility by `μ`.
* `localBoundary_detect`: a cochain is a boundary modulo `μ` if all its coordinates are.
* `localBoundary_saturated`: a cochain is a boundary modulo `μ` if its multiples by the squares of the
  elements `[ε^(1/pʲ)] - 1` are.

The proof is the one of `ModMuCechDecalageBypass`, with the localized expansion in place of the expansion
over `R`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Ideal KummerTorus EtaleKummerTower TauCeti LocalizedTower AOmega Filter
open AOmega.FormalLeg EnlargedKummer Masullo.ADI.Scholze AOmega.ModMuBypass PeriodChart
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic localWittAlgebra

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "α" n:max => (fractionalCharacter c n - 1)

section Characters

private theorem geom_unit {R : Type} [CommRing R] [CharP R p.val] (x : R)
    (m a : ℕ) (hx : x ^ (q ^ m) = 1) (ha : ¬ q ∣ a) : IsUnit (∑ j ∈ Finset.range a, x ^ j) := by
  rw [← isUnit_pow_iff (pow_ne_zero m hp.out.ne_zero), ← iterateFrobenius_def, map_sum]
  have e : iterateFrobenius R q m x = 1 := hx
  simp only [map_pow, e, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact (CharP.isUnit_natCast_iff hp.out).mpr ha

private theorem geom_character (m a : ℕ) (ha : ¬ q ∣ a) :
    IsUnit (∑ j ∈ Finset.range a, fractionalCharacter c m ^ j) := by
  rw [WittVector.isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply]
  apply isUnit_of_map_unit (PreTilt.coeff 0)
  simp only [map_sum, map_pow]
  apply geom_unit (p := p) _ m a _ ha
  rw [← map_pow, ← map_pow, fractionalCharacter_pow, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, ← PreTilt.mk_untilt_eq_coeff_zero, c.roots.1, map_one]

private theorem nested {i j : ℕ} (h : i ≤ j) : α j ∣ α i := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    have h' := sub_one_dvd_pow_sub_one (fractionalCharacter c (j + 1)) q
    rw [fractionalCharacter_step] at h'
    exact h'.trans ih

/-- Choose a largest denominator among the nonzero digits. After division by its Frobenius translate of
`μ` the corresponding entry is a unit. -/
private theorem weight_of_digits {d : ℕ} (m a : Fin d → ℕ) (ha : ∀ i, a i ≠ 0 → ¬ q ∣ a i)
    (N : Type) [AddCommGroup N] [Module W₀ N] :
    Weight c μ (fun i => (fractionalCharacter c (m i) ^ a i - 1) •
      (LinearMap.id : Module.End W₀ N)) := by
  classical
  let s := Finset.univ.filter (fun i => a i ≠ 0)
  by_cases h : s.Nonempty
  · obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image s m h
    have hd (i : Fin d) : α (m t) ∣ fractionalCharacter c (m i) ^ a i - 1 := by
      by_cases hi : a i = 0
      · rw [hi, pow_zero, sub_self]; exact dvd_zero _
      exact (nested c (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))).trans
        (sub_one_dvd_pow_sub_one _ _)
    choose u hu using hd
    have hn : α (m t) ≠ 0 := by
      intro he
      exact cyclotomicMu_ne c (by rw [← dividedXi_mul c (m t), he, mul_zero])
    have hu' : IsUnit (u t) := by
      have he : u t = ∑ j ∈ Finset.range (a t), fractionalCharacter c (m t) ^ j := by
        apply mul_left_cancel₀ hn
        rw [← hu, mul_comm, geom_sum_mul]
      rw [he]
      exact geom_character c _ _ (ha t (Finset.mem_filter.mp ht).2)
    right
    refine ⟨α (m t), dividedXi c (m t), fun i => u i • LinearMap.id, t,
      (mul_comm _ _).trans (dividedXi_mul c _), fun i j x => smul_comm (u i) (u j) x,
      hu'.smul_bijective, fun i x => ?_⟩
    dsimp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [hu, mul_smul]
  left
  intro i
  have hi : a i = 0 := by
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  dsimp only
  rw [hi, pow_zero, sub_self, zero_smul]

/-- Paper: BMS Lemma 9.13, pp. 76–77. The scalar operators of a fractional exponent vector, on any module
over `𝔸_inf(𝒪_C)`. They are zero, or one of them is a divisor of `μ` times a bijection and this divisor
divides the other ones. -/
theorem character_weight {R : Type} [CommRing R] (F : VerySmallFrame R)
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
    (z : Subtype (fun z => z ∈ FrameLift.box q F.d)) (N : Type) [AddCommGroup N] [Module W₀ N] :
    Weight c μ (fun i => (frameCharacter c F z i - 1) • (LinearMap.id : Module.End W₀ N)) := by
  have he : (fun i => (frameCharacter c F z i - 1) • (LinearMap.id : Module.End W₀ N)) =
      fun i => (fractionalCharacter c (denominator q F.d z i + 1) ^ numerator q F.d z i - 1) •
        (LinearMap.id : Module.End W₀ N) := by
    funext i
    rw [frameCharacter_apply]
  rw [he]
  apply weight_of_digits
  intro i hi
  exact (numerator_spec q F.d z i).2.2 (fun h => hi ((numerator_spec q F.d z i).2.1 h))

end Characters

section Family

variable {P S J : Type} [AddCommGroup P] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) P]
  [AddCommGroup S] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) S] {r : ℕ}

/-- Operators which are congruent modulo `μ` have the same boundaries modulo `μ`. -/
private theorem boundary_congr (G H : Fin r → Module.End W₀ S)
    (h : ∀ i y, ∃ w, G i y = H i y + μ • w) (n : ℕ) (x : (Fin (n + 1) ↪o Fin r) → S)
    (hx : Boundary μ (differential G n) x) : Boundary μ (differential H n) x := by
  choose u hu using h
  obtain ⟨b, y, rfl⟩ := hx
  refine ⟨b, (fun K => ∑ j : Fin (n + 1), ((-1 : ℤ) ^ j.val) •
    u (K j) (b (j.succAboveOrderEmb.trans K))) + y, ?_⟩
  rw [smul_add, ← add_assoc]
  refine congrArg (· + μ • y) (funext fun K => ?_)
  simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, hu, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum, smul_comm μ (_ : ℤ)]

variable (e : P ≃ₗ[WittVector p.val (PreTilt 𝒪[c.C] p.val)] adicRestrictedSum
    (Ideal.span {((p : ℕ) : WittVector p.val (PreTilt 𝒪[c.C] p.val)), Cyclo.ξ c}) J S)
  (D : Fin r → Module.End (WittVector p.val (PreTilt 𝒪[c.C] p.val)) P)
  (G H : J → Fin r → Module.End (WittVector p.val (PreTilt 𝒪[c.C] p.val)) S)

private theorem family_congr (hD : ∀ i w z, (e (D i w)).val z = G z i ((e w).val z))
    (hG : ∀ z i y, ∃ w, G z i y = H z i y + μ • w) (i : Fin r) (w : P) (z : J) :
    ∃ y, (e (D i w)).val z = H z i ((e w).val z) + μ • y := by
  rw [hD]; exact hG z i _

private theorem family_detect [IsAdicComplete I S] (hm : DividedCoefficients c S)
    (hH : ∀ z, Weight c μ (H z)) (hD : ∀ i w z, (e (D i w)).val z = G z i ((e w).val z))
    (hG : ∀ z i y, ∃ w, G z i y = H z i y + μ • w) (n : ℕ) (x : (Fin (n + 1) ↪o Fin r) → P)
    (hx : ∀ z, Boundary μ (differential (G z) n) (fun K => (e (x K)).val z)) :
    Boundary μ (differential D n) x :=
  (boundary_iff_weights c e D H (summandIdeal_prime c) (frameMu c) (summandIdeal_bound c) hm hH
    (family_congr c e D G H hD hG) n x).mpr fun z => boundary_congr c (G z) (H z) (hG z) n _ (hx z)

private theorem family_saturated [IsAdicComplete I S] (hm : DividedCoefficients c S)
    (hH : ∀ z, Weight c μ (H z)) (hD : ∀ i w z, (e (D i w)).val z = G z i ((e w).val z))
    (hG : ∀ z i y, ∃ w, G z i y = H z i y + μ • w) (n : ℕ) (x : (Fin (n + 1) ↪o Fin r) → P)
    (hx : ∀ j, Boundary μ (differential D n) ((α j) ^ 2 • x)) :
    Boundary μ (differential D n) x := by
  have h := boundary_iff_weights c e D H (summandIdeal_prime c) (frameMu c) (summandIdeal_bound c)
    hm hH (family_congr c e D G H hD hG) n
  have hd : IsDerivedComplete (Ideal.span {(q : W₀)}) S :=
    (IsDerivedComplete.of_isAdicComplete («I» := I) («M» := S)).of_le
      ((Ideal.span_singleton_le_iff_mem _).mpr (summandIdeal_prime c))
  apply (h x).mpr
  intro z
  apply (weightSaturation c hm hd _ (hH z) n _).1
  intro j
  have hj := (h _).mp (hx j) z
  simp only [Pi.smul_apply, map_smul, Submodule.coe_smul_of_tower] at hj
  exact hj

private theorem family_mu (hm : DividedCoefficients c S) (w : P)
    (h : ∀ z, ∃ y, μ • y = (e w).val z) : ∃ y, μ • y = w := by
  choose y hy using h
  have hv : y ∈ adicRestrictedSum I J S := by
    intro k
    obtain ⟨l, hl⟩ := hm.strict c I (summandIdeal_prime c) (frameMu c) ⟨3, summandIdeal_bound c⟩ k
    filter_upwards [(e w).property l] with z hz
    exact hl _ (by rw [hy]; exact hz)
  refine ⟨e.symm ⟨y, hv⟩, e.injective ?_⟩
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact Subtype.ext (funext hy)

end Family

variable {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "d" => VerySmallFrame.d F
local notation "g" => VerySmallFrame.torus F
local notation "𝕎" f:max => WittVector q (SpecialTilt q (LocalLimit c d g f))
local notation "N" => LiftAway I
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))

section Operators

/-- The operator `γᵢ - 1` on the Witt vectors of the tilt of the localized limit. -/
@[expose] def localDifference (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) (i : Fin F.d) : Module.End W₀ (𝕎 f) :=
  ({ localWittAction c F f (direction c F.d i) with
      commutes' := localWittAction_scalar c F (direction c F.d i) } :
    𝕎 f →ₐ[W₀] 𝕎 f).toLinearMap - LinearMap.id

theorem localDifference_apply (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) (i : Fin F.d) (w : 𝕎 f) :
    localDifference c F f i w = localWittAction c F f (direction c F.d i) w - w := by rfl

variable {f : 𝒪[Cyclo.C c] ⊗[ℤ] R} [PeriodPair c]
  {x : AdicCompletion (Ideal.map (algebraMap (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R))
      (Ideal.span {((p : ℕ) : WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p)), Cyclo.ξ c}))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R)}

/-- Paper: BMS §9.2, pp. 70–72. The operator `χ_z(γᵢ) γᵢ - 1` on the integral summand, which is the
operator `γᵢ - 1` on the summand with fractional exponent vector `z`. -/
@[expose] def weightDifference (h : IsLift c F x f) (z : J) (i : Fin F.d) :
    Module.End W₀ (N x) :=
  frameCharacter c F z i • (summandGamma c F h i).toLinearMap - LinearMap.id

theorem weightDifference_apply (h : IsLift c F x f) (z : J) (i : Fin F.d) (y : N x) :
    weightDifference c F h z i y = frameCharacter c F z i • summandGamma c F h i y - y := by rfl

theorem weightDifference_commute (h : IsLift c F x f) (z : J) (i k : Fin F.d) :
    Function.Commute (weightDifference c F h z i) (weightDifference c F h z k) := by
  intro y
  have e := summandGamma_commute c F h i k y
  simp only [weightDifference_apply, map_sub, map_smul, smul_sub]
  rw [e, smul_comm]
  abel

/-- Modulo `μ` the operators on a summand are the scalars `χ_z(γᵢ) - 1`. -/
theorem weightDifference_mod (h : IsLift c F x f) (z : J) (i : Fin F.d) (y : N x) :
    ∃ w, weightDifference c F h z i y =
      ((frameCharacter c F z i - 1) • (LinearMap.id : Module.End W₀ (N x))) y + μ • w := by
  obtain ⟨w, hw⟩ := summandGamma_mod c F h i y
  refine ⟨frameCharacter c F z i • w, ?_⟩
  rw [weightDifference_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_iff_eq_add.mp hw,
    smul_add, sub_smul (frameCharacter c F z i), one_smul, smul_comm μ, add_sub_assoc, add_comm]

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- On the coordinate with exponent vector `z` the operators are `χ_z(γᵢ) γᵢ - 1`. -/
theorem localCoordinate_difference (h : IsLift c F x f) (z : J) (i : Fin F.d) (w : 𝕎 f) :
    localCoordinate c F h z (localDifference c F f i w) =
      weightDifference c F h z i (localCoordinate c F h z w) := by
  rw [localDifference_apply, map_sub, localCoordinate_action, weightDifference_apply]

/-- The fractional-weight expansion as a restricted family of coordinates. -/
private theorem series_exists (h : IsLift c F x f) :
    ∃ e : 𝕎 f ≃ₗ[W₀] adicRestrictedSum I J (N x),
      ∀ w z, (e w).val z = localCoordinate c F h z w := by
  have := summand_complete c x
  let e := (localExpansion c F h).symm.trans (FrameLift.series (frameIdeal_fg c))
  refine ⟨e, fun w z => ?_⟩
  let P := (FrameLift.prolong I (Finsupp.lapply z)).comp (localExpansion c F h).symm.toLinearMap
  have hP : P = localCoordinate c F h z := localWitt_hom_ext c F h fun z' y => by
    have hs : (localExpansion c F h).symm (localTerm c F h z' y) =
        AdicCompletion.of I _ (Finsupp.single z' y) := by
      rw [LinearEquiv.symm_apply_eq, localExpansion_single, localTerm_apply]
    change FrameLift.prolong I (Finsupp.lapply z) ((localExpansion c F h).symm _) = _
    rw [hs, FrameLift.prolong_of, localCoordinate_term, Finsupp.lapply_apply]
  exact (FrameLift.series_apply (frameIdeal_fg c) _ z).trans (DFunLike.congr_fun hP w)

variable (f) in
/-- Paper: BMS Lemma 9.13, p. 77. The conditions on `μ` hold on the Witt vectors of the tilt of the
localized limit, over every principal open. -/
theorem localWitt_coefficients : DividedCoefficients c (𝕎 f) := by
  obtain ⟨x, h⟩ := exists_lift c F f
  obtain ⟨e, -⟩ := series_exists c F h
  exact DividedCoefficients.of_equiv c ((summand_coefficients c F h).restricted c I
    (summandIdeal_prime c) (frameMu c) ⟨3, summandIdeal_bound c⟩ J) e

/-- An element is divisible by `μ` if all its coordinates are. -/
theorem localWitt_mu_detect (h : IsLift c F x f) (w : 𝕎 f)
    (hw : ∀ z, ∃ y, μ • y = localCoordinate c F h z w) : ∃ y, μ • y = w := by
  obtain ⟨e, he⟩ := series_exists c F h
  exact family_mu c e (summand_coefficients c F h) w fun z => by rw [he]; exact hw z

/-- Paper: BMS Lemma 9.13, pp. 76–77. A Koszul cochain is a boundary modulo `μ` if all its coordinates
are boundaries modulo `μ`. -/
theorem localBoundary_detect (h : IsLift c F x f) (n : ℕ) (v : (Fin (n + 1) ↪o Fin F.d) → 𝕎 f)
    (hv : ∀ z, Boundary μ (differential (weightDifference c F h z) n)
      (fun K => localCoordinate c F h z (v K))) :
    Boundary μ (differential (localDifference c F f) n) v := by
  have := summand_complete c x
  obtain ⟨e, he⟩ := series_exists c F h
  refine family_detect c e (localDifference c F f) (weightDifference c F h)
    (fun z i => (frameCharacter c F z i - 1) • LinearMap.id) (summand_coefficients c F h)
    (fun z => character_weight c F z (N x))
    (fun i w z => by rw [he, he, localCoordinate_difference])
    (weightDifference_mod c F h) n v fun z => ?_
  simp only [he]
  exact hv z

variable (f) in
/-- Paper: BMS Lemma 9.13, p. 77. A Koszul cochain is a boundary modulo `μ` if its multiples by the
squares of all elements `[ε^(1/pʲ)] - 1` are. -/
theorem localBoundary_saturated (n : ℕ) (v : (Fin (n + 1) ↪o Fin F.d) → 𝕎 f)
    (hv : ∀ j, Boundary μ (differential (localDifference c F f) n) ((α j) ^ 2 • v)) :
    Boundary μ (differential (localDifference c F f) n) v := by
  obtain ⟨x, h⟩ := exists_lift c F f
  have := summand_complete c x
  obtain ⟨e, he⟩ := series_exists c F h
  exact family_saturated c e (localDifference c F f) (weightDifference c F h)
    (fun z i => (frameCharacter c F z i - 1) • LinearMap.id) (summand_coefficients c F h)
    (fun z => character_weight c F z (N x))
    (fun i w z => by rw [he, he, localCoordinate_difference])
    (weightDifference_mod c F h) n v hv

end Operators

end Masullo.Foundations.PrismaticSite.LocalizedWeights
