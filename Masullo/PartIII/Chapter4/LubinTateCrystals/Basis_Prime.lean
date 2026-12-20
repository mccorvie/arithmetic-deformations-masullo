module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basis_Arithmetic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The single-place polynomials of Complete, Lemma III.4.3.2.1, pp. 327–328.

We work over the global coefficient ring, with just one set of denominators.
Write `I = (h, Z)` and `J = (π, h, Z)`. For the numerator in degree n the
valuation estimate of p. 327 is encoded by membership in `J^(w_Q(n)+1)`.
Combining this with order in I lets us correct divided Frobenius in the
lowest remaining order by an integral polynomial. -/

public section
noncomputable section

namespace Masullo.ADIII.LTCrystals.DividedLine

open NumberField IsDedekindDomain MvPolynomial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F))

local notation "S" => PowerSeries (𝓞 H)
local notation "P" => MvPolynomial (Fin 2) S
local notation "π" => c.pi v
local notation "ϖ" => (PowerSeries.C π : S)
local notation "Q" => v.asIdeal.absNorm
local notation "φ" => M.globalFrobenius v
local notation "d" => M.divisionFactor v
local notation "Ψ" => polyFrobenius M v (Fin 2)
local notation "Z" => (X 1 - X 0 : P)
local notation "W" => qFactorialVal Q
local notation "B" => denom M v

local notation "h₀" => (C PowerSeries.X : P)
local notation "I" => (Ideal.span {h₀, Z} : Ideal P)
local notation "ρ" => (C ϖ : P)
local notation "J" => (Ideal.span {ρ} ⊔ I)
local notation "Δ" => (rename (fun _ : Fin 2 ↦ (0 : Fin 2)) : P →ₐ[S] P)
local notation "ε" => (MvPolynomial.map PowerSeries.constantCoeff : P →+* _)
local notation "τ" => (MvPolynomial.map (PowerSeries.C.comp PowerSeries.constantCoeff) : P →+* P)

section IdealPowers
variable {R : Type} [CommRing R]

-- Peel off one generator of a two-term sum of ideals.
private theorem peel (U V : Ideal R) (n : ℕ) :
    (U ⊔ V) ^ (n+1) ≤ U * (U ⊔ V) ^ n ⊔ V ^ (n+1) := by
  induction n with
  | zero => rw [pow_zero, mul_one, zero_add, pow_one, pow_one]
  | succ n ih =>
    calc
      _ = U * (U ⊔ V) ^ (n+1) ⊔ V * (U ⊔ V) ^ (n+1) := by
        rw [pow_succ' _ (n+1), Ideal.sup_mul]
      _ ≤ _ := by
        apply sup_le le_sup_left
        refine (Ideal.mul_mono le_rfl ih).trans ?_
        rw [Ideal.mul_sup, mul_left_comm, pow_succ' V (n+1)]
        exact sup_le_sup (Ideal.mul_mono le_rfl (by
          rw [pow_succ' _ n]; exact Ideal.mul_mono le_sup_right le_rfl)) le_rfl

private theorem split_power (U : Ideal R) (r : R) (n : ℕ) :
    (U ⊔ Ideal.span {r}) ^ (n+1) ≤
      U * (U ⊔ Ideal.span {r}) ^ n ⊔ Ideal.span {r ^ (n+1)} := by
  rw [← Ideal.span_singleton_pow]
  exact peel _ _ _

private theorem split_pi (U : Ideal R) (r : R) (n : ℕ) :
    (Ideal.span {r} ⊔ U) ^ (n+1) ≤
      Ideal.span {r} * (Ideal.span {r} ⊔ U) ^ n ⊔ U ^ (n+1) :=
  peel _ _ _

/-- Order in the diagonal ideal together with order at the closed point. -/
private def joint (U V : Ideal R) (l r : ℕ) : Ideal R :=
  U ^ l * V ^ (r-l)

private theorem to_joint {U V : Ideal R} (h : U ≤ V) {a b l r : ℕ}
    (ha : l ≤ a) (hb : r ≤ a+b) : U ^ a * V ^ b ≤ joint U V l r := by
  rw [joint, ← Nat.add_sub_of_le ha, pow_add, mul_assoc]
  refine Ideal.mul_mono le_rfl ((Ideal.mul_mono (Ideal.pow_right_mono h _) le_rfl).trans ?_)
  rw [← pow_add]
  exact Ideal.pow_le_pow_right (by omega)

private theorem from_order {U V : Ideal R} {a l r : ℕ} (ha : l ≤ a) (hb : r ≤ a)
    (h : U ≤ V) : U ^ a ≤ joint U V l r := by
  simpa only [pow_zero, mul_one] using to_joint (b := 0) h ha hb

end IdealPowers

private theorem z_mem : Z ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem h_mem : h₀ ∈ I := Ideal.subset_span (Set.mem_insert _ _)

private theorem z_diag : Δ Z = 0 := by rw [map_sub, rename_X, rename_X, sub_self]

private theorem z_ne : Z ≠ 0 := by
  intro hz
  have he := congrArg (eval (fun i : Fin 2 ↦ if i = 1 then (1 : S) else 0)) hz
  simp only [map_sub, eval_X, ite_true, zero_ne_one, ite_false, sub_zero, map_zero] at he
  exact one_ne_zero he

private theorem diag_dvd (p : P) : Z ∣ p - Δ p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, sub_self]; exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, rename_X]
    have hx : Z ∣ (X i - X 0 : P) := by
      fin_cases i
      · change Z ∣ (X 0 - X 0 : P)
        rw [sub_self]; exact dvd_zero _
      · exact dvd_refl _
    rw [show (X ( (fun _ : Fin 2 ↦ (0 : Fin 2)) i) : P) = X 0 by rfl,
      ← sub_add_sub_cancel (p * X i) (Δ p * X i), ← sub_mul, ← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)

private theorem diag_mem {p : P} (hp : Δ p = 0) : p ∈ I := by
  have h := diag_dvd p
  rw [hp, sub_zero] at h
  exact Ideal.mem_of_dvd I h z_mem

private theorem pi_poly_ne (c : CoherentGenerators g) :
    (C (PowerSeries.C (c.pi v)) : MvPolynomial (Fin 2) S) ≠ 0 :=
  (map_ne_zero_iff _ (C_injective _ _)).mpr
    ((map_ne_zero_iff _ PowerSeries.C_injective).mpr (pi_ne v c))

private theorem h_cancel {a : 𝓞 H} (ha : a ≠ 0) {n : ℕ} {p : P}
    (hp : h₀ ^ n ∣ C (PowerSeries.C a) * p) : h₀ ^ n ∣ p := by
  rw [← map_pow, C_dvd_iff_dvd_coeff] at hp ⊢
  intro u
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  have he := PowerSeries.X_pow_dvd_iff.mp (hp u) k hk
  rw [coeff_C_mul, PowerSeries.coeff_C_mul] at he
  exact (mul_eq_zero.mp he).resolve_left ha

/-- The powers of (h,Z) are saturated for multiplication by a nonzero scalar.
Restrict to the diagonal and then divide the difference by Z. -/
private theorem order_cancel {a : 𝓞 H} (ha : a ≠ 0) {n : ℕ} {p : P}
    (hp : C (PowerSeries.C a) * p ∈ I ^ n) : p ∈ I ^ n := by
  induction n generalizing p with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    have hj : I = Ideal.span {Z} ⊔ Ideal.span {h₀} := by
      rw [Ideal.span_insert, sup_comm]
    have hu := hp
    rw [hj] at hu
    obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp (split_power _ _ n hu)
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hw
    rw [← hj] at hy
    have hd := congrArg Δ he
    rw [map_add, map_mul, z_diag, zero_mul, zero_add, map_mul, map_pow, rename_C,
      map_mul, rename_C] at hd
    have hd' : Δ p ∈ I ^ (n+1) :=
      (I ^ (n+1)).mem_of_dvd (h_cancel ha ⟨_, hd.symm⟩) (Ideal.pow_mem_pow h_mem _)
    obtain ⟨b, hb⟩ := diag_dvd p
    obtain ⟨t, ht⟩ := diag_dvd r
    have hbt : C (PowerSeries.C a) * b = y + h₀ ^ (n+1) * t := by
      apply mul_left_cancel₀ (z_ne (H := H))
      rw [mul_left_comm, ← hb, mul_sub, ← he, ← hd, mul_add Z, mul_left_comm Z,
        ← ht, mul_sub, add_sub_assoc]
    have hbn := ih (p := b) (by
      rw [hbt]
      exact (I ^ n).add_mem hy ((I ^ n).mul_mem_right _
        (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow h_mem _))))
    rw [← sub_add_cancel p (Δ p), hb]
    apply (I ^ (n+1)).add_mem _ hd'
    rw [pow_succ']
    exact Ideal.mul_mem_mul z_mem hbn

local notation "G" => joint I J

private theorem joint_cancel {l r : ℕ} {p : P} (hp : ρ * p ∈ I ^ l * J ^ (r+1)) :
    p ∈ I ^ l * J ^ r := by
  have he := Ideal.mul_mono (le_refl (I ^ l)) (split_pi I ρ r)
  rw [Ideal.mul_sup, mul_left_comm, ← pow_add] at he
  obtain ⟨u, hu, w, hw, h⟩ := Submodule.mem_sup.mp (he hp)
  obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
  have hpy : p-y ∈ I ^ (l+(r+1)) := by
    apply order_cancel (pi_ne v c)
    rw [mul_sub, ← h, add_sub_cancel_left]
    exact hw
  rw [← sub_add_cancel p y]
  apply (I ^ l * J ^ r).add_mem _ hy
  rw [pow_add] at hpy
  exact Ideal.mul_mono le_rfl ((Ideal.pow_le_pow_right (Nat.le_succ r)).trans
    (Ideal.pow_right_mono le_sup_right _)) hpy

/-- The two order conditions together imply membership in the product of
the required powers. Peel off π and cancel it from the diagonal ideal. -/
private theorem joint_mem {l r : ℕ} {p : P} (hi : p ∈ I ^ l) (hj : p ∈ J ^ r) : p ∈ G l r := by
  induction r generalizing p with
  | zero => simpa only [joint, Nat.zero_sub, pow_zero, mul_one] using hi
  | succ r ih =>
    by_cases h : r < l
    · rwa [joint, Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    obtain ⟨u, hu, x, hx, he⟩ := Submodule.mem_sup.mp (split_pi I ρ r hj)
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
    rw [← he] at hi ⊢
    have hiy : y ∈ I ^ l := order_cancel (pi_ne v c)
      ((I ^ l).add_mem_iff_left (Ideal.pow_le_pow_right (by omega : l ≤ r+1) hx) |>.mp hi)
    apply (G l (r+1)).add_mem
    · have hh : ρ ∈ J := (show Ideal.span {ρ} ≤ J from le_sup_left) (Ideal.subset_span (Set.mem_singleton _))
      rw [joint, show r+1-l = r-l+1 by omega, pow_succ', mul_left_comm]
      exact Ideal.mul_mem_mul hh (ih hiy hy)
    exact from_order (by omega) le_rfl le_sup_right hx

private theorem joint_frob {l r : ℕ} {p : P} (hp : p ∈ G l r)
    (hi : Ideal.map Ψ I ≤ I*J) (hj : Ideal.map Ψ J ≤ J) :
    Ψ p ∈ I ^ l * J ^ r := by
  have hm := Ideal.mem_map_of_mem Ψ hp
  rw [joint, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow] at hm
  have h := Ideal.mul_mono (Ideal.pow_right_mono hi l)
    (Ideal.pow_right_mono hj (r-l)) hm
  rw [mul_pow, mul_assoc, ← pow_add] at h
  exact Ideal.mul_mono le_rfl (Ideal.pow_le_pow_right (by omega)) h

private theorem factor_mem (k : ℕ) : C (d (k+1)) ∈ J := by
  obtain ⟨u, hu⟩ := (factor_assoc M v k).symm.dvd
  obtain ⟨b, hb⟩ : PowerSeries.X ∣ d (k+1) - PowerSeries.C (π * u) :=
    PowerSeries.X_dvd_iff.mpr (by rw [map_sub, PowerSeries.constantCoeff_C, hu, sub_self])
  rw [sub_eq_iff_eq_add.mp hb, map_add, map_mul, map_mul, map_mul]
  exact Ideal.add_mem _ ((show I ≤ J from le_sup_right) (Ideal.mul_mem_right _ _ h_mem))
    ((show Ideal.span {ρ} ≤ J from le_sup_left) (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))

private theorem denom_mem (n : ℕ) : C (B n) ∈ J ^ W n := by
  rw [denom, map_prod, qFactorialVal, ← Finset.prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  rw [map_pow]
  exact Ideal.pow_mem_pow (factor_mem M v i) _

private theorem denom_ratio {i n : ℕ} (h : i ≤ n) : ∃ t : S,
    B n = B i * t ∧ C t ∈ J ^ (W n - W i) := by
  let r := fun j ↦ n / Q ^ j - i / Q ^ j
  refine ⟨∏ j ∈ Finset.Icc 1 n, d j ^ r j, ?_, ?_⟩
  · rw [denom_extend M v h, denom, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, Nat.add_sub_of_le
      (Nat.div_le_div_right h : i / Q ^ j ≤ n / Q ^ j)]
  · have he : W n = W i + ∑ j ∈ Finset.Icc 1 n, r j := by
      rw [val_extend v h, qFactorialVal, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (Nat.add_sub_of_le (Nat.div_le_div_right h)).symm
    rw [he, Nat.add_sub_cancel_left, ← Finset.prod_pow_eq_pow_sum, map_prod]
    apply Ideal.prod_mem_prod
    intro j hj
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    rw [map_pow]
    exact Ideal.pow_mem_pow (factor_mem M v a) _

private theorem mapped_order (f : P →+* P) (hh : f h₀ ∈ I) (hz : f Z ∈ I) {n : ℕ} {p : P}
    (hp : p ∈ I ^ n) : f p ∈ I ^ n := by
  have he : Ideal.map f I ≤ I := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro x (rfl | hx)
    · exact hh
    · rw [Set.mem_singleton_iff.mp hx]; exact hz
  have h := Ideal.mem_map_of_mem f hp
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono he n h

private theorem diagonal_order {n : ℕ} {p : P} (hp : p ∈ I ^ n) : Δ p ∈ I ^ n :=
  mapped_order (Δ).toRingHom (by simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    rename_C] using (h_mem (H := H))) (by
    change Δ Z ∈ I
    rw [z_diag]; exact Ideal.zero_mem _) hp

private theorem tau_order {n : ℕ} {p : P} (hp : p ∈ I ^ n) : τ p ∈ I ^ n :=
  mapped_order τ (by
    rw [map_C, RingHom.comp_apply, PowerSeries.constantCoeff_X, map_zero, map_zero]
    exact Ideal.zero_mem _) (by rw [map_sub, map_X, map_X]; exact z_mem) hp

private theorem tau_eq {A : Type} [CommRing A] (p : MvPolynomial (Fin 2) (PowerSeries A)) :
    map (PowerSeries.C.comp PowerSeries.constantCoeff) p =
      map PowerSeries.C (map PowerSeries.constantCoeff p) := by rw [MvPolynomial.map_map]

section Homogeneous
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem component_order {n : ℕ} {p : P} (hp : p ∈ I ^ n) (k : ℕ) :
    homogeneousComponent k p ∈ I ^ n := by
  apply homogeneousComponent_mem_of_mem _ hp
  clear hp
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.IsHomogeneous.top _
  | succ n ih =>
    rw [pow_succ]
    apply ih.mul
    apply Ideal.homogeneous_span
    rintro x (rfl | hx)
    · exact ⟨0, isHomogeneous_C _ _⟩
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, (isHomogeneous_X S _).sub (isHomogeneous_X S _)⟩

end Homogeneous

theorem cc_ne (n : ℕ) : (B n).constantCoeff ≠ 0 := by
  intro he
  have hx := (denom_assoc M v n).dvd
  rw [he, zero_dvd_iff] at hx
  exact pow_ne_zero _ (pi_ne v c) hx

private theorem closed_to_order (l n : ℕ) :
    I ^ l * J ^ W n ≤ Ideal.span {C (B n)} ⊔ I ^ (l+1) := by
  have hle : J ^ W n ≤ I ⊔ Ideal.span {C (B n)} := by
    have hj : J ^ W n ≤ I ⊔ Ideal.span {ρ ^ W n} := by
      rw [sup_comm (Ideal.span {ρ})]
      cases W n with
      | zero =>
        rw [pow_zero, pow_zero, Ideal.span_singleton_one, Ideal.one_eq_top]
        exact le_sup_right
      | succ w => exact (split_power I ρ w).trans (sup_le_sup Ideal.mul_le_left le_rfl)
    refine hj.trans (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_))
    obtain ⟨u, hu⟩ := (denom_assoc M v n).dvd
    obtain ⟨a, ha⟩ : PowerSeries.X ∣ ϖ ^ W n - B n * PowerSeries.C u :=
      PowerSeries.X_dvd_iff.mpr (by
        rw [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
          hu, sub_self])
    rw [← map_pow, sub_eq_iff_eq_add.mp ha, map_add, map_mul, map_mul]
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mul_mem_right _ _ h_mem, _,
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), rfl⟩
  refine (Ideal.mul_mono le_rfl hle).trans ?_
  rw [Ideal.mul_sup, pow_succ, sup_comm]
  exact sup_le_sup Ideal.mul_le_right le_rfl

theorem specialize_tau (p : P) : ε (τ p) = ε p := by
  have he : (PowerSeries.constantCoeff (R := 𝓞 H)).comp PowerSeries.C = RingHom.id _ :=
    RingHom.ext PowerSeries.constantCoeff_C
  rw [tau_eq, MvPolynomial.map_map, he, MvPolynomial.map_id]

/-- In order l we can remove an integral polynomial, preserving the diagonal and
the special fibre. This is the last correction on p. 328. -/
private theorem correction {l n : ℕ} {p : P} (hp : p.IsHomogeneous n) (hd : Δ p = 0)
    (hsp : τ p ∈ I ^ (l+1))
    (h : p ∈ Ideal.span {C (B n)} ⊔ I ^ (l+1)) :
    ∃ u : P, u.IsHomogeneous n ∧ Δ u = 0 ∧ ε u = 0 ∧ p - C (B n) * u ∈ I ^ (l+1) := by
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp h
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
  let r := homogeneousComponent n t
  have hr : p - C (B n) * r ∈ I ^ (l+1) := by
    have h' := component_order hb n
    rw [eq_sub_iff_add_eq'.mpr he, map_sub, homogeneousComponent_eq_self hp,
      homogeneousComponent_C_mul] at h'
    exact h'
  let u := r - Δ r
  have hu : p - C (B n) * u ∈ I ^ (l+1) := by
    have h' := (I ^ (l+1)).sub_mem hr (diagonal_order hr)
    rw [map_sub, hd, zero_sub, map_mul, rename_C, sub_neg_eq_add] at h'
    dsimp only [u]
    rw [mul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact h'
  have hud : Δ u = 0 := by
    dsimp only [u]
    rw [map_sub, rename_rename]
    exact sub_self _
  have huh : u.IsHomogeneous n := by
    apply IsHomogeneous.sub (homogeneousComponent_mem n t)
    dsimp only [r]
    rw [rename_homogeneousComponent]
    exact homogeneousComponent_mem _ _
  refine ⟨u - τ u, huh.sub (huh.map _), ?_, ?_, ?_⟩
  · rw [map_sub, ← map_rename, hud, map_zero, sub_zero]
  · rw [map_sub, specialize_tau, sub_self]
  · have ht := (I ^ (l+1)).sub_mem hsp (tau_order hu)
    rw [map_sub, sub_sub_cancel, map_mul, map_C, RingHom.comp_apply] at ht
    have htu := order_cancel (cc_ne M v n) ht
    rw [mul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact (I ^ (l+1)).add_mem hu (Ideal.mul_mem_left _ _ htu)

/-! ### Integral numerators and the divided Frobenius step -/

local notation "L" => Localization (primeDenoms M v (Fin 2))
local notation "A" => algebraMap P L
local notation "E" => primeEnvelope M v I
local notation "σ" => locFrobenius M v (Fin 2)
local notation "δ" => dividedFrobenius M v (Fin 2)

/-- A polynomial numerator with denominator the local factorial. -/
@[expose] def represents (n : ℕ) (p : P) : Prop :=
  ∃ z : L, z ∈ E ∧ A (C (B n)) * z = A p

private theorem rep_mul {i k n : ℕ} {p q : P} (hp : represents M v i p) (hq : represents M v k q)
    (he : B n = B i * B k) : represents M v n (p*q) := by
  obtain ⟨z, hz, hz'⟩ := hp
  obtain ⟨w, hw, hw'⟩ := hq
  refine ⟨z*w, (E).mul_mem hz hw, ?_⟩
  rw [he, map_mul, map_mul, mul_mul_mul_comm, hz', hw', map_mul]

private theorem rep_scale {i n : ℕ} {t : S} {p : P} (hp : represents M v i p) (q : P)
    (he : B n = B i * t) : represents M v n (C t * (p*q)) := by
  obtain ⟨z, hz, hz'⟩ := hp
  refine ⟨z * A q, (E).mul_mem hz ((E).algebraMap_mem _), ?_⟩
  rw [he, map_mul, map_mul, mul_comm (A (C (B i))), mul_assoc, ← mul_assoc (A (C (B i))),
    hz', map_mul, map_mul]

private theorem rep_add {n : ℕ} {p q : P} (hp : represents M v n p) (hq : represents M v n q) :
    represents M v n (p+q) := by
  obtain ⟨z, hz, hz'⟩ := hp
  obtain ⟨w, hw, hw'⟩ := hq
  exact ⟨z+w, (E).add_mem hz hw, by rw [mul_add, hz', hw', map_add]⟩

private theorem rep_sub {n : ℕ} {p q : P} (hp : represents M v n p) (hq : represents M v n q) :
    represents M v n (p-q) := by
  obtain ⟨z, hz, hz'⟩ := hp
  obtain ⟨w, hw, hw'⟩ := hq
  exact ⟨z-w, (E).sub_mem hz hw, by rw [mul_sub, hz', hw', map_sub]⟩

private theorem rep_smul {n : ℕ} {p : P} (hp : represents M v n p) (a : S) :
    represents M v n (C a*p) := by
  obtain ⟨z, hz, hz'⟩ := hp
  exact ⟨A (C a)*z, (E).mul_mem ((E).algebraMap_mem _) hz, by rw [mul_left_comm, hz', map_mul]⟩

private theorem rep_int (n : ℕ) (p : P) : represents M v n (C (B n)*p) :=
  ⟨A p, (E).algebraMap_mem _, (map_mul _ _ _).symm⟩

/-- The induction hypotheses before normalization of the leading coefficient.
The joint order encodes the valuation inequality of p. 327. -/
structure Good (n : ℕ) (p : P) : Prop where
  rep : represents M v n p
  hom : p.IsHomogeneous n
  diag : Δ p = 0
  spec : τ p = Z ^ n
  ord : p ∈ I ^ depth v n
  closed : p ∈ J ^ (W n + 1)

/-- A numerator before removal of its integral part of order less than l. -/
private structure Approx (n l : ℕ) (p : P) : Prop where
  rep : represents M v n p
  hom : p.IsHomogeneous n
  diag : Δ p = 0
  ord : p ∈ Ideal.span {C (B n)} ⊔ I ^ l
  closed : p ∈ J ^ (W n + 1)

private theorem Approx.sub {n l : ℕ} {p q : P} (hp : Approx M v n l p) (hq : Approx M v n l q) :
    Approx M v n l (p-q) :=
  ⟨rep_sub M v hp.rep hq.rep, hp.hom.sub hq.hom, by rw [map_sub, hp.diag, hq.diag, sub_zero],
    Ideal.sub_mem _ hp.ord hq.ord, Ideal.sub_mem _ hp.closed hq.closed⟩

private theorem Approx.add {n l : ℕ} {p q : P} (hp : Approx M v n l p) (hq : Approx M v n l q) :
    Approx M v n l (p+q) :=
  ⟨rep_add M v hp.rep hq.rep, hp.hom.add hq.hom, by rw [map_add, hp.diag, hq.diag, add_zero],
    Ideal.add_mem _ hp.ord hq.ord, Ideal.add_mem _ hp.closed hq.closed⟩

private theorem Approx.scale {n l : ℕ} {p : P} (hp : Approx M v n l p) (a : S) :
    Approx M v n l (C a * p) :=
  ⟨rep_smul M v hp.rep a, hp.hom.C_mul _, by rw [map_mul, hp.diag, mul_zero],
    Ideal.mul_mem_left _ _ hp.ord, Ideal.mul_mem_left _ _ hp.closed⟩

private theorem approx_int {n l : ℕ} {p : P} (hp : p.IsHomogeneous n) (hd : Δ p = 0) :
    Approx M v n l (C (B n) * p) := by
  refine ⟨rep_int M v _ _, hp.C_mul _, by rw [map_mul, hd, mul_zero], ?_, ?_⟩
  · exact (show Ideal.span {C (B n)} ≤ Ideal.span {C (B n)} ⊔ I ^ l from le_sup_left)
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  rw [pow_succ]
  exact Ideal.mul_mem_mul (denom_mem M v _) ((show I ≤ J from le_sup_right) (diag_mem hd))

private theorem Z_hom (n : ℕ) : (Z ^ n).IsHomogeneous n := by
  have h : (Z).IsHomogeneous 1 := (isHomogeneous_X S _).sub (isHomogeneous_X S _)
  simpa only [one_mul] using h.pow n

private theorem Z_diag {n : ℕ} (hn : n ≠ 0) : Δ (Z ^ n) = 0 := by rw [map_pow, z_diag, zero_pow hn]

private theorem Z_special (n : ℕ) : τ (Z ^ n) = Z ^ n := by rw [map_pow, map_sub, map_X, map_X]

private theorem approx_finish {n l : ℕ} {p : P} (hp : Approx M v n (l+1) p) (hsp : τ p = Z ^ n)
    (hl : depth v n = l+1) (hn : l+1 ≤ n) : ∃ q : P, Good M v n q := by
  obtain ⟨u, hu, hd, hs, he⟩ := correction M v hp.hom hp.diag
    (by rw [hsp]; exact Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow z_mem n)) hp.ord
  have hx : Approx M v n (l+1) (p - C (B n) * u) :=
    Approx.sub M v hp (approx_int M v hu hd)
  refine ⟨_, hx.rep, hx.hom, hx.diag, ?_, hl.symm ▸ he, hx.closed⟩
  rw [map_sub, hsp, map_mul, tau_eq u, hs, map_zero, mul_zero, sub_zero]

private theorem small_good {n : ℕ} (hn : 0 < n) (hlt : n < Q) : Good M v n (Z ^ n) := by
  obtain ⟨he, hw⟩ := small M v hlt
  refine ⟨?_, Z_hom _, Z_diag hn.ne', Z_special _, ?_, ?_⟩
  · exact ⟨A _, (E).algebraMap_mem (Z ^ n), by rw [he, map_one, map_one, one_mul]⟩
  · rw [depth, ite_eq_left hlt]
    exact Ideal.pow_mem_pow z_mem _
  rw [hw, zero_add, pow_one]
  exact (show I ≤ J from le_sup_right) (diag_mem (Z_diag hn.ne'))

private theorem good_add {n r : ℕ} {p q : P} (hp : Good M v n p) (hq : Good M v r q)
    (hb : B (n+r) = B n * B r) (hw : W (n+r) = W n + W r) (hd : depth v (n+r) = depth v n) :
    Good M v (n+r) (p*q) := by
  refine ⟨rep_mul M v hp.rep hq.rep hb, hp.hom.mul hq.hom, by rw [map_mul, hp.diag, zero_mul],
    by rw [map_mul, hp.spec, hq.spec, pow_add], ?_, ?_⟩
  · rw [hd]; exact Ideal.mul_mem_right _ _ hp.ord
  rw [hw, add_right_comm, pow_add]
  exact Ideal.mul_mem_mul hp.closed (Ideal.pow_le_pow_right (Nat.le_succ _) hq.closed)

private theorem hom_cancel {p : P} {n : ℕ} (hp : (ρ * p).IsHomogeneous n) :
    p.IsHomogeneous n := by
  have he := homogeneousComponent_eq_self hp
  rw [homogeneousComponent_C_mul] at he
  exact (mul_left_cancel₀ (pi_poly_ne v c) he) ▸ homogeneousComponent_mem n p

private theorem frob_hom {p : P} {n : ℕ} (hp : p.IsHomogeneous n) :
    (Ψ p).IsHomogeneous (Q*n) := by
  exact hp.eval₂ (C.comp φ) (fun i ↦ X i ^ Q) (fun _ ↦ isHomogeneous_C _ _)
    (fun i ↦ by simpa only [one_mul] using (isHomogeneous_X S i).pow Q)

private theorem frob_diag (p : P) : Δ (Ψ p) = Ψ (Δ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [frob_C, rename_C, rename_C, frob_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, frob_X, map_pow, rename_X, map_mul, rename_X, map_mul, frob_X]

private theorem frob_tau_scalar (a : S) :
    PowerSeries.C (φ a).constantCoeff = φ (PowerSeries.C a.constantCoeff) := by
  obtain ⟨z, hz⟩ : PowerSeries.X ∣ a - PowerSeries.C a.constantCoeff :=
    PowerSeries.X_dvd_iff.mpr (by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
  have h := congrArg PowerSeries.constantCoeff (congrArg φ hz)
  rw [map_sub, map_mul, frob_h, map_sub, map_mul, map_mul, PowerSeries.constantCoeff_X,
    zero_mul, zero_mul, sub_eq_zero] at h
  rw [h, M.globalFrobenius_C, PowerSeries.constantCoeff_C]

private theorem frob_tau (p : P) : τ (Ψ p) = Ψ (τ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [frob_C, map_C, map_C, RingHom.comp_apply, RingHom.comp_apply, frob_tau_scalar, frob_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, frob_X, map_pow, map_X, map_mul, map_X, map_mul, frob_X]

private theorem z_rem : ∃ R : P, Ψ Z = Z ^ Q + ρ * R ∧ R.IsHomogeneous Q ∧ Δ R = 0 ∧ τ R = R := by
  obtain ⟨R, hR⟩ := frob_dvd M v Z
  have hh : (Z).IsHomogeneous 1 := (isHomogeneous_X S _).sub (isHomogeneous_X S _)
  have hq := q_gt v
  refine ⟨R, sub_eq_iff_eq_add'.mp hR, hom_cancel v (c := c) ?_, ?_, ?_⟩
  · rw [← hR]
    exact ((mul_one Q) ▸ frob_hom M v hh).sub (Z_hom Q)
  · apply mul_left_cancel₀ (pi_poly_ne v c)
    rw [mul_zero, ← rename_C (fun _ : Fin 2 ↦ (0 : Fin 2)) ϖ, ← map_mul, ← hR, map_sub,
      frob_diag, z_diag, map_zero, Z_diag (by omega : Q ≠ 0), sub_zero]
  · have he := congrArg τ hR
    rw [map_sub, frob_tau, map_sub, map_X, map_X, Z_special, map_mul, map_C,
      RingHom.comp_apply, PowerSeries.constantCoeff_C, hR] at he
    exact mul_left_cancel₀ (pi_poly_ne v c) he.symm

/-- Paper: Complete (III.4.3.2.5), p. 327. The initial correction has numerator
`u Z^Q - h^(Q-1) R` where `π R = ψ(Z) - Z^Q`. -/
private theorem first_good : ∃ p : P, Good M v Q p := by
  have hq := q_gt v
  obtain ⟨u, hu, hu0⟩ := first_decomp M v
  obtain ⟨R, hR, hh, hd, _⟩ := z_rem M v
  have he : B Q = d 1 ∧ W Q = 1 := by
    have he := step M v 1
    obtain ⟨h1, h2⟩ := small M v hq
    rw [mul_one, pow_one, h1, h2, map_one, mul_one, add_zero] at he
    exact he
  let p := C u * Z ^ Q - C (PowerSeries.X ^ (Q-1)) * R
  have ho : p ∈ I ^ Q := by
    apply Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow z_mem _))
    rw [map_pow]
    have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow h_mem (Q-1)) (diag_mem hd)
    rw [← pow_succ, Nat.sub_add_cancel (by omega)] at hm
    exact hm
  refine ⟨p, ?_, ((Z_hom _).C_mul _).sub (hh.C_mul _), ?_, ?_, ?_, ?_⟩
  · have hz : primeFraction M v Z ∈ E := by
      rw [primeEnvelope, Algebra.mem_sInf]
      exact fun _ h ↦ h.1 _ z_mem
    have hz' : A (C (d 1)) * primeFraction M v Z = A (Ψ Z) := by
      rw [primeFraction, Localization.mk_eq_mk'_apply, mul_comm]
      exact IsLocalization.mk'_spec _ _ _
    refine ⟨A (C u) * primeFraction M v Z - A R,
      (E).sub_mem ((E).mul_mem ((E).algebraMap_mem _) hz) ((E).algebraMap_mem _), ?_⟩
    rw [he.1, mul_sub, mul_left_comm, hz', ← map_mul, ← map_mul, ← map_sub, hu, hR,
      map_add, map_mul]
    dsimp only [p]
    congr 1
    ring
  · dsimp only [p]
    rw [map_sub, map_mul, map_mul, hd, Z_diag (by omega : Q ≠ 0), mul_zero, mul_zero, sub_zero]
  · dsimp only [p]
    rw [map_sub, map_mul, Z_special, map_C, RingHom.comp_apply, hu0, map_one, map_one, one_mul,
      map_mul, map_C, RingHom.comp_apply, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega : Q-1 ≠ 0), map_zero, map_zero, zero_mul, sub_zero]
  · have hh' := depth_power v 0
    rw [zero_add, pow_one, add_zero] at hh'
    rwa [hh']
  rw [he.2]
  exact Ideal.pow_le_pow_right hq (Ideal.pow_right_mono le_sup_right Q ho)

private theorem frob_ideal : Ideal.map Ψ I ≤ I * J ∧ Ideal.map Ψ J ≤ J := by
  have hIJ : I ≤ J := le_sup_right
  have hρ : ρ ∈ J := (show Ideal.span {ρ} ≤ J from le_sup_left) (Ideal.subset_span rfl)
  have hi : Ideal.map Ψ I ≤ I * J := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro x (rfl | hx)
    · change Ψ h₀ ∈ I * J
      rw [frob_C, frob_h, map_mul]
      exact Ideal.mul_mem_mul h_mem (factor_mem M v 0)
    rw [Set.mem_singleton_iff.mp hx]
    change Ψ Z ∈ I * J
    obtain ⟨R, hR, _, hd, _⟩ := z_rem M v
    rw [hR, mul_comm ρ]
    have he := Ideal.pow_le_pow_right (show 1+1 ≤ Q from q_gt v) (Ideal.pow_mem_pow (z_mem (H := H)) Q)
    rw [pow_succ, pow_one] at he
    exact Ideal.add_mem _ (Ideal.mul_mono le_rfl hIJ he) (Ideal.mul_mem_mul (diag_mem hd) hρ)
  refine ⟨hi, ?_⟩
  rw [Ideal.map_sup]
  refine sup_le ?_ (hi.trans Ideal.mul_le_right)
  rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
  change Ψ ρ ∈ J
  have h := Ideal.mem_of_dvd J (frob_dvd M v ρ) hρ
  have hr := Ideal.pow_le_pow_right (show 1 ≤ Q from (q_gt v).le) (Ideal.pow_mem_pow hρ Q)
  rw [pow_one] at hr
  exact (Submodule.sub_mem_iff_left _ hr).mp h

private theorem factor_diff (a : ℕ) : ϖ ∣ d 1 ^ (Q^a) - d (a+1) := by
  induction a with
  | zero => rw [pow_zero, pow_one, sub_self]; exact dvd_zero _
  | succ a ih =>
    rw [pow_succ, pow_mul, ← shift, ← sub_add_sub_cancel _ (d (a+1) ^ Q)]
    exact dvd_add (ih.trans (sub_dvd_pow_sub_pow _ _ _)) (dvd_sub_comm.mp (frob_sub M v _))

private theorem delta_poly (a : ℕ) (p : P) : ∃ t : P,
    ρ * t = C (d 1 ^ (Q^a)) * Ψ p - C (d (a+1)) * p ^ Q := by
  have h : ρ ∣ C (d 1 ^ (Q^a)) * Ψ p - C (d (a+1)) * p ^ Q := by
    rw [← sub_add_sub_cancel _ (C (d 1 ^ (Q^a)) * p ^ Q), ← mul_sub, ← sub_mul, ← map_sub]
    exact dvd_add (dvd_mul_of_dvd_right (frob_dvd M v p) _)
      (dvd_mul_of_dvd_left (map_dvd C (factor_diff M v a)) _)
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht.symm⟩

private theorem delta_rep {a : ℕ} {p t : P} (hp : represents M v (Q^a) p)
    (ht : ρ * t = C (d 1 ^ (Q^a)) * Ψ p - C (d (a+1)) * p ^ Q) :
    represents M v (Q*Q^a) t := by
  obtain ⟨z, hz, he⟩ := hp
  have hz' : δ z ∈ E := by
    rw [primeEnvelope, Algebra.mem_sInf] at hz ⊢
    exact fun D hD ↦ hD.2 _ (hz D hD)
  have hd : A ρ * δ z = σ z - z ^ Q :=
    (existsUnique_dividedFrobenius M v (Fin 2) z).exists.choose_spec
  have hr : IsRegular (A ρ) := by
    rw [isRegular_iff_mem_nonZeroDivisors]
    exact IsLocalization.map_nonZeroDivisors_le (primeDenoms M v (Fin 2)) _
      ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr (pi_poly_ne v c), rfl⟩
  refine ⟨δ z, hz', hr.1 ?_⟩
  have h1 : A (C (B (Q*Q^a))) * σ z = A (C (d 1 ^ (Q^a)) * Ψ p) := by
    have hψ := congrArg σ he
    rw [map_mul, locFrobenius, IsLocalization.map_eq, IsLocalization.map_eq, frob_C] at hψ
    rw [(step M v (Q^a)).1, map_mul, map_mul, mul_assoc, locFrobenius, hψ, map_mul]
  have h2 : A (C (B (Q*Q^a))) * z ^ Q = A (C (d (a+1)) * p ^ Q) := by
    rw [(power_step M v a).1, map_mul, map_mul, mul_assoc, map_pow, map_pow, ← mul_pow, he,
      map_mul, map_pow]
  change A ρ * _ = A ρ * A t
  rw [mul_left_comm, hd, mul_sub, h1, h2, ← map_mul, ht, map_sub]

private theorem delta_order {l w : ℕ} {x y p : P}
    (hx : x ∈ I ^ l * J ^ (w+1)) (hy : y ∈ I ^ (l+1)) (he : ρ * p = x-y) :
    p ∈ I ^ l * J ^ w ⊔ I ^ (l+1) := by
  have hh : I ^ l * J ^ (w+1) ≤ Ideal.span {ρ} * (I ^ l * J ^ w) ⊔ I ^ (l+1) := by
    rw [pow_succ' J, Ideal.sup_mul, Ideal.mul_sup, mul_left_comm _ (Ideal.span {ρ}),
      pow_succ I]
    exact sup_le_sup le_rfl (Ideal.mul_mono le_rfl Ideal.mul_le_left)
  obtain ⟨u, hu, b, hb, rfl⟩ := Submodule.mem_sup.mp (hh hx)
  obtain ⟨q, hq, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
  refine Submodule.mem_sup.mpr ⟨q, hq, p-q, order_cancel (pi_ne v c) ?_, add_sub_cancel _ _⟩
  rw [mul_sub, he, add_sub_assoc, add_sub_cancel_left]
  exact Ideal.sub_mem _ hb hy

private theorem delta_frob_mem {n : ℕ} {p : P} (hp : Good M v n p) :
    C (d 1 ^ n) * Ψ p ∈ I ^ depth v n * J ^ (W (Q*n)+1) := by
  obtain ⟨hI, hJ⟩ := frob_ideal M v
  have hx := joint_frob M v (joint_mem v (c := c) hp.ord hp.closed) hI hJ
  have hh := Ideal.mul_mem_mul (Ideal.pow_mem_pow (factor_mem M v 0) n) hx
  rw [mul_left_comm, ← pow_add, ← add_assoc, ← (step M v n).2] at hh
  rw [map_pow]
  exact hh

private theorem delta_closed {a : ℕ} {p t : P} (hp : Good M v (Q^a) p)
    (hl : 1 ≤ depth v (Q^a))
    (ht : ρ * t = C (d 1 ^ (Q^a)) * Ψ p - C (d (a+1)) * p ^ Q) :
    t ∈ J ^ (W (Q*Q^a)+1) := by
  have hx := Ideal.mul_mono
    ((Ideal.pow_le_pow_right hl).trans (show I ^ 1 ≤ J by rw [pow_one]; exact le_sup_right))
    le_rfl (delta_frob_mem M v hp)
  rw [← pow_succ' J] at hx
  have hy := Ideal.mul_mem_mul (factor_mem M v a) (Ideal.pow_mem_pow hp.closed Q)
  rw [← pow_mul, ← pow_succ'] at hy
  have he : W (Q*Q^a)+1+1 ≤ (W (Q^a)+1)*Q+1 := by
    rw [(power_step M v a).2, add_mul, one_mul]
    have := q_gt v
    omega
  have hr : ρ * t ∈ J ^ (W (Q*Q^a)+1+1) := by
    rw [ht]
    exact Ideal.sub_mem _ hx (Ideal.pow_le_pow_right he hy)
  have hh := joint_cancel v (c := c) (l := 0) (r := W (Q*Q^a)+1) (p := t)
  rw [pow_zero, one_mul, one_mul] at hh
  exact hh hr

/-- Paper: Complete (III.4.3.2.6), p. 328. Divided Frobenius gives a new numerator
whose order can be raised by subtracting an integral polynomial. -/
private theorem delta_approx {a : ℕ} {p : P} (hp : Good M v (Q^a) p) (hl : 1 ≤ depth v (Q^a)) :
    ∃ t, Approx M v (Q*Q^a) (depth v (Q^a)+1) t ∧
      ρ * t = C (d 1 ^ (Q^a)) * Ψ p - C (d (a+1)) * p ^ Q := by
  obtain ⟨t, ht⟩ := delta_poly M v a p
  have hq := q_gt v
  refine ⟨t, ⟨delta_rep M v hp.rep ht, ?_, ?_, ?_, delta_closed M v hp hl ht⟩, ht⟩
  · apply hom_cancel v (c := c)
    rw [ht]
    have hx := hp.hom.pow Q
    rw [mul_comm (Q^a)] at hx
    exact ((frob_hom M v hp.hom).C_mul _).sub (hx.C_mul _)
  · have h := congrArg Δ ht
    rw [map_mul, rename_C, map_sub, map_mul, map_mul, frob_diag, hp.diag, map_zero,
      map_pow Δ, hp.diag, zero_pow (by omega : Q ≠ 0), mul_zero, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pi_poly_ne v c)
  · have hle : depth v (Q^a)+1 ≤ depth v (Q^a) * Q := by
      have := Nat.mul_le_mul_left (depth v (Q^a)) hq
      omega
    have hy := Ideal.pow_mem_pow hp.ord Q
    rw [← pow_mul] at hy
    have h := delta_order v (c := c) (delta_frob_mem M v hp)
      (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hle hy)) ht
    exact (show I ^ depth v (Q^a) * J ^ W (Q*Q^a) ⊔ I ^ (depth v (Q^a)+1) ≤
      Ideal.span {C (B (Q*Q^a))} ⊔ I ^ (depth v (Q^a)+1) from
      sup_le (closed_to_order M v _ _) le_sup_right) h

/-! ### Correction of the special fibre

We expand the first numerator of (III.4.3.2.7) as
`(Z^Q + π R)^n`. The k-th correction uses the already constructed polynomial
of degree Q k times R^(n-k). This groups the monomial subtractions on p. 328. -/

private theorem scalar_ratio {k n : ℕ} (hk : k < n) {t : S}
    (ht : B (Q*n) = B (Q*k) * t) :
    ∃ a : 𝓞 H, π * (a * t.constantCoeff) = π ^ n * π ^ (n-k) := by
  have hpos : 0 < n := by omega
  have hlt := val_lt M v hpos
  have hne := cc_ne M v (Q*k)
  suffices π * t.constantCoeff ∣ π ^ n * π ^ (n-k) by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [mul_comm a, ← mul_assoc, ← ha]⟩
  apply (mul_dvd_mul_iff_left hne).mp
  rw [mul_left_comm, ← map_mul, ← ht]
  have he := (denom_assoc M v (Q*n)).dvd
  refine (mul_dvd_mul_left π he).trans ?_
  rw [← pow_succ', ← pow_add]
  refine Dvd.dvd.trans ?_ (mul_dvd_mul_right ((denom_assoc M v (Q*k)).symm.dvd) _)
  rw [← pow_add]
  exact pow_dvd_pow _ (by rw [(step M v n).2, (step M v k).2]; omega)

private theorem alpha (j n m : ℕ) (hn : 1 < n) :
    ∃ a : 𝓞 H, π*a = π ^ n - (d (j+1)).constantCoeff ∧ IsCoprime a (B m).constantCoeff := by
  obtain ⟨u, hu⟩ := (factor_assoc M v j).symm
  refine ⟨π ^ (n-1) - (u : 𝓞 H), ?_, ?_⟩
  · rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hn.le, hu]
  have hc : IsCoprime (π ^ (n-1) - (u : 𝓞 H)) π := by
    refine ⟨-↑(u⁻¹), ↑(u⁻¹) * π ^ (n-2), ?_⟩
    rw [mul_assoc _ _ π, ← pow_succ, show n-2+1 = n-1 by omega,
      neg_mul, mul_sub, neg_sub, sub_add_cancel, Units.inv_mul]
  exact (hc.pow_right (n := W m)).of_isCoprime_of_dvd_right (denom_assoc M v m).dvd

private theorem zero_correction {n : ℕ} (hn : 0 < n) {R : P} (hh : R.IsHomogeneous Q)
    (hd : Δ R = 0) (hs : τ R = R) :
    ∃ p : P, Approx M v (Q*n) (depth v (Q*n)) p ∧
      ρ * τ p = ρ ^ n * ((Z ^ Q) ^ 0 * (ρ*R) ^ (n-0)) := by
  have hb := (small M v (show 0 < Q by have := q_gt v; omega)).1
  obtain ⟨a, ha⟩ := scalar_ratio M v (k := 0) hn (t := B (Q*n))
    (by rw [mul_zero, hb, one_mul])
  let p := C (B (Q*n)) * R ^ n
  have hp : Approx M v (Q*n) (depth v (Q*n)) p :=
    approx_int M v (hh.pow _) (by rw [map_pow, hd, zero_pow hn.ne'])
  refine ⟨C (PowerSeries.C a) * p, Approx.scale M v hp _, ?_⟩
  have hx := congrArg (fun x : 𝓞 H ↦ (C (PowerSeries.C x) : P)) ha
  simp only [map_mul, map_pow] at hx
  dsimp only [p]
  rw [map_mul, map_mul, map_pow, hs, map_C, map_C, RingHom.comp_apply, RingHom.comp_apply,
    PowerSeries.constantCoeff_C, pow_zero, one_mul, mul_pow, Nat.sub_zero, ← mul_assoc _ _ (R ^ n),
    ← mul_assoc _ _ (R ^ n), hx, Nat.sub_zero, mul_assoc]

private theorem pos_correction {k n : ℕ} (hk : 0 < k) (hlt : k < n)
    {R : P} (hh : R.IsHomogeneous Q) (hd : Δ R = 0) (hs : τ R = R)
    {p : P} (hp : Good M v (Q*k) p) :
    ∃ q : P, Approx M v (Q*n) (depth v (Q*n)) q ∧
      ρ * τ q = ρ ^ n * ((Z ^ Q) ^ k * (ρ*R) ^ (n-k)) := by
  obtain ⟨t, ht, hj⟩ := denom_ratio M v (Nat.mul_le_mul_left Q hlt.le)
  obtain ⟨a, ha⟩ := scalar_ratio M v hlt ht
  let q := C t * (p * R ^ (n-k))
  have hq : Approx M v (Q*n) (depth v (Q*n)) q := by
    refine ⟨rep_scale M v hp.rep _ ht, ?_, ?_, ?_, ?_⟩
    · have he := (hp.hom.mul (hh.pow (n-k))).C_mul t
      rw [← Nat.mul_add, Nat.add_sub_of_le hlt.le] at he
      exact he
    · dsimp only [q]
      rw [map_mul, map_mul, hp.diag, zero_mul, mul_zero]
    · apply (show I ^ depth v (Q*n) ≤ Ideal.span {C (B (Q*n))} ⊔ I ^ depth v (Q*n) from le_sup_right)
      apply Ideal.mul_mem_left
      have hR : R ∈ I := diag_mem hd
      have he := Ideal.mul_mem_mul hp.ord (Ideal.pow_mem_pow hR (n-k))
      rw [← pow_add] at he
      exact Ideal.pow_le_pow_right (depth_increment v hk hlt.le) he
    · dsimp only [q]
      have he := Ideal.mul_mem_mul hj (Ideal.mul_mem_right (R ^ (n-k)) _ hp.closed)
      rw [← pow_add] at he
      exact Ideal.pow_le_pow_right (by omega) he
  refine ⟨C (PowerSeries.C a) * q, Approx.scale M v hq _, ?_⟩
  have hx := congrArg (fun x : 𝓞 H ↦ (C (PowerSeries.C x) : P)) ha
  simp only [map_mul, map_pow] at hx
  dsimp only [q]
  rw [map_mul, map_mul, map_mul, hp.spec, map_pow, hs, map_C, map_C, RingHom.comp_apply,
    RingHom.comp_apply, PowerSeries.constantCoeff_C, ← mul_assoc _ _ (Z ^ (Q*k) * _),
    ← mul_assoc _ _ (Z ^ (Q*k) * _), hx, mul_pow, pow_mul Z Q k]
  ring

private theorem sum_approx (n l : ℕ) (u : ℕ → P) (s : Finset ℕ)
    (h : ∀ k ∈ s, Approx M v n l (u k)) : Approx M v n l (∑ k ∈ s, u k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨⟨0, (E).zero_mem, by rw [mul_zero, map_zero]⟩, isHomogeneous_zero _ _ _,
      map_zero _, Ideal.zero_mem _, Ideal.zero_mem _⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact Approx.add M v (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h _ (Finset.mem_insert_of_mem hj))

private theorem binomial_correction {n : ℕ} (hn : 0 < n)
    (ih : ∀ k, 0 < k → k < n → ∃ p, Good M v (Q*k) p) :
    ∃ u, Approx M v (Q*n) (depth v (Q*n)) u ∧
      ρ * τ u = ρ ^ n * ((Ψ Z) ^ n - Z ^ (Q*n)) := by
  obtain ⟨R, hR, hh, hd, hs⟩ := z_rem M v
  have hex (k : ℕ) (hk : k < n) : ∃ q, Approx M v (Q*n) (depth v (Q*n)) q ∧
      ρ * τ q = ρ ^ n * ((Z ^ Q) ^ k * (ρ*R) ^ (n-k)) := by
    rcases k.eq_zero_or_pos with rfl | h
    · exact zero_correction M v hn hh hd hs
    obtain ⟨p, hp⟩ := ih k h hk
    exact pos_correction M v h hk hh hd hs hp
  choose! q hq he using hex
  let u := fun k ↦ C (n.choose k : S) * q k
  refine ⟨_, sum_approx M v _ _ u (Finset.range n)
    (fun k hk ↦ Approx.scale M v (hq k (Finset.mem_range.mp hk)) _), ?_⟩
  rw [map_sum, Finset.mul_sum, hR, add_pow, Finset.sum_range_succ,
    Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, ← pow_mul Z,
    add_sub_cancel_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only [u]
  rw [map_mul, map_natCast, map_natCast, mul_left_comm, he k (Finset.mem_range.mp hk),
    mul_comm (↑(n.choose k) : P), mul_assoc]

private theorem delta_special {a n : ℕ} {p t : P} (hp : Good M v n p)
    (ht : ρ * t = C (d 1 ^ n) * Ψ p - C (d (a+1)) * p ^ Q) :
    ρ * τ t = ρ ^ n * (Ψ Z) ^ n - C (PowerSeries.C (d (a+1)).constantCoeff) * Z ^ (Q*n) := by
  have h := congrArg τ ht
  have he : (d 1).constantCoeff = π := M.firstDivisionFactor_constantCoeff v
  rw [map_mul, map_C, RingHom.comp_apply, PowerSeries.constantCoeff_C,
    map_sub, map_mul, map_mul, frob_tau, hp.spec, map_pow Ψ, map_pow τ, hp.spec,
    ← pow_mul Z, mul_comm n Q, map_C, RingHom.comp_apply, map_pow, he, map_pow, map_pow C,
    map_C, RingHom.comp_apply] at h
  exact h

private theorem adjusted {a n : ℕ} (hn : 1 < n) {p t : P} (hp : Good M v n p)
    (ha : Approx M v (Q*n) (depth v (Q*n)) t)
    (ht : ρ * t = C (d 1 ^ n) * Ψ p - C (d (a+1)) * p ^ Q)
    (ih : ∀ k, 0 < k → k < n → ∃ p, Good M v (Q*k) p) :
    ∃ u, Approx M v (Q*n) (depth v (Q*n)) u ∧
      ∃ α : 𝓞 H, IsCoprime α (B (Q*n)).constantCoeff ∧ τ u = C (PowerSeries.C α) * Z ^ (Q*n) := by
  obtain ⟨q, hq, he⟩ := binomial_correction M v (by omega : 0 < n) ih
  obtain ⟨α, hα, hc⟩ := alpha M v a n (Q*n) hn
  refine ⟨_, Approx.sub M v ha hq, α, hc, ?_⟩
  apply mul_left_cancel₀ (pi_poly_ne v c)
  have hs := delta_special M v hp ht
  rw [map_sub, mul_sub, he, hs, ← mul_assoc ρ (C (PowerSeries.C α)), ← map_mul C,
    ← map_mul PowerSeries.C, hα, map_sub PowerSeries.C, map_pow PowerSeries.C,
    map_sub C, map_pow C]
  ring

private theorem normalize {n l : ℕ} (hn : 0 < n) {t : P} (ht : Approx M v n l t)
    {α : 𝓞 H} (hc : IsCoprime α (B n).constantCoeff)
    (he : τ t = C (PowerSeries.C α) * Z ^ n) :
    ∃ u, Approx M v n l u ∧ τ u = Z ^ n := by
  obtain ⟨a, b, h⟩ := hc
  have hz : Approx M v n l (C (B n) * Z ^ n) :=
    approx_int M v (Z_hom _) (Z_diag hn.ne')
  refine ⟨_, Approx.add M v (Approx.scale M v ht (PowerSeries.C a))
    (Approx.scale M v hz (PowerSeries.C b)), ?_⟩
  rw [map_add, map_mul, he, map_mul τ, map_mul τ, Z_special, map_C, map_C, map_C,
    RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_C, ← mul_assoc, ← mul_assoc, ← add_mul,
    ← map_mul C, ← map_mul C, ← map_add C, ← map_mul PowerSeries.C,
    ← map_mul PowerSeries.C, ← map_add PowerSeries.C, h, map_one, map_one, one_mul]

private theorem next_good {a : ℕ} {p : P} (hp : Good M v (Q^(a+1)) p)
    (ih : ∀ k, 0 < k → k < Q^(a+1) → ∃ p, Good M v (Q*k) p) :
    ∃ q, Good M v (Q*Q^(a+1)) q := by
  have hq := q_gt v
  have ht : 1 < Q^(a+1) := one_lt_pow₀ hq (by omega)
  have hl : depth v (Q*Q^(a+1)) = depth v (Q^(a+1))+1 := by
    rw [← pow_succ', depth_power, depth_power, add_assoc]
  obtain ⟨t, ha, he⟩ := delta_approx M v hp (by rw [depth_power]; omega)
  rw [← hl] at ha
  obtain ⟨u, hu, α, hα, he'⟩ := adjusted M v ht hp ha he ih
  obtain ⟨r, hr, hs⟩ := normalize M v (by positivity) hu hα he'
  rw [hl] at hr
  refine approx_finish M v hr hs hl ?_
  rw [← pow_succ', depth_power, add_assoc]
  exact depth_power_le v _

/-- Paper: Complete Lemma III.4.3.2.1, pp. 327–328. The single-place construction
by induction on the degree, using the highest base-Q digit away from prime powers. -/
theorem exists_good {n : ℕ} (hn : 0 < n) : ∃ p : P, Good M v n p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hq := q_gt v
    by_cases h : n < Q
    · exact ⟨_, small_good M v hn h⟩
    have hlog := Nat.log_pos hq (le_of_not_gt h)
    have hlo := Nat.pow_log_le_self Q hn.ne'
    have hhi := Nat.lt_pow_succ_log_self hq n
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hlog.ne'
    rw [ha] at hlo hhi
    rcases hlo.eq_or_lt with he | hlt
    · subst n
      cases a with
      | zero =>
        rw [show Nat.succ 0 = 1 by rfl, pow_one]
        exact first_good M v
      | succ a =>
        rw [pow_succ' Q (a+1)] at ih ⊢
        obtain ⟨p, hp⟩ := ih (Q^(a+1)) (by
          have := Nat.mul_le_mul_right (Q^(a+1)) hq
          have hpos : 0 < Q^(a+1) := pow_pos (by omega) _
          omega) (pow_pos (by omega) _)
        exact next_good M v hp fun k hk hlt ↦ ih _
          (Nat.mul_lt_mul_of_pos_left hlt (by omega)) (Nat.mul_pos (by omega) hk)
    obtain ⟨p, hp⟩ := ih _ hlt (pow_pos (by omega) _)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlo
    have hpos : 0 < Q^a.succ := pow_pos (by omega) _
    obtain ⟨q, hq'⟩ := ih r (by omega) (by omega)
    rw [hr] at hhi ⊢
    obtain ⟨hb, hw⟩ := split_denom M v hhi
    refine ⟨_, good_add M v hp hq' hb hw ?_⟩
    rw [depth, ite_eq_right (by omega), ← hr, ha, depth_power]
    omega

end Masullo.ADIII.LTCrystals.DividedLine
