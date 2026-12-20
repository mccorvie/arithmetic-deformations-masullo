module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Taylor

/-! Complete Theorem III.4.3.5.1, pp. 334–335. The divided powers on the
special fibre and their descent to an arbitrary realization of its quotient
by cᵣ Jᵣ. We use cancellation only before passing to the quotient. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Taylor

open NumberField IsDedekindDomain
open scoped TensorProduct
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}
local notation "B" => 𝓞 H

section Cancellation

variable {V : Type} [CommRing V] [Algebra (𝓞 H) V] (M : IntegralModel c)
local notation "C" => algebraMap B V
local notation "a" => scalarFactorial M

private theorem sum_division {x y : V} {f g : ℕ → V}
    (hf : ∀ n, C (a n) * f n = x^n) (hg : ∀ n, C (a n) * g n = y^n) (r : ℕ) :
    C (a r) * ∑ k ∈ Finset.antidiagonal r,
      C (ramifiedAddCoeff M k.1 k.2) * (f k.1 * g k.2) = (x+y)^r := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ C (ramifiedAddCoeff M i j) * (f i * g j)) r, Finset.mul_sum, add_pow]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have he := congrArg (C) (ramifiedAddCoeff_spec M i (r-i))
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at he
  simp only [map_mul, map_natCast] at he
  rw [← mul_assoc, mul_comm (C (a r)), he, ← hf, ← hg]
  ac_rfl

private def divisible : Ideal V where
  carrier := {x | ∀ n : ℕ, ∃ y, C (a n) * y = x ^ n}
  zero_mem' := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, by rw [scalarFactorial_zero, map_one, one_mul, pow_zero]⟩
    exact ⟨0, by rw [mul_zero, zero_pow hn]⟩
  add_mem' := by
    intro x y hx hy r
    choose f hf using (show ∀ n : ℕ, ∃ z, C (a n) * z = x ^ n from hx)
    choose g hg using (show ∀ n : ℕ, ∃ z, C (a n) * z = y ^ n from hy)
    exact ⟨_, sum_division M hf hg r⟩
  smul_mem' := by
    intro r x hx n
    obtain ⟨y, hy⟩ := hx n
    exact ⟨r^n*y, by rw [smul_eq_mul, mul_pow, ← hy, mul_left_comm]⟩

private theorem compose_division
    (h : ∀ k, IsLeftRegular (C (a k))) {n m : ℕ} (hm : 1 ≤ m) {x y z : V}
    (hy : C (a m) * y = x ^ m) (hz : C (a (n*m)) * z = x ^ (n*m)) :
    C (a n) * (C (ramifiedCompCoeff M n m hm) * z) = y ^ n := by
  have he := congrArg (C) (ramifiedCompCoeff_spec M n m hm)
  simp only [map_mul, map_pow] at he
  apply (h m).pow n
  change C (a m) ^ n * _ = C (a m) ^ n * _
  calc
    _ = C (ramifiedCompCoeff M n m hm) * (C (a n) * C (a m) ^ n) * z := by ac_rfl
    _ = _ := by rw [he, hz, Nat.mul_comm n, pow_mul, ← hy, mul_pow]

private theorem powers_of_divisible (I : Ideal V)
    (h : ∀ k, IsLeftRegular (C (a k))) (hd : I ≤ divisible M)
    (hm : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ I, ∀ y, C (a n) * y = x ^ n → y ∈ I) :
    Nonempty (RamifiedDividedPowers M I) := by
  classical
  have ex (n : ℕ) (x) (hx : x ∈ I) : ∃ y, C (a n) * y = x ^ n := hd hx n
  let d (n : ℕ) (x : V) := if hx : x ∈ I then (ex n x hx).choose else 0
  have eq (x) (hx : x ∈ I) (n : ℕ) : C (a n) * d n x = x ^ n := by
    simp only [d, dite_eq_left hx]
    exact (ex n x hx).choose_spec
  have mem (n) (hn : n ≠ 0) (x) (hx : x ∈ I) : d n x ∈ I := hm n hn x hx _ (eq x hx n)
  refine ⟨⟨d, fun hx ↦ dite_eq_right hx, ?_, ?_, fun hn hx ↦ mem _ hn _ hx, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    simpa only [scalarFactorial_zero, map_one, one_mul, pow_zero] using eq x hx 0
  · intro x hx
    simpa only [scalarFactorial_one, map_one, one_mul, pow_one] using eq x hx 1
  · intro n r x hx
    apply h n
    change C (a n) * _ = C (a n) * _
    rw [eq _ (I.mul_mem_left r hx), mul_pow, mul_left_comm, eq _ hx]
  · intro n m x hx
    apply (h n).mul (h m)
    have he := congrArg (C) (ramifiedMulCoeff_spec M n m)
    simp only [map_mul] at he
    change C (a n) * C (a m) * _ = C (a n) * C (a m) * _
    rw [← mul_assoc _ (C (ramifiedMulCoeff M n m)), mul_comm _ (C (ramifiedMulCoeff M n m)),
      he, eq _ hx, pow_add, ← eq x hx n, ← eq x hx m]
    ac_rfl
  · intro n x y hx hy
    apply h n
    exact (eq _ (I.add_mem hx hy) _).trans (sum_division M (eq _ hx) (eq _ hy) n).symm
  · intro n m x hm' hx
    apply h n
    exact (eq _ (mem m (Nat.ne_of_gt hm') x hx) n).trans
      (compose_division M h hm' (eq _ hx m) (eq _ hx (n*m))).symm

end Cancellation

-- Quotient construction adapted from the private quotient powers helpers
-- in RamifiedDividedPowers, here applied to E/h and its order filtration.
section QuotientPowers

variable {M : IntegralModel c} {S T : Type} [CommRing S] [Algebra (𝓞 H) S]
    [CommRing T] [Algebra (𝓞 H) T] {I : Ideal S}
    (γ : RamifiedDividedPowers M I) (q : S →ₐ[𝓞 H] T)

-- Two representatives differ by an element with the same divided powers
-- modulo the kernel as zero. Compare the two addition formulas termwise.
private theorem powers_congr_quotient (hk : RingHom.ker q.toRingHom ≤ I)
    (hs : ∀ n : ℕ, n ≠ 0 → ∀ x, q x = 0 → q (γ.dpow n x) = 0)
    {x y : S} (hx : x ∈ I) (h : q x = q y) (n : ℕ) :
    q (γ.dpow n x) = q (γ.dpow n y) := by
  have hz : q (y - x) = 0 := (map_sub q _ _).trans (sub_eq_zero.mpr h.symm)
  have hm : y - x ∈ I := hk hz
  have hd (m) : q (γ.dpow m 0) = q (γ.dpow m (y - x)) := by
    rcases eq_or_ne m 0 with rfl | hn
    · rw [γ.dpow_zero I.zero_mem, γ.dpow_zero hm]
    · rw [hs m hn _ (map_zero q), hs m hn _ hz]
  calc
    _ = q (γ.dpow n (x + 0)) := by rw [add_zero]
    _ = q (γ.dpow n (x + (y - x))) := by
      simp only [γ.dpow_add hx I.zero_mem, γ.dpow_add hx hm, map_sum, map_mul, hd]
    _ = _ := by rw [add_sub_cancel]

private theorem quotient_powers (hq : Function.Surjective q)
    (hk : RingHom.ker q.toRingHom ≤ I)
    (hs : ∀ n : ℕ, n ≠ 0 → ∀ x, q x = 0 → q (γ.dpow n x) = 0) :
    ∃ δ : RamifiedDividedPowers M (I.map q.toRingHom), γ.IsDPMorphism δ q := by
  classical
  let K := I.map q.toRingHom
  have lift (x : T) (hx : x ∈ K) : ∃ y ∈ I, q y = x :=
    (Ideal.mem_map_iff_of_surjective _ hq).mp hx
  let d (n : ℕ) (x : T) := if h : x ∈ K then q (γ.dpow n (lift x h).choose) else 0
  have hd (n : ℕ) {x : S} (hx : x ∈ I) : d n (q x) = q (γ.dpow n x) := by
    have hm : q x ∈ K := Ideal.mem_map_of_mem _ hx
    simp only [d, dite_eq_left hm]
    exact powers_congr_quotient γ q hk hs (lift _ hm).choose_spec.1 (lift _ hm).choose_spec.2 _
  refine ⟨⟨d, fun hx ↦ dite_eq_right hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    le_rfl, fun n x hx ↦ (hd n hx).symm⟩
  · intro x hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [hd _ hx, γ.dpow_zero hx, map_one]
  · intro x hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [hd _ hx, γ.dpow_one hx]
  · intro n x hn hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [hd _ hx]
    exact Ideal.mem_map_of_mem _ (γ.dpow_mem hn hx)
  · intro n a x hxq
    obtain ⟨a, rfl⟩ := hq a
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [← map_mul, hd _ (I.mul_mem_left a hx), γ.dpow_mul hx, hd _ hx, map_mul, map_pow]
  · intro n m x hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    simp only [hd _ hx, ← map_mul, γ.mul_dpow hx]
    rw [map_mul, q.commutes]
  · intro n x y hxq hyq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    obtain ⟨y, hy, rfl⟩ := lift y hyq
    rw [← map_add, hd _ (I.add_mem hx hy), γ.dpow_add hx hy]
    simp only [hd _ hx, hd _ hy, map_sum, map_mul, q.commutes]
  · intro n m x hm hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [hd _ hx, hd _ (γ.dpow_mem (Nat.ne_of_gt hm) hx), γ.dpow_comp hm hx,
      map_mul, q.commutes, hd _ hx]

private theorem quotient_powers_bound (hq : Function.Surjective q)
    {δ : RamifiedDividedPowers M (I.map q.toRingHom)} (hδ : γ.IsDPMorphism δ q) (r : ℕ)
    (h : γ.factorialFiltration r ≤ RingHom.ker q.toRingHom) : δ.factorialFiltration r = ⊥ := by
  have hf : δ.dpFiltration r ≤ (γ.dpFiltration r).map q.toRingHom := by
    rw [RamifiedDividedPowers.dpFiltration, Ideal.span_le]
    rintro _ ⟨k, x, n, hx, hn, rfl⟩
    choose y hy he using fun i ↦
      (show ∃ y ∈ I, q y = x i from (Ideal.mem_map_iff_of_surjective _ hq).mp (hx i))
    have hz : (∏ i, δ.dpow (n i) (x i)) = q (∏ i, γ.dpow (n i) (y i)) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hδ.2 _ _ (hy i), he]
    rw [hz]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k, y, n, hy, hn, rfl⟩)
  have he : (γ.factorialFiltration r).map q.toRingHom ≤ ⊥ :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ Ideal.mem_bot.mpr (h hx)
  rw [RamifiedDividedPowers.factorialFiltration, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    show q.toRingHom (algebraMap (𝓞 H) S (scalarFactorial M r)) = _ from
      q.commutes (scalarFactorial M r)] at he
  exact le_bot_iff.mp ((Ideal.mul_mono_right hf).trans he)

end QuotientPowers

variable {M : IntegralModel c} {R ι T : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing T] [Algebra (𝓞 H) T] (u : ι → R)
local notation "S" => PowerSeries B
local notation "PS" => MvPolynomial ι S
local notation "P₀" => specialFibrePoly H ι
local notation "K₀" => RingHom.ker (presentationMap H u)
local notation "D" => specialFibreEnvelope M K₀
local notation "E" => adamsEnvelope M K₀
local notation "j₀" => (Algebra.TensorProduct.includeLeft : P₀ →ₐ[B] P₀ ⊗[B] H)
local notation "ρ" => toSpecialFibreEnvelope M K₀
local notation "base" => algebraMap PS E
local notation "N" => specialOrderIdeal M K₀ 1
local notation "vD" => specialFibreToRat M K₀
local notation "Ω" => Ideal.map (AlgHom.toRingHom j₀) (specialFibreIdeal K₀)
local notation "cₙ" => (fun n ↦ algebraMap B (D) (scalarFactorial M n))

private theorem red_X : ρ (algebraMap S _ PowerSeries.X) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Scalar action on the special fibre factors through constant coefficients. -/
theorem red_scalar (s : S) : ρ (algebraMap S _ s) =
    algebraMap B (D) s.constantCoeff := by
  have hd : PowerSeries.X ∣ s - PowerSeries.C s.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨a, ha⟩ := hd
  have h := congrArg ((ρ).comp (algebraMap S _)) ha
  rw [map_sub, map_mul, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, red_X,
    zero_mul, sub_eq_zero] at h
  exact h

private theorem rational_poly (z : PS) :
    vD (ρ (base z)) = j₀ (toSpecialFibrePoly H ι z) := by
  rw [← RingHom.comp_apply ρ, ← polyToSpecialFibreEnvelope_comp,
    RingHom.comp_apply, ← RingHom.comp_apply (vD), specialFibreToRat_comp]
  rfl

private theorem rational_scalar (b : B) :
    vD (algebraMap B (D) b) = algebraMap B (P₀ ⊗[B] H) b :=
  (rational_poly u (MvPolynomial.C (PowerSeries.C b))).trans ((j₀).commutes b)

private theorem rational_unit (n : ℕ) : IsUnit (vD (cₙ n)) := by
  let j : H →ₐ[B] P₀ ⊗[B] H := Algebra.TensorProduct.includeRight
  rw [rational_scalar, ← j.commutes]
  exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective B H)).2
    (scalarFactorial_ne_zero M n))).map j

private theorem order_iff (x : D) (n : ℕ) :
    x ∈ specialOrderIdeal M K₀ n ↔ vD x ∈ (Ω) ^ n := by
  rw [specialOrderIdeal, Ideal.map_pow]
  rfl

private theorem positive_order {r : ℕ} (hr : 0 < r) : specialOrderIdeal M K₀ r ≤ N := by
  intro x hx
  rw [order_iff] at hx
  rw [order_iff, pow_one]
  exact Ideal.pow_le_self hr.ne' hx

private theorem poly_mem {z : PS} (hz : z ∈ K₀) : ρ (base z) ∈ N := by
  rw [order_iff, pow_one, rational_poly]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hz)

private theorem division_mem {n : ℕ} (hn : n ≠ 0) {x : D} (hx : x ∈ N) {y : D}
    (hy : cₙ n * y = x ^ n) : y ∈ N := by
  rw [order_iff, pow_one] at hx
  rw [order_iff, pow_one, ← Ideal.unit_mul_mem_iff_mem _ (rational_unit (M := M) u n),
    ← map_mul, hy, map_pow]
  exact Ideal.pow_mem_of_mem _ hx _ (Nat.pos_of_ne_zero hn)

private theorem red_add (x y : E) : ρ (x+y) = ρ x + ρ y := (ρ).map_add' _ _

private theorem reduce_relation {n : ℕ} {z : PS} {w w' : E}
    (hw : algebraMap S _ (PowerSeries.C (scalarFactorial M n)) * w =
      base z ^ n + algebraMap S _ PowerSeries.X * w') :
    cₙ n * ρ w = ρ (base z) ^ n := by
  have h := congrArg (ρ) hw
  rwa [map_mul, red_scalar, PowerSeries.constantCoeff_C, red_add, map_mul, red_X,
    zero_mul, add_zero, map_pow] at h

variable [Finite ι] [Algebra.Smooth (𝓞 H) R]

private theorem regular (hu : Function.Surjective (presentationMap H u)) (n : ℕ) :
    IsLeftRegular (cₙ n) := by
  intro x y he
  apply specialFibreToRat_injective M (inferInstance : Algebra.Smooth B R) u hu
  apply (rational_unit (M := M) u n).isRegular.left
  change vD (cₙ n) * vD x = vD (cₙ n) * vD y
  rw [← map_mul, ← map_mul]
  exact congrArg (vD) he

private theorem poly_divisible (hu : Function.Surjective (presentationMap H u))
    {z : PS} (hz : z ∈ K₀) : ρ (base z) ∈ divisible M := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by rw [scalarFactorial_zero, map_one, one_mul, pow_zero]⟩
  obtain ⟨w, w', -, hw⟩ := generator_relation (M := M) u hu z hz n hn
  exact ⟨_, reduce_relation u hw⟩

private theorem representative (hu : Function.Surjective (presentationMap H u)) (w : E) :
    ∃ p, ρ w - ρ (base p) ∈ (N) ⊓ divisible M := by
  let G := (N) ⊓ divisible M
  refine envelope_induction u hu (C := fun x ↦ ∃ p, ρ x - ρ (base p) ∈ G) ?_ ?_ ?_ ?_ ?_ w
  · intro z
    exact ⟨z, by rw [sub_self]; exact G.zero_mem⟩
  · intro m hm z hz v v' hv
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, sub_zero]
    have he := reduce_relation u hv
    refine ⟨division_mem u (Nat.ne_of_gt hm) (poly_mem u hz) he, ?_⟩
    intro n
    obtain ⟨a, ha⟩ := poly_divisible (M := M) u hu hz (n*m)
    exact ⟨_, compose_division M (regular u hu) hm he ha⟩
  · rintro x y ⟨p, hp⟩ ⟨r, hr⟩
    refine ⟨p + r, ?_⟩
    rw [red_add, map_add, red_add, add_sub_add_comm]
    exact G.add_mem hp hr
  · rintro x y ⟨p, hp⟩ ⟨r, hr⟩
    refine ⟨p * r, ?_⟩
    rw [map_mul, map_mul, map_mul, show ρ x * ρ y - ρ (base p) * ρ (base r) =
      (ρ x - ρ (base p)) * ρ y + ρ (base p) * (ρ y - ρ (base r)) by ring]
    exact G.add_mem (G.mul_mem_right _ hp) (G.mul_mem_left _ hr)
  · intro x y hx
    rw [red_add, map_mul, red_X, zero_mul, add_zero]
    exact hx

/-- The augmentation of the integral envelope at order one descends to
the special fibre. Its kernel is the first order ideal, generated by the
divided polynomial relations, and on that ideal all divisions exist. -/
theorem special_augmentation (hu : Function.Surjective (presentationMap H u))
    (f : E →+* R) (hf : f.comp (base) = presentationMap H u)
    (hk : hFactorialFiltration M K₀ (presentationMap_ker_mem_h (H := H) u) 1 ≤ RingHom.ker f) :
    ∃ e : D →+* R, (∀ z, e (ρ (base z)) = presentationMap H u z) ∧
      RingHom.ker e = N ∧ Nonempty (RamifiedDividedPowers M (N)) := by
  have h0 : f (algebraMap S _ PowerSeries.X) = 0 :=
    (DFunLike.congr_fun hf (MvPolynomial.C PowerSeries.X)).trans (presentationMap_ker_mem_h u)
  have hle : RingHom.ker (ρ) ≤ RingHom.ker f := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    rw [RingHom.mem_ker, map_mul, h0, zero_mul]
  have ho : Function.Surjective (ρ) := Ideal.Quotient.mk_surjective
  let e := (ρ).liftOfSurjective ho ⟨f, hle⟩
  have he (x) : e (ρ x) = f x := (ρ).liftOfSurjective_comp_apply _ _ _
  have hp (z) : e (ρ (base z)) = presentationMap H u z :=
    (he _).trans (DFunLike.congr_fun hf _)
  have hN : N ≤ RingHom.ker e := by
    intro x hx
    have ha := (hFactorialFiltration_cofinal M (inferInstance : Algebra.Smooth B R) u hu 1 le_rfl).1
    have hm : x ∈ (specialFactorialSystem M K₀).level 1 := by
      rw [specialFactorialSystem_level, scalarFactorial_one, map_one, Ideal.span_singleton_one,
        Ideal.top_mul]
      exact hx
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ ho).mp (ha hm)
    exact (he _).trans (hk hy)
  have hker : RingHom.ker e ≤ (N) ⊓ divisible M := by
    intro x hx
    obtain ⟨y, rfl⟩ := ho x
    obtain ⟨p, h⟩ := representative (M := M) u hu y
    have h' : ρ (base p) ∈ RingHom.ker e := by
      simpa only [sub_sub_cancel] using (RingHom.ker e).sub_mem hx (hN h.1)
    have hK : p ∈ K₀ := (hp _).symm.trans (RingHom.mem_ker.mp h')
    have hm : ρ (base p) ∈ (N) ⊓ divisible M := ⟨poly_mem u hK, poly_divisible u hu hK⟩
    simpa only [sub_add_cancel] using ((N) ⊓ divisible M).add_mem h hm
  refine ⟨e, hp, le_antisymm (hker.trans inf_le_left) hN, powers_of_divisible M (N)
    (regular u hu) (hN.trans (hker.trans inf_le_right)) ?_⟩
  exact fun _ hn _ hx _ hy ↦ division_mem u hn hx hy

-- Compare the order filtration after tensoring with the fraction field.
private theorem order_power (γ : RamifiedDividedPowers M (N))
    {x : D} (hx : x ∈ N) (n r : ℕ) :
    γ.dpow n x ∈ specialOrderIdeal M K₀ r ↔ (vD x) ^ n ∈ (Ω) ^ r := by
  rw [order_iff, ← Ideal.unit_mul_mem_iff_mem _ (rational_unit (M := M) u n),
    ← map_mul, ← γ.pow_eq_scalarFactorial_mul_dpow hx, map_pow]

private theorem filtration_order (γ : RamifiedDividedPowers M (N)) (r : ℕ) :
    γ.dpFiltration r ≤ specialOrderIdeal M K₀ r := by
  rw [RamifiedDividedPowers.dpFiltration, Ideal.span_le]
  rintro _ ⟨k, x, d, hx, hd, rfl⟩
  apply (order_iff u _ _).mpr
  rw [map_prod]
  apply Ideal.pow_le_pow_right hd
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Ideal.prod_mem_prod fun i _ ↦ ?_
  rw [← order_iff, order_power u γ (hx i)]
  have hi := (order_iff u _ _).mp (hx i)
  rw [pow_one] at hi
  exact Ideal.pow_mem_pow hi _

private theorem level_stable (γ : RamifiedDividedPowers M (N)) (r : ℕ+) {n : ℕ} (hn : n ≠ 0)
    {x : D} (hx : x ∈ (specialFactorialSystem M K₀).level r.val) :
    γ.dpow n x ∈ (specialFactorialSystem M K₀).level r.val := by
  rw [specialFactorialSystem_level, Ideal.mem_span_singleton_mul] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  have him : y ∈ N := positive_order u r.pos hy
  have hmem : γ.dpow n y ∈ specialOrderIdeal M K₀ r.val :=
    (order_power u γ him _ _).mpr (Ideal.pow_mem_of_mem _ ((order_iff u _ _).mp hy)
      _ (Nat.pos_of_ne_zero hn))
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [γ.dpow_mul him, pow_succ', mul_assoc]
  exact ⟨_, Ideal.mul_mem_left _ _ hmem, rfl⟩

/-- The quotient by cᵣ Jᵣ has divided powers with bound r and the correct
values on every divided generator of the integral envelope. -/
theorem special_powers (hu : Function.Surjective (presentationMap H u))
    (γ : RamifiedDividedPowers M (N)) (r : ℕ+) (q : D →ₐ[B] T) (hq : Function.Surjective q)
    (hk : RingHom.ker q.toRingHom = (specialFactorialSystem M K₀).level r.val)
    (I : Ideal T) (hi : (N).map q.toRingHom = I) :
    ∃ δ : RamifiedDividedPowers M I,
      δ.factorialFiltration r.val = ⊥ ∧ Respects u δ (q.toRingHom.comp (ρ)) := by
  subst I
  have hl : RingHom.ker q.toRingHom ≤ N := by
    rw [hk, specialFactorialSystem_level]
    exact Ideal.mul_le_right.trans (positive_order u r.pos)
  have hδ (n) (hn : n ≠ 0) (x) (hx : q x = 0) : q (γ.dpow n x) = 0 :=
    hk.ge (level_stable u γ r hn (hk.le hx))
  obtain ⟨δ, hd⟩ := quotient_powers γ q hq hl hδ
  refine ⟨δ, quotient_powers_bound γ q hq hd _ ?_, ?_⟩
  · rw [hk, specialFactorialSystem_level, RamifiedDividedPowers.factorialFiltration]
    exact Ideal.mul_mono_right (filtration_order u γ _)
  intro n z hz w w' hw
  have he : ρ w = γ.dpow n (ρ (base z)) := regular u hu n ((reduce_relation u hw).trans
    (γ.pow_eq_scalarFactorial_mul_dpow (poly_mem u hz) n))
  exact (congrArg q he).trans (hd.2 _ _ (poly_mem u hz))

end Masullo.ADIII.LTCrystals.Taylor
