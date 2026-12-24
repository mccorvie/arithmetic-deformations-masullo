module

public import Masullo.PartI.Chapter1.Envelopes.IntegralSpecialFibre
public import Masullo.PartI.Chapter1.Jackson.AllOrdersDerivative
public import Masullo.PartI.Chapter3.HodgeTate.EnlargedCompletions

/-! # Jackson differentiation on the all-orders Adams algebra

Complete, Lemma I.1.5.1.1, pp. 40–41. The algebra `B⁺` in the cyclotomic localization
identifies with the Adams enlargement in the localization also inverting nonzero integers.
The Jackson difference equation gives the derivative on this algebra. Clearing a scalar
denominator reduces the order estimate to polynomial differentiation on rational jets.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Scholze.RelativeNerve

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "L[" n "]" => Localization (adamsDenoms P[n])
local notation "C[" n "]" => Localization (commonDenominators n)

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-! ### Comparing the two realizations of B⁺ -/

/-- Every cyclotomic denominator is inverted in the common localization. -/
theorem adamsDenoms_le_common (e : ℕ) : adamsDenoms P[e] ≤ commonDenominators e :=
  Submonoid.closure_le.mpr fun _ ⟨_, hm, hx⟩ => hx ▸ cycl_mem_commonDenominators e hm

/-- The inclusion from the cyclotomic localization into the common localization. -/
@[expose] def adamsToCommon (e : ℕ) : L[e] →ₐ[P[e]] C[e] where
  toRingHom := IsLocalization.map (T := commonDenominators e) _ (RingHom.id P[e])
    (fun {_} hs => adamsDenoms_le_common e hs)
  commutes' x := IsLocalization.map_eq _ x

theorem adamsToCommon_injective (e : ℕ) : Function.Injective (adamsToCommon e) := by
  have hle : commonDenominators e ≤ nonZeroDivisors P[e] := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ (⟨m, _, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact mem_nonZeroDivisors_of_ne_zero
        (MvPolynomial.C_ne_zero.mpr (Polynomial.cyclotomic_ne_zero m ℤ))
    · exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hn)
  have h₀ : 0 ∉ commonDenominators e := fun hz => nonZeroDivisors.ne_zero (hle hz) rfl
  exact IsLocalization.map_injective_of_injective' (adamsDenoms P[e]) P[e] C[e]
    (f := RingHom.id P[e]) (Rₘ := L[e]) (N := commonDenominators e)
    (fun {_} hs => adamsDenoms_le_common e hs) h₀ Function.injective_id

/-- Clearing a cyclotomic denominator identifies the two maps out of the tensor product. -/
theorem adamsToCommon_multiplication (b : U.toAmbient.Bf U.J) :
    adamsToCommon e (U.toAmbient.multiplication U.J b) = U.toCommon b := by
  obtain ⟨s, hs, x, hx⟩ := exists_clear U b
  have h₁ := congrArg ((adamsToCommon e).comp (U.toAmbient.multiplication U.J)) hx
  have h₂ := congrArg U.toCommon hx
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h₁ h₂
  exact (IsLocalization.map_units C[e] ⟨s, adamsDenoms_le_common e hs⟩).mul_left_cancel
    (h₁.trans h₂.symm)

/-- The mixed-order generators have the same numerator and denominator in both rings. -/
theorem adamsToCommon_fraction (x : P[e]) {m : ℕ} (hm : 1 < m) :
    adamsToCommon e (U.toAmbient.adamsFraction x hm) =
      frac (U.toAmbient.lambda.adams m x) hm := by
  have he := IsLocalization.map_mk' (M := adamsDenoms P[e]) (T := commonDenominators e)
    («S» := L[e]) (Q := C[e]) (g := RingHom.id P[e]) (fun {_} hs => adamsDenoms_le_common e hs)
    (U.toAmbient.lambda.adams m x) ⟨_, cyclotomic_mem_adamsDenoms P[e] hm⟩
  exact (congrArg (adamsToCommon e) (Localization.mk_eq_mk'_apply _ _)).trans
    (he.trans (Localization.mk_eq_mk'_apply _ _).symm)

section

private def allOrdersInclusion : U.toAmbient.allOrders U.J →ₐ[S] C[e] :=
  ((adamsToCommon e).comp (U.toAmbient.allOrders U.J).val).restrictScalars S

private theorem allOrders_range : (allOrdersInclusion U).range = U.enlarged .ad := by
  apply le_antisymm
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    change adamsToCommon e z ∈ U.enlarged .ad
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨b, rfl⟩ | ⟨x, hx, m, hm, h₂, rfl⟩
      · rw [adamsToCommon_multiplication]
        exact (U.toEnlarged .ad b).property
      · rw [adamsToCommon_fraction]
        exact Algebra.subset_adjoin (Or.inr ⟨x, hx, m, h₂, rfl⟩)
    | algebraMap x =>
      rw [AlgHom.commutes, ← U.toCommon.commutes x]
      exact (U.toEnlarged .ad _).property
    | add x y _ _ hx hy => rw [map_add]; exact (U.enlarged .ad).add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact (U.enlarged .ad).mul_mem hx hy
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨b, rfl⟩ | ⟨x, hx, m, hm, rfl⟩)
    · exact ⟨U.toAmbient.toAllOrders U.J b, adamsToCommon_multiplication U b⟩
    · exact ⟨⟨_, U.toAmbient.adamsFraction_mem_allOrders hx hm.one_lt hm⟩,
        adamsToCommon_fraction U x hm.one_lt⟩

private def allOrdersAlgEquiv : U.toAmbient.allOrders U.J ≃ₐ[S] U.enlarged .ad :=
  (AlgEquiv.ofInjective (allOrdersInclusion U)
    ((adamsToCommon_injective e).comp Subtype.val_injective)).trans
      (Subalgebra.equivOfEq _ _ (allOrders_range U))

end

/-- Paper: Complete Equation (I.1.2.2.3), p. 32, and §I.3.1.2, p. 74.
The all-orders algebra is the Adams enlargement, via the inclusion of localizations. -/
def allOrdersEquiv : U.toAmbient.allOrders U.J ≃+* U.enlarged .ad :=
  (allOrdersAlgEquiv U).toRingEquiv

theorem allOrdersEquiv_apply (x : U.toAmbient.allOrders U.J) :
    (allOrdersEquiv U x : C[e]) = adamsToCommon e x := by rfl

theorem allOrdersEquiv_toAllOrders (x : U.toAmbient.Bf U.J) :
    allOrdersEquiv U (U.toAmbient.toAllOrders U.J x) = U.toEnlarged .ad x :=
  Subtype.ext (adamsToCommon_multiplication U x)

/-- Realize the Adams enlargement back in the cyclotomic localization. -/
def inclAd : U.enlarged .ad →ₐ[S] L[e] :=
  ((U.toAmbient.allOrders U.J).val.restrictScalars S).comp (allOrdersAlgEquiv U).symm.toAlgHom

theorem inclAd_allOrdersEquiv (x : U.toAmbient.allOrders U.J) :
    inclAd U (allOrdersEquiv U x) = x :=
  congrArg Subtype.val ((allOrdersAlgEquiv U).symm_apply_apply x)

theorem adamsToCommon_inclAd (x : U.enlarged .ad) :
    adamsToCommon e (inclAd U x) = x :=
  congrArg Subtype.val ((allOrdersAlgEquiv U).apply_symm_apply x)

theorem inclAd_injective : Function.Injective (inclAd U) :=
  Subtype.val_injective.comp (allOrdersAlgEquiv U).symm.injective

/-! ### Differentiating the Adams generators -/

section

private theorem hX_ne_zero (i : Fin e) :
    MvPolynomial.C h * (MvPolynomial.X i : P[e]) ≠ 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i)

private theorem k_cancel (i : Fin e) {x y : L[e]} (hxy : k i * x = k i * y) : x = y :=
  (isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap (adamsDenoms P[e]) L[e]
      (mem_nonZeroDivisors_of_ne_zero (hX_ne_zero i)))).left hxy

private theorem toric_adams_X (i : Fin e) {m : ℕ} (hm : m ≠ 0) :
    U.toAmbient.lambda.adams m (MvPolynomial.X i) = MvPolynomial.X i ^ m := by
  induction m using Nat.recOnMul with
  | zero => exact (hm rfl).elim
  | one => rw [U.toAmbient.lambda.adams_one, AddMonoidHom.id_apply, pow_one]
  | prime p hp => exact U.toric ⟨p, hp⟩ i
  | mul a b ha hb =>
    obtain ⟨ha₀, hb₀⟩ := mul_ne_zero_iff.mp hm
    rw [← U.toAmbient.special.adams_adams, hb hb₀, ← U.toAmbient.special.coe_adamsRingHom ha₀,
      map_pow, U.toAmbient.special.coe_adamsRingHom ha₀, ha ha₀, ← pow_mul]

private theorem shift_adams (i : Fin e) (m : ℕ) (x : P[e]) :
    jacksonShift i (U.toAmbient.lambda.adams m x) =
      U.toAmbient.lambda.adams m (jacksonShift i x) := by
  induction m using Nat.recOnMul generalizing x with
  | zero => rw [U.toAmbient.lambda.adams_zero, AddMonoidHom.zero_apply,
      AddMonoidHom.zero_apply, map_zero]
  | one => rw [U.toAmbient.lambda.adams_one, AddMonoidHom.id_apply, AddMonoidHom.id_apply]
  | prime p hp => exact jacksonShift_adams U.toAmbient U.toric ⟨p, hp⟩ i x
  | mul a b ha hb => rw [← U.toAmbient.special.adams_adams, ha, hb, U.toAmbient.special.adams_adams]

end

/-- Paper: Complete Lemma I.1.5.1.1 (proof), p. 41. The toric chain rule of
(I.1.5.1.2) holds for every positive Adams order. -/
theorem jacksonPolynomial_adams_of_ne_zero (i : Fin e) {m : ℕ} (hm : m ≠ 0) (x : P[e]) :
    jacksonPolynomial i (U.toAmbient.lambda.adams m x) =
      MvPolynomial.C (qInt m) * MvPolynomial.X i ^ (m - 1) *
        U.toAmbient.lambda.adams m (jacksonPolynomial i x) := by
  let A := U.toAmbient.special.adamsRingHom hm
  have hA : (A : P[e] → P[e]) = U.toAmbient.lambda.adams m :=
    U.toAmbient.special.coe_adamsRingHom hm
  have hq : A (MvPolynomial.C Polynomial.X) = (MvPolynomial.C Polynomial.X : P[e]) ^ m :=
    (congrFun hA _).trans (U.toAmbient.adams_q m hm)
  have hX : A (MvPolynomial.X i) = MvPolynomial.X i ^ m :=
    (congrFun hA _).trans (toric_adams_X U i hm)
  have hh : A (MvPolynomial.C h) = MvPolynomial.C h * MvPolynomial.C (qInt m) := by
    have hgeom : h * qInt m = Polynomial.X ^ m - 1 := by rw [qInt_eq_sum, h, mul_geom_sum]
    rw [← map_mul MvPolynomial.C, hgeom]
    simp only [h, map_sub, map_pow, map_one, hq]
  have hdiff := congrArg A (jacksonPolynomial_difference i x)
  rw [map_mul, map_mul, map_sub, hh, hX, hA] at hdiff
  apply mul_left_cancel₀ (hX_ne_zero i)
  rw [jacksonPolynomial_difference, shift_adams, ← hdiff]
  have hp : (MvPolynomial.X i : P[e]) ^ m =
      MvPolynomial.X i ^ (m - 1) * MvPolynomial.X i := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
  rw [hp]
  ring

section

private theorem shift_poly (i : Fin e) (x : P[e]) :
    shiftAdams i (algebraMap P[e] _ x) = algebraMap P[e] _ (jacksonShift i x) :=
  IsLocalization.map_eq (g := (jacksonShift i).toRingHom) (adamsDenoms_le_shift i) x

private theorem shift_scalar (i : Fin e) (s : S) :
    shiftAdams i (algebraMap S L[e] s) = algebraMap S L[e] s := by
  rw [IsScalarTower.algebraMap_apply S P[e] L[e], shift_poly, AlgHom.commutes]

private theorem difference_poly (i : Fin e) (x : P[e]) :
    k i * algebraMap P[e] L[e] (jacksonPolynomial i x) =
      shiftAdams i (algebraMap P[e] _ x) - algebraMap P[e] _ x := by
  rw [shift_poly, ← map_sub, ← jacksonPolynomial_difference, map_mul]
  rfl

/-- Paper: Complete Lemma I.1.5.1.1 (proof), p. 41. The derivative of an Adams
fraction is polynomial because the cyclotomic denominator divides the q-integer. -/
private theorem difference_fraction (i : Fin e) (x : P[e]) {m : ℕ} (hm : 1 < m) :
    ∃ w : P[e], k i * algebraMap P[e] L[e] w =
      shiftAdams i (U.toAmbient.adamsFraction x hm) - U.toAmbient.adamsFraction x hm := by
  have hd : Polynomial.cyclotomic m ℤ ∣ qInt m := by
    rw [qInt_eq_sum]
    exact Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ (dvd_refl m) hm.ne'
  obtain ⟨s, hs⟩ := hd
  let w := MvPolynomial.C s * MvPolynomial.X i ^ (m - 1) *
    U.toAmbient.lambda.adams m (jacksonPolynomial i x)
  have hw : algebraMap S P[e] (Polynomial.cyclotomic m ℤ) * w =
      jacksonPolynomial i (U.toAmbient.lambda.adams m x) := by
    rw [jacksonPolynomial_adams_of_ne_zero U i (by omega), hs, map_mul, MvPolynomial.algebraMap_eq]
    simp only [w, mul_assoc]
  refine ⟨w, ?_⟩
  apply (IsLocalization.map_units L[e] ⟨_, cyclotomic_mem_adamsDenoms P[e] hm⟩).mul_left_cancel
  have hc := U.toAmbient.cyclotomic_mul_adamsFraction x hm
  have hσ := congrArg (shiftAdams i) hc
  rw [map_mul, shift_poly, AlgHom.commutes] at hσ
  rw [mul_left_comm, ← map_mul, hw, difference_poly, mul_sub, hσ, hc]

end

/-! ### Restriction of the Jackson operator -/

section

/-- Paper: Complete Lemma I.1.5.1.1 (proof), p. 41. The twisted product rule
propagates the difference equation from the generators to B⁺. -/
private theorem difference_mem (i : Fin e) {z : L[e]} (hz : z ∈ U.toAmbient.allOrders U.J) :
    ∃ w ∈ U.toAmbient.allOrders U.J, k i * w = shiftAdams i z - z := by
  let A := U.toAmbient.allOrders U.J
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨b, rfl⟩ | ⟨x, _, m, hm, _, rfl⟩
    · exact ⟨_, (U.toAmbient.toAllOrders U.J (fractionPartial U i b)).property,
        incl_derivative U i b⟩
    · obtain ⟨w, hw⟩ := difference_fraction U i x hm
      exact ⟨_, A.algebraMap_mem w, hw⟩
  | algebraMap x => exact ⟨_, A.algebraMap_mem _, difference_poly i x⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha, hda⟩ := ihx
    obtain ⟨b, hb, hdb⟩ := ihy
    refine ⟨a + b, A.add_mem ha hb, ?_⟩
    rw [mul_add, hda, hdb, map_add, add_sub_add_comm]
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha, hda⟩ := ihx
    obtain ⟨b, hb, hdb⟩ := ihy
    have hσ : shiftAdams i x ∈ A := by
      rw [sub_eq_iff_eq_add.mp hda.symm]
      exact A.add_mem (A.mul_mem (A.algebraMap_mem _) ha) hx
    refine ⟨a * y + shiftAdams i x * b, A.add_mem (A.mul_mem ha hy) (A.mul_mem hσ hb), ?_⟩
    rw [mul_add, ← mul_assoc, hda, mul_left_comm (k i), hdb, map_mul, sub_mul, mul_sub]
    exact (add_comm _ _).trans (sub_add_sub_cancel _ _ _)

private theorem exists_difference (i : Fin e) (x : U.enlarged .ad) :
    ∃ y : U.enlarged .ad, k i * inclAd U y = shiftAdams i (inclAd U x) - inclAd U x := by
  obtain ⟨z, rfl⟩ := (allOrdersEquiv U).surjective x
  obtain ⟨w, hw, hd⟩ := difference_mem U i z.property
  refine ⟨allOrdersEquiv U ⟨w, hw⟩, ?_⟩
  rw [inclAd_allOrdersEquiv, inclAd_allOrdersEquiv]
  exact hd

private theorem exists_partialAd (i : Fin e) :
    ∃ D : U.enlarged .ad →ₗ[S] U.enlarged .ad,
      ∀ x, k i * inclAd U (D x) = shiftAdams i (inclAd U x) - inclAd U x := by
  choose D hD using exists_difference U i
  refine ⟨{ toFun := D, map_add' := ?_, map_smul' := ?_ }, hD⟩
  · intro x y
    apply inclAd_injective U
    apply k_cancel i
    rw [hD, map_add, map_add, map_add, mul_add, hD, hD, add_sub_add_comm]
  · intro s x
    apply inclAd_injective U
    apply k_cancel i
    rw [RingHom.id_apply, hD, map_smul (inclAd U), map_smul (inclAd U),
      Algebra.smul_def, Algebra.smul_def, map_mul, shift_scalar, mul_left_comm, hD, mul_sub]

end

/-- Paper: Complete Lemma I.1.5.1.1, pp. 40–41. The S-linear Jackson derivative
on the all-orders Adams enlargement B⁺. -/
def partialAd (i : Fin e) : U.enlarged .ad →ₗ[S] U.enlarged .ad :=
  (exists_partialAd U i).choose

/-- Paper: Complete §I.1.5.1, p. 40. Multiplication by hXᵢ gives the coordinate
difference in the cyclotomic localization, which determines the derivative uniquely. -/
theorem partialAd_spec (i : Fin e) (x : U.enlarged .ad) :
    k i * inclAd U (partialAd U i x) = shiftAdams i (inclAd U x) - inclAd U x :=
  (exists_partialAd U i).choose_spec x

/-- The Adams derivative extends the given Jackson operator on B. -/
theorem partialAd_toEnlarged (i : Fin e) (b : U.toAmbient.Bf U.J) :
    partialAd U i (U.toEnlarged .ad b) = U.toEnlarged .ad (fractionPartial U i b) := by
  apply inclAd_injective U
  apply k_cancel i
  rw [partialAd_spec, ← allOrdersEquiv_toAllOrders, ← allOrdersEquiv_toAllOrders,
    inclAd_allOrdersEquiv, inclAd_allOrdersEquiv]
  exact (incl_derivative U i b).symm

/-! ### Rational order and the factorial weight -/

/-- A single cyclotomic denominator clears both an element and its derivative.
The second numerator is the polynomial Jackson derivative of the first. -/
theorem partialAd_clear (i : Fin e) (x : U.enlarged .ad) (s : adamsDenoms P[e]) (p : P[e])
    (he : inclAd U x * algebraMap P[e] L[e] s = algebraMap P[e] L[e] p) :
    inclAd U (partialAd U i x) * algebraMap P[e] L[e] s =
      algebraMap P[e] L[e] (jacksonPolynomial i p) := by
  have hs : shiftAdams i (algebraMap P[e] L[e] s) = algebraMap P[e] L[e] s := by
    have hle : adamsDenoms P[e] ≤ MonoidHom.mrange (algebraMap S P[e]) := by
      refine Submonoid.closure_le.mpr ?_
      rintro _ ⟨m, _, rfl⟩
      exact ⟨Polynomial.cyclotomic m ℤ, rfl⟩
    obtain ⟨a, ha⟩ := hle s.property
    rw [shift_poly, ← ha, AlgHom.commutes]
  have hσ := congrArg (shiftAdams i) he
  rw [map_mul, hs] at hσ
  apply k_cancel i
  rw [← mul_assoc, partialAd_spec, sub_mul, hσ, he, difference_poly]

/-- The Taylor expansion of an Adams element is independent of which localization
is used to represent it. -/
theorem adamsTaylor_inclAd (r : ℕ) (x : U.enlarged .ad) :
    adamsTaylor U r (inclAd U x) = U.taylorExpansion r x := by
  have he : adamsTaylor U r = (U.taylorExpansion r).comp (adamsToCommon e).toRingHom := by
    apply IsLocalization.ringHom_ext (adamsDenoms P[e])
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, adamsTaylor_algebraMap,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
      ToricPresentation.taylorExpansion, IsLocalization.lift_eq]
  rw [he, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, adamsToCommon_inclAd]

/-- Paper: Complete Lemma I.1.5.1.1 (proof), p. 41. The Jackson derivative on B⁺
lowers rational order along (h,J) by at most one, also at the step from one to zero. -/
theorem partialAd_F (i : Fin e) {r : ℕ} {x : U.enlarged .ad}
    (hx : x ∈ U.Fν .ad (r + 1)) : partialAd U i x ∈ U.Fν .ad r := by
  obtain ⟨⟨p, s⟩, he⟩ := IsLocalization.surj (adamsDenoms P[e]) (inclAd U x)
  have ht : U.toPresentation.toT (r + 1) p = 0 := by
    have hx' : U.taylorExpansion (r + 1) x = 0 := hx
    rw [← adamsTaylor_algebraMap U, ← he, map_mul, adamsTaylor_inclAd, hx', zero_mul]
  have hd : U.toPresentation.toT r (jacksonPolynomial i p) = 0 := by
    have ht' : U.toPresentation.jacksonTrunc i r (U.toPresentation.toT (r + 1) p) =
        U.toPresentation.toT r (jacksonPolynomial i p) :=
      (U.toPresentation.exists_jacksonTrunc i r).exists.choose_spec p
    rw [← ht', ht, map_zero]
  have hd' := congrArg (adamsTaylor U r) (partialAd_clear U i x s p he)
  rw [map_mul, adamsTaylor_inclAd, adamsTaylor_algebraMap, adamsTaylor_algebraMap, hd] at hd'
  exact (isUnit_toT_adams U r s).mul_right_cancel (hd'.trans (zero_mul _).symm)

/-- Paper: Complete Lemma I.1.5.1.1 (proof), p. 41. Since dᵣ divides dᵣ₊₁,
the derivative sends Gᵣ₊₁ of B⁺ into Gᵣ. -/
theorem partialAd_G (i : Fin e) {r : ℕ} {x : U.enlarged .ad}
    (hx : x ∈ U.Gν .ad (r + 1)) : partialAd U i x ∈ U.Gν .ad r := by
  obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
  have hd : d (r + 1) = d r * qInt (r + 1) := by
    rw [d_eq_prod, Finset.prod_range_succ, ← d_eq_prod]
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def, hd, map_mul, mul_assoc]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    ((U.Fν .ad r).mul_mem_left _ (partialAd_F U i hy))

/-! ### The h-factorial completion -/

section

private theorem ad_extension (i : Fin e) :
    ∃ D : U.enlargedEnvelope .ad →+ U.enlargedEnvelope .ad,
      Residue.Extends (U.GνSystem .ad) Nat.succ (partialAd U i).toAddMonoidHom D :=
  Residue.exists_extension _ _ _ (fun _ _ h => Nat.succ_le_succ h)
    (fun _ _ hx => partialAd_G U i hx)

private theorem scalar_residue (c : Habiro) (r : ℕ) (s : S)
    (hs : (show habiroSystem.limit from c).val r = Ideal.Quotient.mk _ s) :
    (U.toGνLimit .ad c).val r = Ideal.Quotient.mk _ (algebraMap S (U.enlarged .ad) s) :=
  Residue.map habiroSystem (U.GνSystem .ad) (algebraMap S (U.enlarged .ad))
    (fun m => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (U.a_mem_Gν .ad m))) hs

private theorem ad_extension_linear (i : Fin e) (c : Habiro) (x : U.enlargedEnvelope .ad) :
    (ad_extension U i).choose (c • x) = c • (ad_extension U i).choose x := by
  let D : (U.GνSystem .ad).limit →+ (U.GνSystem .ad).limit := (ad_extension U i).choose
  have hD : Residue.Extends (U.GνSystem .ad) Nat.succ (partialAd U i).toAddMonoidHom D :=
    (ad_extension U i).choose_spec
  rw [Algebra.smul_def, Algebra.smul_def]
  apply Subtype.ext
  funext r
  let y : (U.GνSystem .ad).limit := x
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((show habiroSystem.limit from c).val (r + 1))
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y.val (r + 1))
  have hsa : (U.toGνLimit .ad c * y).val (r + 1) = Ideal.Quotient.mk _ (s • a) := by
    rw [Algebra.smul_def, map_mul]
    exact congrArg₂ (· * ·) (scalar_residue U c (r + 1) s hs.symm) ha.symm
  change (D (U.toGνLimit .ad c * y)).val r = (U.toGνLimit .ad c).val r * (D y).val r
  rw [hD r _ _ hsa, hD r y a ha.symm,
    scalar_residue U c r s (Residue.lower habiroSystem (Nat.le_succ r) hs.symm)]
  exact (congrArg (Ideal.Quotient.mk _) ((map_smul (partialAd U i) s a).trans
    (Algebra.smul_def _ _))).trans (map_mul _ _ _)

end

/-- Paper: Complete Lemma I.1.5.1.1, pp. 40–41. The continuous Habiro-linear
Jackson derivative on the h-factorial completion of B⁺. -/
def partialAdLimit (i : Fin e) : U.enlargedEnvelope .ad →ₗ[Habiro] U.enlargedEnvelope .ad :=
  { (ad_extension U i).choose with map_smul' := ad_extension_linear U i }

/-- Paper: Complete Lemma I.1.5.1.1 (proof), p. 41. To compute the derivative
modulo Gᵣ, differentiate any representative modulo Gᵣ₊₁. -/
theorem partialAdLimit_residue (i : Fin e) :
    Residue.Extends (U.GνSystem .ad) Nat.succ
      (partialAd U i).toAddMonoidHom (partialAdLimit U i).toAddMonoidHom :=
  (ad_extension U i).choose_spec

/-- The map from B⁺ to its factorial completion intertwines the two derivatives. -/
theorem partialAdLimit_of (i : Fin e) (x : U.enlarged .ad) :
    partialAdLimit U i ((U.GνSystem .ad).of x) = (U.GνSystem .ad).of (partialAd U i x) :=
  (partialAdLimit_residue U i).of x

end Masullo.Complete.Globalisation
