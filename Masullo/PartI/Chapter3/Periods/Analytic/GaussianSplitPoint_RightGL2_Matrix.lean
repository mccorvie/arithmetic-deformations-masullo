module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightClosure
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightGL2_Matrix_Imports

/-!
# The mod-`3` split-point obstruction for an invertible matrix

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104. `no_descent_of_mod3_ratios`
(`GaussianSplitPoint_RightMod3`) asks that each of the two evaluations be a unit multiple of
one Betti coordinate. Here the two evaluations may be any pair of integer combinations of the
two Betti coordinates whose determinant is nonzero modulo `3`.

The argument is the same. On each evaluation the ratio condition makes the reduction of the
corresponding combination of the coordinates of the descent image of `1` vanish in
`F₃((h)) = L₂ ⧸ (3)`, since `-1` is not a square there. As the determinant is a unit in
`ZMod 3 ⊆ F₃((h))`, both coordinates vanish modulo `3`, which contradicts unimodularity.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open scoped TensorProduct
open EtaleComparison
open Masullo.ADI.Scholze (bettiCoh)

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "F₃" => LaurentSeries (ZMod 3)
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

attribute [local instance] mod3DomainTwo

section Reduction

/-- Reduction modulo `3` on `ℤ[1/2]`. -/
private def coeffRed : B₂ →+* ZMod 3 :=
  IsLocalization.lift (M := Submonoid.powers (((2 : ℕ+) : ℕ) : ℤ))
    (g := Int.castRingHom (ZMod 3))
    (by
      rintro ⟨_, n, rfl⟩
      simp only [map_pow, eq_intCast, PNat.val_ofNat, Nat.cast_ofNat]
      exact (show IsUnit (2 : ZMod 3) from ⟨⟨2, 2, by decide, by decide⟩, rfl⟩).pow n)

private theorem coeffRed_algebraMap (n : ℤ) : coeffRed (algebraMap ℤ B₂ n) = n :=
  (IsLocalization.lift_eq _ n).trans (eq_intCast _ n)

private theorem injective_two : Function.Injective (algebraMap ℤ B₂) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (show (((2 : ℕ+) : ℕ) : ℤ) ≠ 0 from by decide))

private theorem three_ne_zero_B : (3 : B₂) ≠ 0 := by
  intro h
  have h' : algebraMap ℤ B₂ 3 = algebraMap ℤ B₂ 0 := by rw [map_ofNat, h, map_zero]
  exact absurd (injective_two h') (by decide)

private theorem coeffRed_eq_zero {b : B₂} (h : coeffRed b = 0) : ∃ c : B₂, b = 3 * c := by
  obtain ⟨⟨n, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (((2 : ℕ+) : ℕ) : ℤ)) b
  have hn : (n : ZMod 3) = 0 := by
    have hc := congrArg coeffRed hs
    rwa [map_mul, h, zero_mul, coeffRed_algebraMap, eq_comm] at hc
  obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hn
  obtain ⟨u, hu⟩ := IsLocalization.map_units B₂ s
  refine ⟨algebraMap ℤ B₂ m * ↑u⁻¹, ?_⟩
  calc b = b * algebraMap ℤ B₂ s * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    _ = 3 * (algebraMap ℤ B₂ m * ↑u⁻¹) := by
      simp only at hs
      rw [hs, map_mul, mul_assoc, Nat.cast_ofNat, map_ofNat]

/-- Reduction modulo `3` on `LaurentSeries ℤ[1/2]`. -/
private def red3 : L₂ →+* F₃ := HahnSeries.mapRingHom coeffRed

private theorem red3_eq_zero {x : L₂} (h : red3 x = 0) : ∃ y : L₂, x = 3 * y := by
  have hc (n : ℤ) : ∃ c : B₂, x.coeff n = 3 * c := by
    apply coeffRed_eq_zero
    have hn := congrArg (fun y : F₃ ↦ y.coeff n) h
    simpa only [red3, HahnSeries.coeff_mapRingHom, HahnSeries.coeff_zero] using hn
  choose c hc using hc
  have hsupp : Function.support c ⊆ x.support := fun n hn hx ↦
    hn ((mul_eq_zero.mp ((hc n).symm.trans hx)).resolve_left three_ne_zero_B)
  refine ⟨⟨c, x.isPWO_support.mono hsupp⟩, ?_⟩
  ext n
  rw [hc n, show (3 : L₂) = HahnSeries.C (3 : B₂) from (map_ofNat _ 3).symm,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- The lift of a residue to `ℤ[1/2]` by its least nonnegative representative. -/
private def liftRed : ZeroHom (ZMod 3) B₂ where
  toFun a := (a.val : B₂)
  map_zero' := by rw [ZMod.val_zero, Nat.cast_zero]

private theorem red3_surjective (y : F₃) : ∃ x : L₂, red3 x = y := by
  refine ⟨y.map liftRed, ?_⟩
  ext n
  simp only [red3, HahnSeries.coeff_mapRingHom, HahnSeries.map_coeff]
  change coeffRed ((y.coeff n).val : B₂) = y.coeff n
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- The coefficient of a square at twice a lower bound of the order is a square. -/
private theorem coeff_sq {R : Type} [CommRing R] [NoZeroDivisors R]
    (x : HahnSeries ℤ R) {m : ℤ} (hm : m ≤ x.order) :
    ∃ t : R, (x * x).coeff (m + m) = t * t := by
  rcases hm.lt_or_eq with hm | rfl
  · refine ⟨0, ?_⟩
    rw [mul_zero]
    by_cases hx : x = 0
    · rw [hx, mul_zero, HahnSeries.coeff_zero]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have hl : x.leadingCoeff * x.leadingCoeff ≠ 0 :=
      mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx) (HahnSeries.leadingCoeff_ne_zero.mpr hx)
    rw [HahnSeries.order_mul_of_ne_zero hl]
    exact add_lt_add hm hm
  · exact ⟨x.leadingCoeff, HahnSeries.coeff_mul_order_add_order x x⟩

private theorem hahn_sq_left {R : Type} [CommRing R] [NoZeroDivisors R]
    (hR : ∀ a b : R, a * a + b * b = 0 → a = 0) {c d : HahnSeries ℤ R}
    (h : c * c + d * d = 0) (hcd : c.order ≤ d.order) : c = 0 := by
  obtain ⟨t, ht⟩ := coeff_sq d hcd
  have hc := congrArg (fun y : HahnSeries ℤ R ↦ y.coeff (c.order + c.order)) h
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_mul_order_add_order, ht,
    HahnSeries.coeff_zero] at hc
  exact HahnSeries.leadingCoeff_eq_zero.mp (hR _ _ hc)

/-- In `LaurentSeries (ZMod 3)` a sum of two squares vanishes only when the first term does. -/
private theorem sq_mod3 {c d : F₃} (h : c * c + d * d = 0) : c = 0 := by
  have hR : ∀ a b : ZMod 3, a * a + b * b = 0 → a = 0 := by decide
  have h' : d * d + c * c = 0 := (add_comm _ _).trans h
  rcases le_total c.order d.order with hcd | hdc
  · exact hahn_sq_left hR h hcd
  · have hd := hahn_sq_left hR h' hdc
    rw [hd, mul_zero, add_zero] at h
    exact mul_self_eq_zero.mp h

/-- Integers reduce to their residues. -/
private theorem red3_intCast (n : ℤ) : red3 (n : L₂) = (n : F₃) := map_intCast _ n

/-- An integer that is a unit modulo `3` stays nonzero in `F₃((h))`. -/
private theorem intCast_ne_zero_F {n : ℤ} (h : (n : ZMod 3) ≠ 0) : (n : F₃) ≠ 0 := by
  intro h'
  rw [← map_intCast (HahnSeries.C (Γ := ℤ) (R := ZMod 3))] at h'
  exact h (HahnSeries.C_injective (by rw [h', map_zero]))

end Reduction

section Coordinate

/-- The constant section `1` of `L₂[z]/(z² + 1)` is part of a basis. -/
private theorem exists_coordinate_one : ∃ c : G(L₂) →ₗ[L₂] L₂, c 1 = 1 := by
  have hm : (Polynomial.X ^ 2 + 1 : Polynomial L₂).Monic := by
    simpa only [map_one] using Polynomial.monic_X_pow_add_C (1 : L₂) two_ne_zero
  have hd : (Polynomial.X ^ 2 + 1 : Polynomial L₂).natDegree = 2 := by
    simpa only [map_one] using (Polynomial.natDegree_X_pow_add_C (r := (1 : L₂)) (n := 2))
  let pb := AdjoinRoot.powerBasis' hm
  have h0 : 0 < pb.dim := by
    rw [AdjoinRoot.powerBasis'_dim, hd]
    exact two_pos
  refine ⟨pb.basis.coord ⟨0, h0⟩, ?_⟩
  have hb : pb.basis ⟨0, h0⟩ = 1 := by rw [PowerBasis.basis_eq_pow, pow_zero]
  rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

end Coordinate

attribute [local instance] mod3PrimeThree

variable (d : PeriodData 2 three)

attribute [local instance] mod3W
local notation "T₃" => Localization.Away d.μ
local notation "M₃" => T₃ ⧸ Ideal.span {(3 : T₃)}
local notation "red(" x ")" => Ideal.Quotient.mk (Ideal.span {(3 : T₃)}) (d.toTp x)
attribute [local instance] mod3Period

section Ratios

private theorem red3_of_red_eq_zero {w : L₂} (h : red(w) = 0) : red3 w = 0 := by
  have := periodMod3_nontrivial d
  by_contra hw
  obtain ⟨t, ht⟩ := red3_surjective (red3 w)⁻¹
  have h1 : red3 (w * t - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ht, mul_inv_cancel₀ hw, sub_self]
  obtain ⟨s, hs⟩ := red3_eq_zero h1
  have h2 := congrArg (fun x : L₂ ↦ red(x)) hs
  simp only [map_sub, map_mul, map_one, h, zero_mul, zero_sub] at h2
  have h3 : red((3 : L₂)) = 0 := by
    rw [map_ofNat d.toTp, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h3, zero_mul, neg_eq_zero] at h2
  exact one_ne_zero h2

/-- On one evaluation, the ratio condition forces the corresponding combination of the
coordinates of the descent image of `1` to vanish modulo `3`. -/
private theorem combination_mod3 {H : Type*} (img : V₀ → H) (qimg : Q₀ → H)
    (pr : L₂ × L₂ →ₗ[L₂] L₂) (eval : H → M₃)
    (hr : ∀ v : V₀, eval (img v) = red(pr (gaussianV v)))
    (hq : ∃ I : M₃, I * I = -1 ∧ eval (qimg gaussianZ) = I * eval (qimg gaussianQOne))
    (a : Q₀ ≃ₗ[L₂] V₀) (ha : ∀ x : Q₀, img (a x) = qimg x) :
    red3 (pr (gaussianV (a gaussianQOne))) = 0 := by
  obtain ⟨I, hI, hq⟩ := hq
  rw [← ha, ← ha, hr, hr] at hq
  set x := pr (gaussianV (a gaussianQOne))
  set y := pr (gaussianV (a gaussianZ))
  have hs : red(x * x + y * y) = 0 := by
    rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul, hq]
    calc red(x) * red(x) + I * red(x) * (I * red(x))
        = (I * I + 1) * (red(x) * red(x)) := by ring
      _ = 0 := by rw [hI, neg_add_cancel, zero_mul]
  have hz := red3_of_red_eq_zero d hs
  rw [map_add, map_mul, map_mul] at hz
  exact sq_mod3 hz

/-- The integer combination `m₁ c₁ + m₂ c₂` of the two coordinates. -/
private def combo (m₁ m₂ : ℤ) : L₂ × L₂ →ₗ[L₂] L₂ :=
  (m₁ : L₂) • LinearMap.fst L₂ L₂ L₂ + (m₂ : L₂) • LinearMap.snd L₂ L₂ L₂

private theorem combo_apply (m₁ m₂ : ℤ) (c : L₂ × L₂) :
    combo m₁ m₂ c = (m₁ : L₂) * c.1 + (m₂ : L₂) * c.2 := by rfl

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The split-point ratio obstruction modulo `3` for an
arbitrary invertible matrix. Take maps `img : V₀ → H` and `qimg : Q₀ → H` into a common target
and evaluations `eval₁ eval₂ : H → T₃ ⧸ (3)`. Suppose that on `img` the evaluation `eval_k` is
the reduction of the integer combination `m_k1 c₁ + m_k2 c₂` of the two Betti coordinates, where
the determinant `m₁₁ m₂₂ - m₁₂ m₂₁` is nonzero modulo `3`. Suppose that on `qimg` each `eval_k`
sends `z` to a square root of `-1` times `1`. Then no `L₂`-linear descent `a : Q₀ ≃ V₀` with
`img ∘ a = qimg` exists. -/
theorem no_descent_of_mod3_matrix {H : Type*} (img : V₀ → H) (qimg : Q₀ → H)
    (eval₁ eval₂ : H → M₃) (m₁₁ m₁₂ m₂₁ m₂₂ : ℤ)
    (hdet : ((m₁₁ * m₂₂ - m₁₂ * m₂₁ : ℤ) : ZMod 3) ≠ 0)
    (hr₁ : ∀ v : V₀, eval₁ (img v) =
      red((m₁₁ : L₂) * (gaussianV v).1 + (m₁₂ : L₂) * (gaussianV v).2))
    (hr₂ : ∀ v : V₀, eval₂ (img v) =
      red((m₂₁ : L₂) * (gaussianV v).1 + (m₂₂ : L₂) * (gaussianV v).2))
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧ eval₁ (qimg gaussianZ) = I₁ * eval₁ (qimg gaussianQOne))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧ eval₂ (qimg gaussianZ) = I₂ * eval₂ (qimg gaussianQOne)) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀, img (a x) = qimg x := by
  rintro ⟨a, ha⟩
  have h₁ := combination_mod3 d img qimg (combo m₁₁ m₁₂) eval₁
    (fun v => (hr₁ v).trans (by rw [combo_apply])) hq₁ a ha
  have h₂ := combination_mod3 d img qimg (combo m₂₁ m₂₂) eval₂
    (fun v => (hr₂ v).trans (by rw [combo_apply])) hq₂ a ha
  set c := gaussianV (a gaussianQOne)
  rw [combo_apply, map_add, map_mul, map_mul, red3_intCast, red3_intCast] at h₁ h₂
  have hD := intCast_ne_zero_F hdet
  push_cast at hD
  have e₁ : ((m₁₁ : F₃) * (m₂₂ : F₃) -
      (m₁₂ : F₃) * (m₂₁ : F₃)) * red3 c.1 = 0 := by
    linear_combination (m₂₂ : F₃) * h₁ - (m₁₂ : F₃) * h₂
  have e₂ : ((m₁₁ : F₃) * (m₂₂ : F₃) -
      (m₁₂ : F₃) * (m₂₁ : F₃)) * red3 c.2 = 0 := by
    linear_combination (m₁₁ : F₃) * h₂ - (m₂₁ : F₃) * h₁
  have hc₁ := (mul_eq_zero.mp e₁).resolve_left hD
  have hc₂ := (mul_eq_zero.mp e₂).resolve_left hD
  obtain ⟨l₀, hl₀⟩ := exists_coordinate_one
  let l : L₂ × L₂ →ₗ[L₂] L₂ :=
    l₀ ∘ₗ gaussianQ.toLinearMap ∘ₗ a.symm.toLinearMap ∘ₗ gaussianV.symm.toLinearMap
  have hl : l c = 1 := by
    simp only [l, c, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, gaussianQ_one, hl₀]
  have hsplit (x : L₂ × L₂) : l x = x.1 * l (1, 0) + x.2 * l (0, 1) := by
    conv_lhs => rw [show x = x.1 • ((1 : L₂), (0 : L₂)) + x.2 • ((0 : L₂), (1 : L₂)) by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h := congrArg red3 (hl.symm.trans (hsplit _))
  rw [map_one, map_add, map_mul, map_mul, hc₁, hc₂, zero_mul, zero_mul, add_zero] at h
  exact one_ne_zero h

end Ratios

section Residues

/-- A `2 × 2` matrix over `ZMod 3` with trivial kernel has nonzero determinant. -/
private theorem det_ne_zero_of_ker (a b c e : ZMod 3)
    (h : ∀ x y : ZMod 3, a * x + b * y = 0 → c * x + e * y = 0 → x = 0 ∧ y = 0) :
    a * e - b * c ≠ 0 := by
  revert h
  revert a b c e
  decide

end Residues

local notation "H₀" => formalH d gaussian.hom gs gp 0
local notation "βQ(" q ")" => qToFormal d gaussian.hom gs q gp 0
local notation "pt(" i ")" => gaussianPoints (i : Fin 2)

section BettiMatrix

variable (R : Realization d) (e : Embeddings three)

private theorem image_def' (x : V₀) :
    gaussianImage d R e x = bettiToFormal d gaussian.hom gs R e gp 0 (1 ⊗ₜ[L₂] x) :=
  gaussianImage_def d R e x

private theorem image_tmul' (a : L₂) (b : bettiCoh gaussian.hom 0) :
    gaussianImage d R e (a ⊗ₜ[ℤ] b) = d.toTp a • gaussianImage d R e ((1 : L₂) ⊗ₜ[ℤ] b) := by
  have h2 : (1 : T₃) ⊗ₜ[L₂] (a ⊗ₜ[ℤ] b : V₀) =
      d.toTp a • ((1 : T₃) ⊗ₜ[L₂] ((1 : L₂) ⊗ₜ[ℤ] b : V₀)) := by
    have h1 : (a ⊗ₜ[ℤ] b : V₀) = a • ((1 : L₂) ⊗ₜ[ℤ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    congr 1
  exact (image_def' d R e _).trans ((congrArg (bettiToFormal d gaussian.hom gs R e gp 0) h2).trans
    ((map_smul _ _ _).trans (congrArg _ (image_def' d R e _).symm)))

private theorem image_add' (x y : V₀) :
    gaussianImage d R e (x + y) = gaussianImage d R e x + gaussianImage d R e y :=
  (image_def' d R e _).trans ((congrArg (bettiToFormal d gaussian.hom gs R e gp 0)
    (TensorProduct.tmul_add _ _ _)).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (image_def' d R e x).symm (image_def' d R e y).symm)))

/-- Extend a condition on pure Betti classes to all of `V₀`. -/
private theorem extend_of_tmul (eval : H₀ →ₗ[T₃] M₃) (pr : L₂ × L₂ →ₗ[L₂] L₂)
    (hb : ∀ b : bettiCoh gaussian.hom 0,
      eval (gaussianImage d R e (1 ⊗ₜ[ℤ] b)) = red(pr (gaussianV (1 ⊗ₜ[ℤ] b))))
    (v : V₀) : eval (gaussianImage d R e v) = red(pr (gaussianV v)) := by
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    have hv : gaussianV (a ⊗ₜ[ℤ] b : V₀) = a • gaussianV ((1 : L₂) ⊗ₜ[ℤ] b : V₀) := by
      rw [gaussianV_tmul, gaussianV_tmul, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
      refine Prod.ext ?_ ?_ <;> simp only [zsmul_eq_mul, mul_one] <;> ring
    have hs (c : T₃) (m : M₃) : c • m = Ideal.Quotient.mk (Ideal.span {(3 : T₃)}) c * m := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    erw [image_tmul', map_smul, hs, hb, hv, map_smul, smul_eq_mul, map_mul, map_mul]
  | add x y hx hy =>
    have hv : gaussianV (x + y) = gaussianV x + gaussianV y := map_add _ _ _
    erw [image_add', map_add, hx, hy, hv]
    simp only [map_add]

open scoped Classical in
/-- The Betti class with value `1` at the `i`-th complex point and `0` at the other. -/
private def unitClass (i : Fin 2) : bettiCoh gaussian.hom 0 :=
  gaussianValues.symm (fun p => if p = pt(i) then 1 else 0)

open scoped Classical in
private theorem values_unitClass (i j : Fin 2) :
    gaussianValues (unitClass i) pt(j) = if j = i then 1 else 0 := by
  rw [unitClass, LinearEquiv.apply_symm_apply]
  exact if_congr gaussianPoints.injective.eq_iff rfl rfl

/-- Every Betti class is the combination of the two unit classes with its two values. -/
private theorem decompose (b : bettiCoh gaussian.hom 0) :
    b = gaussianValues b pt(0) • unitClass 0 + gaussianValues b pt(1) • unitClass 1 := by
  apply gaussianValues.injective
  funext p
  obtain ⟨j, rfl⟩ := gaussianPoints.surjective p
  rw [map_add, map_zsmul, map_zsmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    values_unitClass, values_unitClass]
  fin_cases j <;> simp

private theorem toMod3_intCast (n : ℤ) : toMod3 d (n : ZMod 3) = (n : M₃) := by
  have h := toMod3_natCast d 1
  rw [Nat.cast_one, Nat.cast_one] at h
  rw [show (n : ZMod 3) = n • (1 : ZMod 3) by rw [zsmul_eq_mul, mul_one], map_zsmul, h,
    zsmul_eq_mul, mul_one]

private theorem red_intCast (n : ℤ) : red((n : L₂)) = (n : M₃) := by
  rw [map_intCast, map_intCast]

/-- On a pure Betti class, an additive map to `ZMod 3` is the combination of its values on
the unit classes with the two values of the class. -/
private theorem toMod3_phi (φ : bettiCoh gaussian.hom 0 →+ ZMod 3) (b : bettiCoh gaussian.hom 0) :
    toMod3 d (φ b) = red(((φ (unitClass 0)).val : ℤ) * (gaussianV ((1 : L₂) ⊗ₜ[ℤ] b)).1 +
      ((φ (unitClass 1)).val : ℤ) * (gaussianV ((1 : L₂) ⊗ₜ[ℤ] b)).2) := by
  rw [gaussianV_tmul, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one,
    ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, red_intCast]
  conv_lhs => rw [decompose b]
  rw [map_add, map_zsmul, map_zsmul, ← toMod3_intCast]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The descent obstruction with the right-hand leg given
by two additive maps `φ₁ φ₂ : H⁰_B → ZMod 3` on pure Betti classes, for an arbitrary q-side map
`qimg : Q₀ → H⁰`. The hypothesis `hker` asks that a Betti class killed by both maps have both
values divisible by `3`; equivalently, the induced map `(ZMod 3)² → (ZMod 3)²` is invertible. -/
theorem no_gaussian_descent_of_betti_matrix_map (qimg : Q₀ → H₀)
    (eval₁ eval₂ : H₀ →ₗ[T₃] M₃) (φ₁ φ₂ : bettiCoh gaussian.hom 0 →+ ZMod 3)
    (hφ₁ : ∀ b, eval₁ (gaussianImage d R e ((1 : L₂) ⊗ₜ[ℤ] b)) = toMod3 d (φ₁ b))
    (hφ₂ : ∀ b, eval₂ (gaussianImage d R e ((1 : L₂) ⊗ₜ[ℤ] b)) = toMod3 d (φ₂ b))
    (hker : ∀ b, φ₁ b = 0 → φ₂ b = 0 → ∀ i : Fin 2, ((gaussianValues b pt(i) : ℤ) : ZMod 3) = 0)
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧ eval₁ (qimg gaussianZ) = I₁ * eval₁ (qimg gaussianQOne))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧ eval₂ (qimg gaussianZ) = I₂ * eval₂ (qimg gaussianQOne)) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀, gaussianImage d R e (a x) = qimg x := by
  set m₁₁ : ℤ := ((φ₁ (unitClass 0)).val : ℤ)
  set m₁₂ : ℤ := ((φ₁ (unitClass 1)).val : ℤ)
  set m₂₁ : ℤ := ((φ₂ (unitClass 0)).val : ℤ)
  set m₂₂ : ℤ := ((φ₂ (unitClass 1)).val : ℤ)
  have hdet : ((m₁₁ * m₂₂ - m₁₂ * m₂₁ : ℤ) : ZMod 3) ≠ 0 := by
    push_cast
    simp only [m₁₁, m₁₂, m₂₁, m₂₂, Int.cast_natCast, ZMod.natCast_zmod_val]
    refine det_ne_zero_of_ker _ _ _ _ (fun x y h₁ h₂ => ?_)
    let b := (x.val : ℤ) • unitClass 0 + (y.val : ℤ) • unitClass 1
    have hb (φ : bettiCoh gaussian.hom 0 →+ ZMod 3) :
        φ b = φ (unitClass 0) * x + φ (unitClass 1) * y := by
      simp only [b, map_add, map_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        mul_comm]
    have h := hker b ((hb φ₁).trans h₁) ((hb φ₂).trans h₂)
    have hv (i : Fin 2) : gaussianValues b pt(i) = if i = 0 then (x.val : ℤ) else y.val := by
      simp only [b, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, values_unitClass]
      fin_cases i <;> simp
    have h0 := h 0
    have h1 := h 1
    rw [hv] at h0 h1
    simp only [ite_true, Int.cast_natCast, ZMod.natCast_zmod_val] at h0
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, Int.cast_natCast,
      ZMod.natCast_zmod_val] at h1
    exact ⟨h0, h1⟩
  refine no_descent_of_mod3_matrix d (gaussianImage d R e) qimg eval₁ eval₂
    m₁₁ m₁₂ m₂₁ m₂₂ hdet ?_ ?_ hq₁ hq₂
  · intro v
    have := extend_of_tmul d R e eval₁ (combo m₁₁ m₁₂)
      (fun b => (hφ₁ b).trans ((toMod3_phi d φ₁ b).trans (by rw [combo_apply]))) v
    rw [this, combo_apply]
  · intro v
    have := extend_of_tmul d R e eval₂ (combo m₂₁ m₂₂)
      (fun b => (hφ₂ b).trans ((toMod3_phi d φ₂ b).trans (by rw [combo_apply]))) v
    rw [this, combo_apply]

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The descent obstruction with the right-hand leg given
by two additive maps `φ₁ φ₂ : H⁰_B → ZMod 3` on pure Betti classes. The hypothesis `hker` asks
that a Betti class killed by both maps have both values divisible by `3`; equivalently, the
induced map `(ZMod 3)² → (ZMod 3)²` is invertible. No sign, permutation or diagonal form of the
matrix is required. -/
theorem no_gaussian_descent_of_betti_matrix (q : LocalizedQ d)
    (eval₁ eval₂ : H₀ →ₗ[T₃] M₃) (φ₁ φ₂ : bettiCoh gaussian.hom 0 →+ ZMod 3)
    (hφ₁ : ∀ b, eval₁ (gaussianImage d R e ((1 : L₂) ⊗ₜ[ℤ] b)) = toMod3 d (φ₁ b))
    (hφ₂ : ∀ b, eval₂ (gaussianImage d R e ((1 : L₂) ⊗ₜ[ℤ] b)) = toMod3 d (φ₂ b))
    (hker : ∀ b, φ₁ b = 0 → φ₂ b = 0 → ∀ i : Fin 2, ((gaussianValues b pt(i) : ℤ) : ZMod 3) = 0)
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      eval₁ (βQ(q) (1 ⊗ₜ gaussianZ)) = I₁ * eval₁ (βQ(q) (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      eval₂ (βQ(q) (1 ⊗ₜ gaussianZ)) = I₂ * eval₂ (βQ(q) (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀, gaussianImage d R e (a x) = βQ(q) (1 ⊗ₜ x) :=
  no_gaussian_descent_of_betti_matrix_map d R e (fun x ↦ βQ(q) (1 ⊗ₜ x)) eval₁ eval₂ φ₁ φ₂
    hφ₁ hφ₂ hker hq₁ hq₂

end BettiMatrix

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
