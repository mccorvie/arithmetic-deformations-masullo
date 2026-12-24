module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Source
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Gaussian

/-!
# The localized proper comparison and the Gaussian fibre

Paper: Complete Theorems I.3.5.3.2–3, pp. 103–105.
`comparison` combines a realization of the analytic tower with a localized
q-comparison. The construction `realization` takes a finite coefficient comparison. Here we specialize its two sides at the finite étale scheme
of Gaussian integers away from 2. On the Betti side the tests for a given
product are the unit and a single characteristic function.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open scoped TensorProduct
open EtaleComparison

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance primeAtThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

/-- The characteristic function of the first point in the Gaussian fibre. -/
def gaussianDelta : V₀ := gaussianV.symm (1, 0)

private theorem pair_span (x : L₂ × L₂) :
    ∃ a b : L₂, x = a • (1 : L₂ × L₂) + b • ((1, 0) : L₂ × L₂) := by
  refine ⟨x.2, x.1 - x.2, ?_⟩
  apply Prod.ext
  · change x.1 = x.2 * 1 + (x.1 - x.2) * 1
    rw [mul_one, mul_one, add_comm, sub_add_cancel]
  · change x.2 = x.2 * 1 + (x.1 - x.2) * 0
    rw [mul_one, mul_zero, add_zero]

private theorem pair_mul {T : Type} [CommRing T] [Algebra L₂ T] {H : Type*}
    [AddCommGroup H] [Module T H]
    (one : H) (mul : H →ₗ[T] H →ₗ[T] H)
    (hl : ∀ x, mul one x = x) (hr : ∀ x, mul x one = x)
    (a : L₂ × L₂ →+ H)
    (hs : ∀ r : L₂, ∀ x, a (r • x) = (algebraMap L₂ T r) • a x)
    (hu : a 1 = one) (hd : mul (a (1,0)) (a (1,0)) = a (1,0)) (x y : L₂ × L₂) :
    a (x*y) = mul (a x) (a y) := by
  have he : ((1,0) : L₂ × L₂) * (1,0) = (1,0) := by
    exact Prod.ext (one_mul _) (zero_mul _)
  obtain ⟨r,s,rfl⟩ := pair_span x
  obtain ⟨t,u,rfl⟩ := pair_span y
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he,
    map_add, hs, hu, LinearMap.add_apply, LinearMap.smul_apply, map_smul, hl, hr, hd]

variable (d : PeriodData 2 three) (R : Realization d) (e : Embeddings three)

local instance gaussianW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local instance periodAtThree : Algebra L₂ T₃ := d.toTp.toAlgebra
local notation "H₀" => formalH d gaussian.hom gs gp 0
local notation "βB" => bettiToFormal d gaussian.hom gs R e gp 0
local notation "βQ(" q ")" => qToFormal d gaussian.hom gs q gp 0

/-- The canonical comparison on pure Betti classes of the actual Gaussian scheme. -/
def gaussianImage (x : V₀) : H₀ := βB (1 ⊗ₜ[L₂] x)

local notation "b" => gaussianImage d R e

/-- For an independent unital bilinear product on the formal target,
the right leg preserves pointwise multiplication once the unit and
the idempotent of the first component have been checked. -/
theorem gaussianImage_mul
    (one : H₀) (mul : H₀ →ₗ[T₃] H₀ →ₗ[T₃] H₀)
    (hl : ∀ x : H₀, mul one x = x) (hr : ∀ x : H₀, mul x one = x)
    (hb : b gaussianVOne = one)
    (hd : mul (b gaussianDelta) (b gaussianDelta) = b gaussianDelta)
    (x y : V₀) : b (gaussianVMul x y) = mul (b x) (b y) := by
  let a : L₂ × L₂ →+ H₀ :=
    { toFun z := b (gaussianV.symm z)
      map_zero' := by simp only [gaussianImage, map_zero, TensorProduct.tmul_zero]
      map_add' := by
        intros
        simp only [gaussianImage, map_add, TensorProduct.tmul_add] }
  have ha (z : V₀) : a (gaussianV z) = b z := by
    change b (gaussianV.symm (gaussianV z)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hs (r : L₂) (z : L₂ × L₂) : a (r • z) = algebraMap L₂ T₃ r • a z := by
    change βB (1 ⊗ₜ[L₂] gaussianV.symm (r • z)) =
      algebraMap L₂ T₃ r • βB (1 ⊗ₜ[L₂] gaussianV.symm z)
    rw [map_smul gaussianV.symm, ← map_smul βB, TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul, Algebra.smul_def]
    rfl
  have hu : a 1 = one := by rw [← gaussianV_one, ha, hb]
  rw [← ha, gaussianV_mul, pair_mul one mul hl hr a hs hu hd, ha, ha]

/-- Paper: Complete I.3.5.3.2, p. 104. At p = 3 the localized q-map
is tested only on the unit and the square of the image of z. Even
agreement of a descent on the two generators is impossible. -/
theorem gaussian_no_descent (q : LocalizedQ d)
    (one : H₀) (mul : H₀ →ₗ[T₃] H₀ →ₗ[T₃] H₀)
    (hl : ∀ x : H₀, mul one x = x) (hr : ∀ x : H₀, mul x one = x)
    (hb : b gaussianVOne = one)
    (hd : mul (b gaussianDelta) (b gaussianDelta) = b gaussianDelta)
    (hq : βQ(q) (1 ⊗ₜ[L₂] gaussianQOne) = one)
    (hz : mul (βQ(q) (1 ⊗ₜ[L₂] gaussianZ)) (βQ(q) (1 ⊗ₜ[L₂] gaussianZ)) = -one)
    (a : Q₀ ≃ₗ[L₂] V₀)
    (h1 : b (a gaussianQOne) = βQ(q) (1 ⊗ₜ[L₂] gaussianQOne))
    (h2 : b (a gaussianZ) = βQ(q) (1 ⊗ₜ[L₂] gaussianZ)) : False :=
  no_gaussian_descent d one (fun x y => mul x y) βB hb
    (gaussianImage_mul d R e one mul hl hr hb hd) (βQ(q)).toLinearMap hq hz a h1 h2

section Values

/-- Evaluate a class in the two Betti coordinates, after the right-hand
identification. This uses only the additive formal cohomology object. -/
def gaussianPeriodValues : H₀ →ₗ[T₃] T₃ × T₃ :=
  let ev (p : L₂ × L₂ →ₗ[L₂] L₂) :=
    ((Algebra.linearMap L₂ T₃) ∘ₗ p ∘ₗ gaussianV.toLinearMap).liftBaseChange T₃
  ((ev (LinearMap.fst L₂ L₂ L₂)).prod (ev (LinearMap.snd L₂ L₂ L₂))) ∘ₗ
    (βB).symm.toLinearMap

local notation "ev₀" => gaussianPeriodValues d R e

theorem gaussianPeriodValues_image (x : V₀) :
    ev₀ (b x) = (d.toTp (gaussianV x).1, d.toTp (gaussianV x).2) := by
  simp only [gaussianPeriodValues, gaussianImage, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.prod_apply,
    Function.prod_apply, LinearMap.liftBaseChange_one_tmul]
  rfl

/-- The scalar evaluations on the actual images preserve the pointwise Betti product. -/
theorem gaussianPeriodValues_mul (x y : V₀) :
    ev₀ (b (gaussianVMul x y)) = ev₀ (b x) * ev₀ (b y) := by
  rw [gaussianPeriodValues_image, gaussianPeriodValues_image, gaussianPeriodValues_image,
    gaussianV_mul]
  exact Prod.ext (map_mul d.toTp _ _) (map_mul d.toTp _ _)

theorem gaussianPeriodValues_one : ev₀ (b gaussianVOne) = 1 := by
  rw [gaussianPeriodValues_image, gaussianV_one]
  exact Prod.ext (map_one d.toTp) (map_one d.toTp)

private theorem gaussianPeriodValues_inj {x y : V₀} (h : ev₀ (b x) = ev₀ (b y)) : x = y := by
  rw [gaussianPeriodValues_image, gaussianPeriodValues_image] at h
  exact gaussianV.injective (Prod.ext
    (periodThree_injective d (congrArg Prod.fst h))
    (periodThree_injective d (congrArg Prod.snd h)))

/-- Paper: Complete I.3.5.3.2, p. 104. A version of the descent obstruction
using just two equations in the two-point Betti coordinates of the q-map.
It does not require a product on the formal complex. -/
theorem gaussian_no_descent_from_values (q : LocalizedQ d)
    (h1 : ev₀ (βQ(q) (1 ⊗ₜ[L₂] gaussianQOne)) = 1)
    (hz : ev₀ (βQ(q) (1 ⊗ₜ[L₂] gaussianZ)) * ev₀ (βQ(q) (1 ⊗ₜ[L₂] gaussianZ)) = -1)
    (a : Q₀ ≃ₗ[L₂] V₀)
    (ha : ∀ x : Q₀, b (a x) = βQ(q) (1 ⊗ₜ[L₂] x)) : False := by
  apply gaussian_generators a
  · apply gaussianPeriodValues_inj d R e
    rw [ha, h1, gaussianPeriodValues_one]
  · apply gaussianPeriodValues_inj d R e
    have hn : b (-gaussianVOne) = - b gaussianVOne := by
      rw [gaussianImage, gaussianImage, TensorProduct.tmul_neg, map_neg]
    rw [gaussianPeriodValues_mul, ha, hz, hn, map_neg, gaussianPeriodValues_one]

theorem gaussianImage_def (x : V₀) : gaussianImage d R e x = βB (1 ⊗ₜ[L₂] x) :=
  by rfl

end Values

end Masullo.Complete.BettiLattices.ProperBetaBMS57
