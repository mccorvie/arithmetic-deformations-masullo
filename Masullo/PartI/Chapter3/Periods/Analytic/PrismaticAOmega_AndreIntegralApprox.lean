module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreLinear
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreLinearIntegral
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Integral error terms from the split rows

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the Frobenius
reconstruction (Diagonal §4, Direct §7). We work in the tensor order used by
integral descent. On each open the splitting is applied over the localization
of the tensor product itself. Evaluating back into this localization gives
the required polynomial equation there.
-/

public section

open TensorProduct Polynomial

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

section Integral

variable {T D : Type} [CommRing T] [CommRing D]

-- A single factor clears the localization error, even when it is a zero divisor.
private theorem mul_eq_zero_of_away [IsReduced D] (h x : D)
    (hx : algebraMap D (Localization.Away h) x = 0) : h * x = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (.powers h) (Localization.Away h) x).mp hx
  change h ^ n * x = 0 at hn
  apply IsReduced.eq_zero
  refine ⟨n + 1, ?_⟩
  rw [mul_pow, pow_succ' h, pow_succ' x, mul_assoc, ← mul_assoc (h ^ n), hn, zero_mul, mul_zero]

private theorem integral_of_local_product [IsReduced D] (g : T →+* D) (h : T) (y : D)
    {r : ℕ} (hr : 0 < r) (d : Fin r → T)
    (hd : algebraMap D (Localization.Away (g h)) (∏ a, (y - g (d a))) = 0) :
    g.IsIntegralElem (g h * y) := by
  have hz := mul_eq_zero_of_away (g h) _ hd
  refine ⟨_, monic_prod_X_sub_C (fun a => h * d a) Finset.univ, ?_⟩
  simp only [eval₂_finsetProd, eval₂_sub, eval₂_X, eval₂_C, map_mul g, ← mul_sub,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [show g h ^ r = g h ^ n * g h by rw [hn, pow_succ], mul_assoc, hz, mul_zero]

private theorem integral_of_partition {ι : Type} [Fintype ι] (g : T →+* D)
    (p : ℕ) (h α : ι → T) (l : T) (v : D)
    (hs : ∑ i, α i * h i ^ (p + 1) = l)
    (hi : ∀ i, g.IsIntegralElem (g (h i) ^ (p + 1) * v)) :
    g.IsIntegralElem (g l ^ (p + 1) * v) := by
  let _ := g.toAlgebra
  have hl : IsIntegral T (g l * v) := by
    rw [← hs, map_sum, Finset.sum_mul]
    apply IsIntegral.sum
    intro i _
    rw [map_mul, map_pow, mul_assoc]
    exact IsIntegral.mul (isIntegral_algebraMap (x := α i)) (hi i)
  rw [pow_succ, mul_assoc]
  exact IsIntegral.mul (IsIntegral.pow (isIntegral_algebraMap (x := l)) p) hl

end Integral

section Coordinates

variable {T U : Type} [CommRing T] [CommRing U]

-- The prime-power calculation is made in T before division in the chart.
private theorem lift_difference {p : ℕ} (hp : p.Prime) (g : T →+* U)
    (hpU : IsUnit (p : U)) (π h l u c : T) (hπ : π ^ p = p) (w v : U)
    (hw : g h * w = g (π * c + h * l * u))
    (hv : w ^ p - g l ^ p * g (u ^ p) = (p : U) * v) :
    ∃ d : T, g h ^ p * v = g d := by
  have hd : (p : T) ∣ (π * c + h * l * u) ^ p - (h * l * u) ^ p :=
    hp.dvd_add_pow_sub_pow_of_dvd _ _ (by rw [mul_pow, hπ]; exact dvd_mul_right ..)
      (dvd_mul_right ..)
  obtain ⟨d, hd⟩ := hd
  refine ⟨d, hpU.mul_left_cancel ?_⟩
  calc
    _ = g h ^ p * ((p : U) * v) := mul_left_comm _ _ _
    _ = (g h * w) ^ p - g ((h * l * u) ^ p) := by
      rw [← hv]
      simp only [map_pow, map_mul, mul_pow, mul_assoc, mul_sub]
    _ = (p : U) * g d := by
      rw [hw, ← map_pow, ← map_sub, hd, map_mul, map_natCast]

variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B] [Algebra A R]
    [Algebra R B] [Algebra A B] [IsScalarTower A R B] [Algebra R U]

private theorem lift_row {p m : ℕ} (hp : p.Prime) (f : A →+* T)
    (π ℓ : A) (hπ : π ^ p = p) (b : Fin m → B) (k₀ : Fin m)
    (h u : T) (ν : Fin m → T) (hu : u ^ p = ν k₀)
    (M : ℕ) (z : Fin m → A)
    (hz : (p : T) ^ M * f π ∣ h * (∑ k, ν k * f (z k)) - (p : T) ^ M * h * f ℓ * u)
    (w v : B) (hw : ∑ k, b k * algebraMap A B (z k) = (p : B) ^ M * w)
    (hv : w ^ p - algebraMap A B ℓ ^ p * b k₀ = (p : B) * v)
    (g : T →+* U) (hg : g.comp f = (algebraMap R U).comp (algebraMap A R))
    (hpU : IsUnit (p : U)) (ψ : B →ₐ[R] U) (hψ : ∀ k, ψ (b k) = g (ν k)) :
    ∃ d : T, g h ^ p * ψ v = g d := by
  have ha (x : A) : ψ (algebraMap A B x) = g (f x) := by
    rw [IsScalarTower.algebraMap_apply A R B, ψ.commutes]
    exact DFunLike.congr_fun hg.symm x
  have hs : g (∑ k, ν k * f (z k)) = (p : U) ^ M * ψ w := by
    have he := congrArg ψ hw
    simp only [map_sum, map_mul, map_pow, map_natCast, hψ, ha] at he
    simpa only [map_sum, map_mul] using he
  obtain ⟨c, hc⟩ := hz
  refine lift_difference hp g hpU (f π) h (f ℓ) u c
    (by rw [← map_pow, hπ, map_natCast]) (ψ w) (ψ v) ?_ ?_
  · have he := congrArg g (sub_eq_iff_eq_add.mp hc)
    rw [map_mul, hs] at he
    apply (hpU.pow M).mul_left_cancel
    rw [mul_left_comm, he]
    simp only [map_add, map_mul, map_pow, map_natCast, mul_add, mul_assoc]
  · rw [hu, ← hψ, ← ha, ← map_pow, ← map_pow, ← map_mul, ← map_sub, hv,
      map_mul, map_natCast]

end Coordinates

section Splitting

variable {R B U : Type} [CommRing R] [CommRing B] [CommRing U] [Algebra R B] [Algebra R U]

-- A product vanishing on all split coordinates vanishes under any evaluation.
private theorem split_product {r : ℕ} (s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U))
    (φ : B →ₐ[R] U) (t : U) (v : B) (d : Fin r → U)
    (hd : ∀ a, t * s (1 ⊗ₜ[R] v) a = d a) :
    ∏ a, (t * φ v - d a) = 0 := by
  have he : ∏ a, (algebraMap U (U ⊗[R] B) t * (1 ⊗ₜ[R] v) -
      algebraMap U (U ⊗[R] B) (d a)) = 0 := by
    apply s.injective
    rw [map_prod, map_zero]
    funext a
    rw [Finset.prod_apply, Pi.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    rw [map_sub, map_mul, s.commutes, s.commutes, Pi.sub_apply, Pi.mul_apply]
    exact sub_eq_zero.mpr (hd a)
  have hφ := congrArg (AlgHom.liftEquiv R U B U φ) he
  simpa only [map_prod, map_sub, map_mul, AlgHom.commutes, AlgHom.liftEquiv_tmul,
    one_smul, map_zero, Algebra.algebraMap_self_apply] using hφ

variable {A T : Type} [CommRing A] [CommRing T] [Algebra A R] [Algebra A B]
    [IsScalarTower A R B]

private theorem chart_product {p m r : ℕ} (hp : p.Prime) (f : A →+* T)
    (π ℓ : A) (hπ : π ^ p = p) (b : Fin m → B) (k₀ : Fin m)
    (h : T) (ν : Fin r → Fin m → T) (u : Fin r → T)
    (hh : ∃ N : ℕ, (p : T) ∣ h ^ N) (hu : ∀ a, u a ^ p = ν a k₀)
    (M : ℕ) (z : Fin m → A)
    (hz : ∀ a, (p : T) ^ M * f π ∣
      h * (∑ k, ν a k * f (z k)) - (p : T) ^ M * h * f ℓ * u a)
    (w v : B) (hw : ∑ k, b k * algebraMap A B (z k) = (p : B) ^ M * w)
    (hv : w ^ p - algebraMap A B ℓ ^ p * b k₀ = (p : B) * v)
    (g : T →+* U) (hg : g.comp f = (algebraMap R U).comp (algebraMap A R))
    (hunit : IsUnit (g h)) (s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U))
    (hs : ∀ a k, s (1 ⊗ₜ[R] b k) a = g (ν a k)) (φ : B →ₐ[R] U) :
    ∃ d : Fin r → T, ∏ a, (g h ^ p * φ v - g (d a)) = 0 := by
  obtain ⟨N, hN⟩ := hh
  have hpU : IsUnit (p : U) := by
    have hd := map_dvd g hN
    rw [map_natCast, map_pow] at hd
    exact isUnit_of_dvd_unit hd (hunit.pow N)
  have hl (a : Fin r) : ∃ d : T, g h ^ p * s (1 ⊗ₜ[R] v) a = g d := by
    let ψ := (AlgHom.liftEquiv R U B U).symm
      ((Pi.evalAlgHom U (fun _ : Fin r => U) a).comp s.toAlgHom)
    exact lift_row hp f π ℓ hπ b k₀ h (u a) (ν a) (hu a) M z (hz a)
      w v hw hv g hg hpU ψ (hs a)
  choose d hd using hl
  exact ⟨d, split_product s φ (g h ^ p) v (fun a => g (d a)) hd⟩

end Splitting

section Chart

variable {A R T B D : Type} [CommRing A] [CommRing R] [CommRing T] [CommRing B] [CommRing D]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]

-- Test the split equation on the localization of D, using the map from B
-- to evaluate the extra tensor factor. No cancellation of h is required.
private theorem integral_on_chart [IsReduced D] (f : A →+* T) (g : T →+* D) (t : B →+* D)
    (hc : ∀ a, t (algebraMap A B a) = g (f a)) (h : T) (v : B) (p : ℕ) {r : ℕ} (hr : 0 < r)
    (hd : ∀ (U : Type) [CommRing U] [Algebra R U] (k : T →+* U),
      k.comp f = (algebraMap R U).comp (algebraMap A R) → IsUnit (k h) →
      ∀ φ : B →ₐ[R] U, ∃ d : Fin r → T, ∏ a, (k h ^ p * φ v - k (d a)) = 0) :
    g.IsIntegralElem (g h ^ (p + 1) * t v) := by
  let U := Localization.Away (g h)
  let j := algebraMap D U
  let _ := ((j.comp t).comp (algebraMap R B)).toAlgebra
  let φ : B →ₐ[R] U := { j.comp t with commutes' := fun _ => rfl }
  have hk : (j.comp g).comp f = (algebraMap R U).comp (algebraMap A R) := by
    ext a
    change j (g (f a)) = j (t (algebraMap R B (algebraMap A R a)))
    rw [← IsScalarTower.algebraMap_apply A R B, hc]
  obtain ⟨d, he⟩ := hd U (j.comp g) hk (IsLocalization.Away.algebraMap_isUnit (g h)) φ
  rw [pow_succ', mul_assoc]
  apply integral_of_local_product g h _ hr d
  rw [map_prod]
  simp only [map_sub, map_mul, map_pow]
  exact he

end Chart

section Descent

variable {A R T B : Type} [CommRing A] [CommRing R] [CommRing T] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Module.Finite R B] [Algebra.Etale R B]

private theorem descend_integral [IsReduced T] (p : ℕ) [IsLocalization.Away (p : A) R]
    (f : A →+* T) (hpT : (p : T) ∈ nonZeroDivisors T)
    (hf : ∀ H : ℕ, 0 < H → (reductionMap p H f).FaithfullyFlat)
    {m : ℕ} (b : Fin m → B) (hb : ∀ k, IsIntegral A (b k))
    (hspan : Submodule.span R (Set.range b) = ⊤) (x : B)
    (hx : ∀ (D : Type) [CommRing D] [IsReduced D] (g : T →+* D) (t : B →+* D),
      (∀ a, t (algebraMap A B a) = g (f a)) → g.IsIntegralElem (t x)) :
    IsIntegral A x := by
  have : Module.FinitePresentation R B := .of_finite_of_finitePresentation R B
  have : Module.Projective R B := Module.Flat.projective_of_finitePresentation
  let q := Fintype.linearCombination R b
  obtain ⟨j, hj⟩ := Module.projective_lifting_property q LinearMap.id
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination R b).mp hspan)
  have hq (k : Fin m) : IsIntegral A (q (Pi.single k 1)) := by
    simpa only [q, Fintype.linearCombination_apply_single, one_smul] using hb k
  let L := Localization.Away (p : T)
  have hu : IsUnit (((algebraMap T L).comp f) (p : A)) := by
    rw [RingHom.comp_apply, map_natCast]
    exact IsLocalization.Away.algebraMap_isUnit (p : T)
  let _ := (IsLocalization.Away.lift (S := R) (p : A) hu).toAlgebra
  have hc (a : A) : algebraMap R L (algebraMap A R a) = algebraMap T L (f a) :=
    IsLocalization.Away.lift_eq (p : A) hu a
  have : IsReduced (L ⊗[R] B) := TauCeti.isReduced_of_smooth L _
  have : IsReduced (B ⊗[R] L) :=
    isReduced_of_injective (Algebra.TensorProduct.comm R B L)
      (Algebra.TensorProduct.comm R B L).injective
  refine isIntegral_of_tensor p f hf hpT hc j q (fun y => DFunLike.congr_fun hj y) hq x ?_
  apply hx (B ⊗[R] L) _ Algebra.TensorProduct.includeLeftRingHom
  intro a
  rw [IsScalarTower.algebraMap_apply A R B, RingHom.comp_apply, ← hc]
  exact DFunLike.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap _

end Descent

/-- Paper: Complete I.3.5.3.1, pp. 102–103. In the Frobenius reconstruction,
a common solution of the split congruences yields a scaled approximation to
a `p`-th root of `b k₀`. The partition gives integrality already for `ℓ * v`.
The prescribed power of `ℓ` and regularity on the base are retained for the
common interface and are not needed in this step. -/
theorem exists_scaled_approximation_of_rows {A R B T : Type}
    [CommRing A] [CommRing R] [CommRing B] [CommRing T]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Module.Finite R B] [Algebra.Etale R B] [IsReduced T]
    (p : ℕ) [hp : Fact p.Prime] [IsLocalization.Away (p : A) R]
    (f : A →+* T) (π ℓ : A) (hπ : π ^ p = p) (_hℓ : ℓ ^ (4 * p + 2) = p)
    {r m : ℕ} (hr : 0 < r) (b : Fin m → B) (hb : ∀ k, IsIntegral A (b k))
    (hspan : Submodule.span R (Set.range b) = ⊤) (k₀ : Fin m)
    {ι : Type} [Fintype ι] (h α : ι → T) (ν : ι → Fin r → Fin m → T) (u : ι → Fin r → T)
    (hh : ∀ i, ∃ N : ℕ, (p : T) ∣ h i ^ N)
    (hs : ∀ i (U : Type) [CommRing U] [Algebra R U] (g : T →+* U),
      g.comp f = (algebraMap R U).comp (algebraMap A R) → IsUnit (g (h i)) →
      ∃ s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U), ∀ a k, s (1 ⊗ₜ[R] b k) a = g (ν i a k))
    (hu : ∀ i a, u i a ^ p = ν i a k₀)
    (hα : ∑ i, α i * h i ^ (p + 1) = f ℓ)
    (_hpA : (p : A) ∈ nonZeroDivisors A) (hpT : (p : T) ∈ nonZeroDivisors T)
    (hf : ∀ H : ℕ, 0 < H → (reductionMap p H f).FaithfullyFlat)
    (M : ℕ) (z : Fin m → A)
    (hz : ∀ i c, (p : T) ^ M * f π ∣
      h i * (∑ k, ν i c k * f (z k)) - (p : T) ^ M * h i * f ℓ * u i c) :
    ∃ w v : B, w ^ p - algebraMap A B ℓ ^ p * b k₀ = (p : B) * v ∧
      IsIntegral A (algebraMap A B ℓ ^ (p + 1) * v) := by
  have hpB : IsUnit (p : B) := by
    have hR := IsLocalization.Away.algebraMap_isUnit (S := R) (p : A)
    simpa only [map_natCast] using hR.map (algebraMap R B)
  obtain ⟨w, hw⟩ := (hpB.pow M).dvd (a := ∑ k, b k * algebraMap A B (z k))
  obtain ⟨v, hv⟩ := hpB.dvd (a := w ^ p - algebraMap A B ℓ ^ p * b k₀)
  refine ⟨w, v, hv, descend_integral p f hpT hf b hb hspan _ ?_⟩
  intro D _ _ g t hc
  rw [map_mul, map_pow, hc]
  apply integral_of_partition g p h α _ _ hα
  intro i
  apply integral_on_chart (R := R) f g t hc (h i) v p hr
  intro U _ _ k hk hunit φ
  obtain ⟨s, hsval⟩ := hs i U k hk hunit
  exact chart_product hp.out f π ℓ hπ b k₀ (h i) (ν i) (u i) (hh i) (hu i)
    M z (hz i) w v hw hv k hk hunit s hsval φ

end Masullo.Foundations.PrismaticSite.AOmega.Andre
