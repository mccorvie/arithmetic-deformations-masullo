module

public import Masullo.PartI.Chapter3.Periods.GaussianObstruction
public import Masullo.PartI.Chapter3.Periods.ScalarComparison.PeriodCoefficientBridge
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Gaussian_Imports

/-!
# Testing descent at 3 on the two Gaussian generators

Paper: Complete, Theorem I.3.5.3.2, p. 104. The free two-point Betti
module detects equality already over one period ring.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open scoped TensorProduct

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "D₂" => PowerSeries B₂
local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "z(" R ")" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

/-- The element z in the localized cohomology of the Gaussian scheme. -/
@[expose] def gaussianZ : Q₀ :=
  toQY gaussian.hom gs 0 (gaussianSections.symm (PowerSeries.C z(B₂)))

local instance domainTwo : IsDomain B₂ :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (show (((2 : ℕ+) : ℕ) : ℤ) ≠ 0 from by decide))

section Quadratic

open Polynomial

private theorem quadratic_span (R : Type) [CommRing R] [Nontrivial R] (x : G(R)) :
    ∃ a b : R, x = a • (1 : G(R)) + b • z(R) := by
  have hm : (Polynomial.X ^ 2 + 1 : R[X]).Monic := by
    simpa only [map_one] using monic_X_pow_add_C (1 : R) two_ne_zero
  have hd : (Polynomial.X ^ 2 + 1 : R[X]).natDegree = 2 := by
    simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : R)) (n := 2))
  let b := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  refine ⟨b.equivFun x 0, b.equivFun x 1, ?_⟩
  refine (b.equivFun.symm_apply_apply x).symm.trans ?_
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  have hb (i : Fin 2) : b i = z(R) ^ i.val := by
    simp only [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
      AdjoinRoot.powerBasis'_gen]
    rfl
  rw [hb, hb]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]

private theorem quadratic_mul {R A : Type} [CommRing R] [Nontrivial R]
    [CommRing A] [Algebra R A] (e : G(R) →ₗ[R] A) (h : e 1 = 1)
    (hz : e z(R) * e z(R) = -1) (x y : G(R)) : e (x*y) = e x * e y := by
  have hr : z(R) * z(R) = -1 := by
    have hr := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 + 1 : R[X]))
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at hr
    rw [← pow_two]
    exact eq_neg_of_add_eq_zero_left hr
  obtain ⟨a,b,rfl⟩ := quadratic_span R x
  obtain ⟨c,d,rfl⟩ := quadratic_span R y
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hr, map_add, map_smul, map_neg, h, hz]

/-- Paper: Complete I.3.5.3.2, p. 104. A putative descent is ruled out by
the unit equation and the single quadratic relation. -/
theorem gaussian_generators (e : Q₀ ≃ₗ[L₂] V₀) (h : e gaussianQOne = gaussianVOne)
    (hz : gaussianVMul (e gaussianZ) (e gaussianZ) = -gaussianVOne) : False := by
  let a := gaussianQ.symm.trans (e.trans gaussianV)
  have ha (x : Q₀) : a (gaussianQ x) = gaussianV (e x) := by
    simp only [a, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have hu : a 1 = 1 := by rw [← gaussianQ_one, ha, h, gaussianV_one]
  have hr : a z(L₂) * a z(L₂) = -1 := by
    rw [← gaussianQ_root, ha, ← gaussianV_mul]
    exact (congrArg gaussianV hz).trans ((map_neg gaussianV _).trans (congrArg Neg.neg gaussianV_one))
  apply gaussian_no_multiplicative_equiv e
  intro x y
  apply gaussianV.injective
  rw [gaussianV_mul, ← ha, ← ha, ← ha, gaussianQ_mul]
  exact quadratic_mul a.toLinearMap hu hr _ _

end Quadratic

section Descent

private theorem injectiveFlat {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] (f : R →+* S) (hf : f.Flat) : Function.Injective f := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  exact (faithfulSMul_iff_algebraMap_injective R S).mp inferInstance

local instance threePrime : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three)
local instance threeW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local instance gaussPeriod : Algebra L₂ T₃ := d.toTp.toAlgebra

/-- The specified coefficient homomorphism into the single period ring is injective. -/
theorem periodThree_injective : Function.Injective d.toTp := by
  let := d.nonunit
  let := d.adic
  have : Nontrivial d.W :=
    (WittVector.fontaineTheta (Masullo.ADII.Scholze.valuationRing ℂ_[3]) 3).domain_nontrivial
  have hi := injectiveFlat d.dw (DtoW_flat d)
  apply IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers (PowerSeries.X : D₂)) L₂
  intro x hx
  rw [← RingHom.comp_apply, ← d.toTp_comp, RingHom.comp_apply] at hx
  obtain ⟨⟨_,k,rfl⟩,hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers d.μ) T₃ _).mp hx
  change d.μ ^ k * d.dw x = 0 at hk
  rw [← d.dw_X, ← map_pow, ← map_mul, ← map_zero d.dw] at hk
  rw [(mul_eq_zero.mp (hi hk)).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero), map_zero]

private theorem detect {R T V : Type} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup V] [Module R V] (e : V ≃ₗ[R] R × R)
    (hi : Function.Injective (algebraMap R T)) {x y : V}
    (h : (1 : T) ⊗ₜ[R] x = 1 ⊗ₜ[R] y) : x = y := by
  have test (u : R × R →ₗ[R] R) : u (e x) = u (e y) := by
    let m := (Algebra.linearMap R T) ∘ₗ u ∘ₗ e.toLinearMap
    have a := congrArg (m.liftBaseChange T) h
    rw [LinearMap.liftBaseChange_one_tmul, LinearMap.liftBaseChange_one_tmul] at a
    exact hi a
  exact e.injective (Prod.ext (test (LinearMap.fst _ _ _)) (test (LinearMap.snd _ _ _)))

/-- Paper: Complete I.3.5.3.2, p. 104. For any independently specified
product and unit on the common period target, it suffices to check the
q-map on 1 and z. The two descent equations are needed only there as well. -/
theorem no_gaussian_descent {H : Type*} [AddCommGroup H] [Module T₃ H]
    (one : H) (mul : H → H → H) (b : (T₃ ⊗[L₂] V₀) ≃ₗ[T₃] H)
    (hb : b (1 ⊗ₜ[L₂] gaussianVOne) = one)
    (hm : ∀ x y, b (1 ⊗ₜ[L₂] gaussianVMul x y) =
      mul (b (1 ⊗ₜ[L₂] x)) (b (1 ⊗ₜ[L₂] y)))
    (q : (T₃ ⊗[L₂] Q₀) →ₗ[T₃] H)
    (hq : q (1 ⊗ₜ[L₂] gaussianQOne) = one)
    (hz : mul (q (1 ⊗ₜ[L₂] gaussianZ)) (q (1 ⊗ₜ[L₂] gaussianZ)) = -one)
    (e : Q₀ ≃ₗ[L₂] V₀)
    (h1 : b (1 ⊗ₜ[L₂] e gaussianQOne) = q (1 ⊗ₜ[L₂] gaussianQOne))
    (h2 : b (1 ⊗ₜ[L₂] e gaussianZ) = q (1 ⊗ₜ[L₂] gaussianZ)) : False := by
  have hi : Function.Injective (algebraMap L₂ T₃) := periodThree_injective d
  apply gaussian_generators e
  · exact detect gaussianV hi (b.injective (h1.trans (hq.trans hb.symm)))
  · apply detect gaussianV hi
    apply b.injective
    rw [hm, h2, hz, TensorProduct.tmul_neg, map_neg, hb]

end Descent

end Masullo.Complete.BettiLattices.ProperBetaBMS57
