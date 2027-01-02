module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreLinear
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Integer

/-!
# Integral descent through finite reductions

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for §7 of the
Frobenius reconstruction. Clear the projective coordinates of the powers of
one element, descend the equation modulo that denominator, and evaluate the
lifted monic polynomial in the integral closure.
-/

public section

open TensorProduct Polynomial

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

section Equations

variable {A B : Type} [CommRing A] [CommRing B]

private theorem positive_equation (g : A →+* B) (x : B) (hx : g.IsIntegralElem x) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : Fin d → A, x ^ d + ∑ k, g (z k) * x ^ (k : ℕ) = 0 := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨1, Nat.one_pos, 0, Subsingleton.elim _ _⟩
  have : Nontrivial A := g.domain_nontrivial
  obtain ⟨P, hm, he⟩ := hx
  -- Multiplying by X guarantees positive degree even for a constant witness.
  let Q := P * X
  have hQ : Q.Monic := hm.mul monic_X
  have hdeg : 0 < Q.natDegree := by
    rw [natDegree_mul_X hm.ne_zero]
    exact Nat.succ_pos _
  have hzero : Q.eval₂ g x = 0 := by rw [eval₂_mul_X, he, zero_mul]
  refine ⟨Q.natDegree, hdeg, fun k => Q.coeff k, ?_⟩
  conv_lhs at hzero => rw [hQ.as_sum]
  simpa only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    ← Fin.sum_univ_eq_sum_range] using hzero

private theorem integral_of_residual [Algebra A B] (x : B) {d : ℕ} (hd : 0 < d)
    (a : Fin d → A)
    (hr : IsIntegral A (x ^ d + ∑ k, algebraMap A B (a k) * x ^ (k : ℕ))) :
    IsIntegral A x := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · rw [Subsingleton.elim x 0]
    exact isIntegral_zero
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  have hdeg : (X ^ d + ∑ k, C (a k) * X ^ (k : ℕ)).natDegree = d := by
    apply natDegree_eq_of_degree_eq_some
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact degree_sum_fin_lt a
  apply IsIntegral.of_aeval_monic (monic_X_pow_add (degree_sum_fin_lt a))
    (hdeg.trans_ne hd.ne.symm)
  simpa only [map_add, map_pow, map_sum, map_mul, aeval_X, aeval_C] using hr

end Equations

section Coordinates

variable {A R T L ι κ : Type} [CommRing A] [CommRing R] [CommRing T] [CommRing L]
    [Algebra A R] [Algebra T L] [Algebra R L] [Fintype ι] [Fintype κ]

private theorem clear_positive (p : ℕ) [IsLocalization.Away (p : A) R]
    (f : ι → R) :
    ∃ H : ℕ, 0 < H ∧ ∃ D : ι → A, ∀ i,
      algebraMap A R (D i) = (p : R) ^ H * f i := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (p : A)) f
  refine ⟨n + 1, Nat.succ_pos _, fun i => (p : A) * (hn i).choose, fun i => ?_⟩
  have he : algebraMap A R (hn i).choose = (p : A) ^ n • f i := (hn i).choose_spec
  rw [map_mul, he, Algebra.smul_def, map_pow, map_natCast, pow_succ,
    mul_comm ((p : R) ^ n) (p : R), mul_assoc]

private theorem descend_coordinates (p : ℕ) [IsLocalization.Away (p : A) R]
    [IsLocalization.Away (p : T) L] (h : A →+* T)
    (hf : ∀ H : ℕ, 0 < H → (reductionMap p H h).FaithfullyFlat)
    (hp : (p : T) ∈ nonZeroDivisors T)
    (hc : ∀ u, algebraMap R L (algebraMap A R u) = algebraMap T L (h u))
    (v : ι → κ → R) (y : ι → R) (z : κ → T)
    (hz : ∀ i, ∑ k, algebraMap R L (v i k) * algebraMap T L (z k) =
      algebraMap R L (y i)) :
    ∃ a : κ → A, ∀ i, ∃ u : A,
      algebraMap A R u = (∑ k, v i k * algebraMap A R (a k)) - y i := by
  -- Include the target as the extra column so the denominator is common to both sides.
  obtain ⟨H, hH, D, hD⟩ := clear_positive (A := A) p
    (fun t : ι × Option κ => t.2.elim (y t.1) (v t.1))
  let V (i : ι) (k : κ) := D (i, some k)
  let b (i : ι) := D (i, none)
  have hV (i : ι) (k : κ) : algebraMap A R (V i k) = (p : R) ^ H * v i k :=
    hD (i, some k)
  have hb (i : ι) : algebraMap A R (b i) = (p : R) ^ H * y i := hD (i, none)
  have he (i : ι) : ∑ k, h (V i k) * z k = h (b i) := by
    apply IsLocalization.injective L (Submonoid.powers_le.mpr hp)
    simp only [map_sum, map_mul, ← hc, hV, hb, mul_assoc, ← Finset.mul_sum, hz]
  -- Precision H ensures that the residual is divisible by the common denominator.
  obtain ⟨a, ha⟩ := descend_linear_mod_pow p H h (hf H hH) V b z
    (fun i => by
      rw [he, sub_self]
      exact dvd_zero _)
  refine ⟨a, fun i => ?_⟩
  obtain ⟨u, hu⟩ := ha i
  refine ⟨u, ?_⟩
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := R) (p : A) H).mul_left_cancel
  rw [← map_pow, ← map_mul, ← hu]
  simp only [map_sub, map_sum, map_mul, hV, hb, map_pow, map_natCast,
    mul_sub, Finset.mul_sum, mul_assoc]

end Coordinates

section Retraction

variable {A R B T L ι : Type} [CommRing A] [CommRing R] [CommRing B] [CommRing T]
    [CommRing L] [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Algebra T L] [Algebra R L] [Fintype ι] [DecidableEq ι]

private theorem integral_of_coordinates
    (j : B →ₗ[R] (ι → R)) (q : (ι → R) →ₗ[R] B) (hj : Function.LeftInverse q j)
    (hq : ∀ i, IsIntegral A (q (Pi.single i 1))) (x : B)
    (hx : ∀ i, ∃ u, algebraMap A R u = j x i) : IsIntegral A x := by
  choose u hu using hx
  have he : j x = ∑ i, algebraMap A R (u i) • (Pi.single i (1 : R) : ι → R) := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      hu, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← hj x, he, map_sum]
  apply IsIntegral.sum
  intro i _
  rw [map_smul, IsScalarTower.algebraMap_smul R]
  exact (hq i).smul (u i)

private theorem tensor_equation (b : B)
    (hb : ((Algebra.TensorProduct.includeRight (R := R) (A := B)).toRingHom.comp
      (algebraMap T L)).IsIntegralElem (b ⊗ₜ[R] (1 : L))) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : Fin d → T,
      (b ^ d) ⊗ₜ[R] (1 : L) + ∑ k : Fin d, (b ^ (k : ℕ)) ⊗ₜ[R] algebraMap T L (z k) = 0 := by
  obtain ⟨d, hd, z, hz⟩ := positive_equation _ _ hb
  refine ⟨d, hd, z, ?_⟩
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using hz

private theorem apply_coordinate (l : B →ₗ[R] R) (b : B) {d : ℕ} (z : Fin d → T)
    (hz : (b ^ d) ⊗ₜ[R] (1 : L) +
      ∑ k : Fin d, (b ^ (k : ℕ)) ⊗ₜ[R] algebraMap T L (z k) = 0) :
    ∑ k : Fin d, algebraMap R L (l (b ^ (k : ℕ))) * algebraMap T L (z k) =
      algebraMap R L (-l (b ^ d)) := by
  have he := congrArg (TensorProduct.lid R L) (congrArg (l.rTensor L) hz)
  simp only [map_add, map_sum, map_zero, LinearMap.rTensor_tmul, lid_tmul, Algebra.smul_def,
    mul_one] at he
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)

/-- Integral descent for a finite projective retraction with integral generators.
Here `R = A[1/p]` and `L = T[1/p]`. The map on the right tensor factor specifies
the `T`-algebra structure. We only need regularity of `p` on `T`, since the
denominator on the base side is cancelled in `R`. -/
theorem isIntegral_of_tensor (p : ℕ) [IsLocalization.Away (p : A) R]
    [IsLocalization.Away (p : T) L] (h : A →+* T)
    (hf : ∀ H : ℕ, 0 < H → (reductionMap p H h).FaithfullyFlat)
    (hp : (p : T) ∈ nonZeroDivisors T)
    (hc : ∀ u, algebraMap R L (algebraMap A R u) = algebraMap T L (h u))
    (j : B →ₗ[R] (ι → R)) (q : (ι → R) →ₗ[R] B) (hj : Function.LeftInverse q j)
    (hq : ∀ i, IsIntegral A (q (Pi.single i 1))) (b : B)
    (hb : ((Algebra.TensorProduct.includeRight (R := R) (A := B)).toRingHom.comp
      (algebraMap T L)).IsIntegralElem (b ⊗ₜ[R] (1 : L))) :
    IsIntegral A b := by
  obtain ⟨d, hd, z, hz⟩ := tensor_equation b hb
  obtain ⟨a, ha⟩ := descend_coordinates p h hf hp hc
    (fun i (k : Fin d) => j (b ^ (k : ℕ)) i) (fun i => -j (b ^ d) i) z
    (fun i => apply_coordinate ((LinearMap.proj i).comp j) b z hz)
  apply integral_of_residual b hd a
  apply integral_of_coordinates j q hj hq
  intro i
  obtain ⟨u, hu⟩ := ha i
  refine ⟨u, ?_⟩
  rw [hu, sub_neg_eq_add, add_comm, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← Algebra.smul_def, ← IsScalarTower.algebraMap_smul R, map_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm]

end Retraction

end Masullo.Foundations.PrismaticSite.AOmega.Andre
