module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreExtension
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreTensor
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreDiagonal
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreWeights

/-!
# A common solution on the completed tensor square

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for Diagonal §§1–3.
Evaluate the fixed diagonal matrix on two local splittings. The partition
then gives one vector over the cover satisfying all rows on the overlap.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open TauCeti.Perfectoid
open scoped TensorProduct nonZeroDivisors

variable {A B T ι : Type} [CommRing A] [CommRing B] [CommRing T] {m r : ℕ}

section Local

/-- Inverting an element with a power divisible by `p` extends the base map to `R`. -/
private theorem exists_compatible_algebra (R : Type) [CommRing R] [Algebra A R]
    (p : ℕ) [IsLocalization.Away (p : A) R] (f : A →+* T)
    {U : Type} [CommRing U] (g : T →+* U) {x : T}
    (hx : ∃ N : ℕ, (p : T) ∣ x ^ N) (hg : IsUnit (g x)) :
    ∃ _ : Algebra R U, g.comp f = (algebraMap R U).comp (algebraMap A R) := by
  obtain ⟨N, hN⟩ := hx
  have hp : IsUnit ((g.comp f) (p : A)) := by
    rw [RingHom.comp_apply, map_natCast]
    apply isUnit_of_dvd_unit (map_dvd g hN)
    rw [map_pow]
    exact hg.pow N
  exact ⟨(IsLocalization.Away.lift (S := R) _ hp).toAlgebra,
    (IsLocalization.Away.lift_comp _ hp).symm⟩

/-- On each product open we use one coordinate of the left splitting as the
point, and retain the entire right splitting. The coefficients come from `A`
and are independent of the opens and the chosen coordinate. -/
private theorem exists_local_relations (R : Type) [CommRing R] [Algebra A R] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B] (p : ℕ) [IsLocalization.Away (p : A) R]
    (f : A →+* T) (b : Fin m → B) (hb : Submodule.span R (Set.range b) = ⊤)
    (k₀ : Fin m) (h : ι → T) (ν : ι → Fin r → Fin m → T) (u : ι → Fin r → T)
    (hh : ∀ i, ∃ N : ℕ, (p : T) ∣ h i ^ N)
    (hs : ∀ i (U : Type) [CommRing U] [Algebra R U] (g : T →+* U),
      g.comp f = (algebraMap R U).comp (algebraMap A R) → IsUnit (g (h i)) →
      ∃ s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U), ∀ c k, s (1 ⊗ₜ[R] b k) c = g (ν i c k))
    (hu : ∀ i c, u i c ^ p = ν i c k₀)
    {C : Type} [CommRing C] (g₁ g₂ : T →+* C) (he : ∀ x, g₁ (f x) = g₂ (f x)) :
    ∃ (M : ℕ) (a : Fin m → Fin m → A), ∀ i c j,
      Weights.Relations p M (g₁ (h i) * g₂ (h j))
        (fun d ↦ ∑ k, ∑ n, g₁ (f (a k n)) * g₁ (ν i c k) * g₂ (ν j d n))
        (fun d ↦ g₂ (u j d)) (g₁ (u i c)) := by
  obtain ⟨M, a, -, hmat⟩ := Diagonal.exists_diagonal_matrix A R p b hb
  refine ⟨M, a, fun i c j ↦ ?_⟩
  let U := Localization.Away (g₁ (h i) * g₂ (h j))
  let q := algebraMap C U
  have hunit : IsUnit (q (g₁ (h i) * g₂ (h j))) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hunit
  obtain ⟨algRU, hl⟩ := exists_compatible_algebra R p f (q.comp g₁) (hh i) hunit.1
  have hr : (q.comp g₂).comp f = (algebraMap R U).comp (algebraMap A R) := by
    rw [← hl]
    ext x
    simp only [RingHom.comp_apply, he]
  let algAU := ((q.comp g₁).comp f).toAlgebra
  have tower : IsScalarTower A R U := IsScalarTower.of_algebraMap_eq (DFunLike.congr_fun hl)
  obtain ⟨s₁, hs₁⟩ := hs i U (q.comp g₁) hl hunit.1
  obtain ⟨s₂, hs₂⟩ := hs j U (q.comp g₂) hr hunit.2
  let φ : B →ₐ[R] U :=
    (((Pi.evalAlgHom U (fun _ : Fin r ↦ U) c).comp s₁.toAlgHom).restrictScalars R).comp
      Algebra.TensorProduct.includeRight
  have hφ (k : Fin m) : φ (b k) = (q.comp g₁) (ν i c k) := hs₁ c k
  obtain ⟨hsq, hsum, hdiff⟩ := hmat U φ r s₂
  have hd (d : Fin r) := hdiff d (b k₀)
  simp only [hφ, hs₂, ← hu, map_pow] at hsq hsum hd
  simp only [Weights.Relations, map_sum, map_mul]
  exact ⟨hsq, hsum, hd⟩

end Local

section Partition

/-- Apply the partition in the right copy. Agreement on the base identifies
both its sum and all the matrix coefficients with their left images. -/
private theorem weights_congruence {C : Type} [CommRing C] {p M : ℕ} [Fact p.Prime]
    [IsIntegralPerfectoid p C] (f : A →+* T) (g₁ g₂ : T →+* C)
    (he : ∀ x, g₁ (f x) = g₂ (f x)) (hreg : (p : C) ∈ C⁰)
    {π ℓ : A} (hπ : g₁ (f π) ^ p = p) (a : Fin m → Fin m → A)
    [Fintype ι] (h α : ι → T) (ν : ι → Fin r → Fin m → T) (u : ι → Fin r → T)
    (hh : ∀ i, ∃ N : ℕ, (p : T) ∣ h i ^ N) (hpart : ∑ i, α i * h i ^ (p + 1) = f ℓ)
    (hD : ∀ i c j, Weights.Relations p M (g₁ (h i) * g₂ (h j))
      (fun d ↦ ∑ k, ∑ n, g₁ (f (a k n)) * g₁ (ν i c k) * g₂ (ν j d n))
      (fun d ↦ g₂ (u j d)) (g₁ (u i c))) (i : ι) (c : Fin r) :
    (p : C) ^ M * g₁ (f π) ∣
      (∑ k, g₁ (h i * ν i c k) * g₂ (Weights.t (p + 1) (fun k n ↦ f (a k n)) α h ν u k)) -
        g₁ ((p : T) ^ M * h i * f ℓ * u i c) := by
  have hsum : ∑ j, g₂ (α j) * g₂ (h j) ^ (p + 1) = g₁ (f ℓ) := by
    rw [he, ← hpart, map_sum]
    simp only [map_mul, map_pow]
  have hpow (i j : ι) : ∃ N : ℕ, (p : C) ∣ (g₁ (h i) * g₂ (h j)) ^ N := by
    obtain ⟨N, hN⟩ := hh i
    refine ⟨N, ?_⟩
    rw [mul_pow]
    apply dvd_mul_of_dvd_left
    simpa only [map_natCast, map_pow] using map_dvd g₁ hN
  have hv := Weights.dvd_sum_mul_t_sub hreg hπ (Nat.succ_pos p)
    (fun k n ↦ g₁ (f (a k n))) (fun j ↦ g₁ (h j)) (fun j ↦ g₂ (h j)) (fun j ↦ g₂ (α j))
    (fun j d k ↦ g₁ (ν j d k)) (fun j d k ↦ g₂ (ν j d k))
    (fun j d ↦ g₁ (u j d)) (fun j d ↦ g₂ (u j d)) hsum hpow hD i c
  simpa only [map_mul, map_pow, map_natCast, Weights.map_t, ← he, Finset.mul_sum, mul_assoc]
    using hv

end Partition

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary overlap congruence for
André descent. For the rows indexed by `(i, c)`, one exponent and one vector
over `T` solve the system modulo `p ^ M * π` in the completed tensor square.
The row coefficients and targets are in the left copy, the vector in the right.
Only the partition identity for `ℓ` is needed at this step. -/
theorem exists_overlap_weights (R : Type) [CommRing R] [Algebra A R] [Algebra R B]
    [Algebra A B] [IsScalarTower A R B] [Module.Finite R B] [Algebra.Etale R B]
    (p : ℕ) [Fact p.Prime] [IsLocalization.Away (p : A) R] [IsIntegralPerfectoid p A]
    (ha : (p : A) ∈ A⁰) (f : A →+* T) (hf : Cover p f)
    (π ℓ : A) (hπ : π ^ p = p) (_hℓ : ℓ ^ (4 * p + 2) = p)
    (b : Fin m → B) (hb : Submodule.span R (Set.range b) = ⊤) (k₀ : Fin m)
    [Fintype ι] (h α : ι → T) (ν : ι → Fin r → Fin m → T) (u : ι → Fin r → T)
    (hh : ∀ i, ∃ N : ℕ, (p : T) ∣ h i ^ N)
    (hs : ∀ i (U : Type) [CommRing U] [Algebra R U] (g : T →+* U),
      g.comp f = (algebraMap R U).comp (algebraMap A R) → IsUnit (g (h i)) →
      ∃ s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U), ∀ c k, s (1 ⊗ₜ[R] b k) c = g (ν i c k))
    (hu : ∀ i c, u i c ^ p = ν i c k₀)
    (hpart : ∑ i, α i * h i ^ (p + 1) = f ℓ) :
    ∃ (M : ℕ) (t : Fin m → T), ∀ i c,
      (p : Overlap p f) ^ M * Overlap.left p f (f π) ∣
        (∑ k, Overlap.left p f (h i * ν i c k) * Overlap.right p f (t k)) -
          Overlap.left p f ((p : T) ^ M * h i * f ℓ * u i c) := by
  let g₁ := Overlap.left p f
  let g₂ := Overlap.right p f
  have he : ∀ x, g₁ (f x) = g₂ (f x) := Overlap.agree p f
  obtain ⟨M, a, hD⟩ := exists_local_relations R p f b hb k₀ h ν u hh hs hu g₁ g₂ he
  have ht := hf.perfectoid
  have hc := Overlap.integralPerfectoid p f ha hf.regular hf.flat hπ
  have hreg := Overlap.regular p f ha hf.regular hf.flat
  exact ⟨M, Weights.t (p + 1) (fun k n ↦ f (a k n)) α h ν u,
    weights_congruence f g₁ g₂ he hreg (Overlap.root_pow p f hπ) a h α ν u hh hpart hD⟩

end Masullo.Foundations.PrismaticSite.AOmega.Andre
