module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreExtension
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreApproximation
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreSeparate
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreSolution
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreSplitting

/-!
# A perfectoid cover with local splittings and a partition

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary construction for Direct §3 and
Diagonal §3. First split finitely many monic equations. Then extract roots of the
denominators and of the coordinates of a distinguished generator on a common
cover. The partition expresses the image of the chosen root of `p` as a sum of
multiples of the `(p + 1)`-st powers of the new denominators.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open TauCeti.Perfectoid TensorProduct
open scoped nonZeroDivisors

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary step of Direct §3.
Clear denominators of module generators over `A[1/p]` and include zero and
the integral input `x`. Return the index of `x` for use in the splitting. -/
theorem exists_integral_spanning_family {A : Type} (R : Type) {B : Type}
    [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra R B]
    [Algebra A B] [IsScalarTower A R B] [Module.Finite R B]
    (p : ℕ) [IsLocalization.Away (p : A) R] {x : B} (hx : IsIntegral A x) :
    ∃ (m : ℕ) (b : Fin m → B) (k₀ : Fin m), (∀ k, IsIntegral A (b k)) ∧
      Submodule.span R (Set.range b) = ⊤ ∧ (∃ k, b k = 0) ∧ b k₀ = x := by
  obtain ⟨m, b, hb, hspan, hzero, k₀, hk⟩ :=
    Separate.exists_integral_spanning_family R (p : A) hx
  exact ⟨m, b, k₀, hb, hspan, hzero, hk⟩

section Partition

/-- Extract deep roots of the denominators and single roots of the chosen
coordinates. Keeping the power relating each new denominator to the original
one lets us transport the splitting to any ring inverting the new denominator. -/
private theorem partition_with_roots {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    [IsIntegralPerfectoid p S] [Fact ¬IsUnit (p : S)] {t : PreTilt S p} {π ℓ : S}
    (hS : (p : S) ∈ S⁰) (ht : t.untilt = (p : S)) (hπ : π ^ p = p)
    (hℓ : ℓ ^ (4 * p + 2) = p) {ι κ : Type} [Fintype ι] [Finite κ]
    (d : ι → S) {K : ℕ} (hK : (p : S) ^ K ∈ Ideal.span (Set.range d)) (v : κ → S) :
    ∃ (T : Type) (_ : CommRing T) (j : S →+* T), Cover p j ∧
      ∃ (h α : ι → T) (u : κ → T) (N : ℕ), (∀ i, h i ^ N = j (d i)) ∧
        (∀ c, u c ^ p = j (v c)) ∧ ∑ i, α i * h i ^ (p + 1) = j ℓ := by
  obtain ⟨n, partition⟩ := exists_partition_depth p ((4 * p + 2) * K) (p + 1)
  obtain ⟨D, _, e, he, s, hs⟩ := adjoinRoots (@andreSolution p _) hS ht d n
  have perfD := he.perfectoid
  have nonunitD : Fact ¬IsUnit (p : D) := ⟨he.not_isUnit⟩
  obtain ⟨T, _, q, hq, u, hu⟩ :=
    adjoinRoots (@andreSolution p _) he.regular (he.map_tilt ht) (e ∘ v) 1
  have perfT := hq.perfectoid
  let j := q.comp e
  have hmem : (j ℓ) ^ ((4 * p + 2) * K) ∈ Ideal.span (Set.range (j ∘ d)) := by
    rw [pow_mul, ← map_pow, hℓ, ← map_pow, Set.range_comp, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem j hK
  have hroots (i : ι) : q (s i) ^ (p ^ n) = j (d i) := by
    rw [← map_pow, hs]
    rfl
  obtain ⟨h, α, _, hh, hsum⟩ := partition (π := j π) (s := q ∘ s) hq.regular
    (by rw [← map_pow, hπ, map_natCast]) (by rw [← map_pow, hℓ, map_natCast])
    hmem (le_refl n) hroots
  simp only [pow_one] at hu
  exact ⟨T, _, j, hq.comp he, h, α, u, p ^ (n - 1), hh, hu, hsum.symm⟩

end Partition

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary splitting and partition
for Direct §3 and Diagonal §3. On one cover the integral coordinates realize
splittings after every compatible base change inverting the corresponding
denominator. The coordinates at `k₀` admit `p`-th roots, and the weighted
`(p + 1)`-st powers of the denominators sum to the image of `ℓ`. -/
theorem exists_split_partition {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Module.Finite R B] [Algebra.Etale R B] [IsIntegrallyClosedIn A R]
    (p : ℕ) [Fact p.Prime] [IsLocalization.Away (p : A) R]
    [IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    {t : PreTilt A p} {π ℓ : A} (hA : (p : A) ∈ A⁰) (ht : t.untilt = (p : A))
    (hπ : π ^ p = p) (hℓ : ℓ ^ (4 * p + 2) = p)
    {m r : ℕ} (_hrpos : 0 < r) (hr : Module.rankAtStalk (R := R) B = r)
    (hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R)) (b : Fin m → B)
    (hb : ∀ k, IsIntegral A (b k)) (hspan : Submodule.span R (Set.range b) = ⊤)
    (hzero : ∃ k, b k = 0) (k₀ : Fin m) :
    ∃ (T : Type) (_ : CommRing T) (f : A →+* T), Cover p f ∧
      ∃ (ι : Type) (_ : Fintype ι) (h α : ι → T) (ν : ι → Fin r → Fin m → T)
        (u : ι → Fin r → T),
        (∀ i, ∃ N : ℕ, (p : T) ∣ h i ^ N) ∧
        (∀ i (U : Type) [CommRing U] [Algebra R U] (g : T →+* U),
          g.comp f = (algebraMap R U).comp (algebraMap A R) → IsUnit (g (h i)) →
          ∃ s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U),
            ∀ a k, s (1 ⊗ₜ[R] b k) a = g (ν i a k)) ∧
        (∀ i a, u i a ^ p = ν i a k₀) ∧
        ∑ i, α i * h i ^ (p + 1) = f ℓ := by
  obtain ⟨J, _, Q, hQ, split⟩ :=
    Splitting.exists_monic_splitting_cover p hr hunit b hb hspan hzero
  obtain ⟨S, _, f, hf, a, ha⟩ :=
    splitFamily (@andreSolution p _) hA ht Q (fun j => (hQ j).1)
  obtain ⟨ι, _, d, ν, hd, ⟨K, hK⟩, hsplit⟩ := split S f (fun j => by
    rw [← (hQ j).2]
    exact ⟨a j, ha j⟩)
  have perfS := hf.perfectoid
  have nonunitS : Fact ¬IsUnit (p : S) := ⟨hf.not_isUnit⟩
  obtain ⟨T, _, j, hj, h, α, u, N, hh, hu, hsum⟩ :=
    partition_with_roots (π := f π) (ℓ := f ℓ) hf.regular (hf.map_tilt ht)
      (by rw [← map_pow, hπ, map_natCast]) (by rw [← map_pow, hℓ, map_natCast])
      d hK (fun c : ι × Fin r => ν c.1 c.2 k₀)
  refine ⟨T, _, j.comp f, hj.comp hf, ι, _, h, α, fun i a k => j (ν i a k),
    fun i a => u (i, a), ?_, ?_, fun i a => hu (i, a), hsum⟩
  · intro i
    refine ⟨N, ?_⟩
    rw [hh]
    simpa only [map_natCast] using map_dvd j (hd i)
  · intro i U _ _ g hg hi
    apply hsplit i U (g.comp j) hg
    rw [RingHom.comp_apply, ← hh, map_pow]
    exact hi.pow N

end Masullo.Foundations.PrismaticSite.AOmega.Andre
