module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PerturbDivides
public import StacksFrontier.RingTheory.Henselian.Pair.Criteria.Characterizations
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Descent of the last rational open along a dense map
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V] (p : ℕ)

/-- Approximate a rational row from V by a row in A. The p-power bound
on the ideal is unchanged. The test for factorization through the rational
open agrees in every p-complete target, functorially along A → V. -/
theorem perturb_row (hA : HenselianPair A (Ideal.span {(p : A)}))
    (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a)
    {ι : Type*} {a : ι → V} {g : V} {k : ℕ}
    (hk : (p : V)^k ∈ Ideal.span (insert g (Set.range a))) :
    ∃ (b : ι → A) (d : A), (p : A)^k ∈ Ideal.span (insert d (Set.range b)) ∧
      (p : V)^(k+1) ∣ g - algebraMap A V d ∧
      (∀ i, (p : V)^(k+1) ∣ a i - algebraMap A V (b i)) ∧
      ∀ (T : Type u) [CommRing T], IsAdicComplete (Ideal.span {(p : T)}) T →
        ∀ f : V →+* T, (∀ i, f g ∣ f (a i)) ↔
          ∀ i, f (algebraMap A V d) ∣ f (algebraMap A V (b i)) := by
  have hp : (p : A) ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    exact hA.1 (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨d, hd'⟩ := hd (k+1) g
  choose b hb using fun i => hd (k+1) (a i)
  have hk' : (p : A)^k ∈ Ideal.span (insert d (Set.range b)) := by
    refine perturb_span p hp (hd _) (hr _) _ _ ?_ hk
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨d, Ideal.subset_span (Set.mem_insert _ _), hd'⟩
    · exact ⟨b i, Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩), hb i⟩
  refine ⟨b, d, hk', hd', hb, fun T _ hT f => ?_⟩
  have ht : (p : T) ∈ Ring.jacobson T := by
    rw [← Ideal.jacobson_bot]
    exact (henselianPair_of_henselianRing T (Ideal.span {(p : T)})).1
      (Ideal.subset_span (Set.mem_singleton _))
  apply perturb_test p hk hk' ht f (f.comp (algebraMap A V))
  · simpa only [map_pow, map_natCast, map_sub, RingHom.comp_apply] using map_dvd f hd'
  · intro i
    simpa only [map_pow, map_natCast, map_sub, RingHom.comp_apply] using map_dvd f (hb i)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
