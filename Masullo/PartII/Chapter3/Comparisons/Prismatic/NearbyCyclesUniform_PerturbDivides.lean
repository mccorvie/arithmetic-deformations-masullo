module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PerturbSpan
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The universal divisibility test for a perturbed rational chart
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
variable {S T : Type u} [CommRing S] [CommRing T] (p : ℕ)

/-- At a target of a rational chart the denominator divides the fixed
power of p generating an open subideal. -/
theorem denominator_bound {ι : Type*} {a : ι → S} {g : S} {k : ℕ}
    (hk : (p : S)^k ∈ Ideal.span (insert g (Set.range a))) (f : S →+* T)
    (hd : ∀ i, f g ∣ f (a i)) : f g ∣ (p : T)^k := by
  have h : Ideal.span (insert g (Set.range a)) ≤ (Ideal.span {f g}).comap f := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Ideal.mem_span_singleton.mpr (dvd_refl _)
    · exact Ideal.mem_span_singleton.mpr (hd i)
  simpa only [Ideal.mem_comap, Ideal.mem_span_singleton, map_pow, map_natCast] using h hk

/-- As soon as g divides p^k in a target, shifting g by an error of
order k+1 gives an associate, without cancelling g in that target. -/
theorem denominator_associated (hT : (p : T) ∈ Ring.jacobson T) {g g' : T} {k : ℕ}
    (hg : g ∣ (p : T)^k) (he : (p : T)^(k+1) ∣ g - g') : Associated g g' := by
  apply associated_of_error p hT
  rw [dvd_sub_comm]
  rw [pow_succ] at he
  exact (mul_dvd_mul_right hg _).trans he

private theorem test_forward {ι : Type*} {a a' : ι → T} {g g' : T} {k : ℕ}
    (hT : (p : T) ∈ Ring.jacobson T) (hg : g ∣ (p : T)^k)
    (he : (p : T)^(k+1) ∣ g - g')
    (ha : ∀ i, (p : T)^(k+1) ∣ a i - a' i)
    (h : ∀ i, g ∣ a i) : ∀ i, g' ∣ a' i := by
  intro i
  apply (denominator_associated p hT hg he).symm.dvd.trans
  exact (dvd_iff_dvd_of_dvd_sub
    (hg.trans ((pow_dvd_pow _ (Nat.le_succ k)).trans (ha i)))).mp (h i)

/-- Pointwise equivalence of the two rational-chart tests whenever the
rows are k+1 close in a common target. The target may have zero divisors. -/
theorem perturb_test {A : Type u} [CommRing A] {ι : Type*} {a : ι → S} {g : S}
    {a' : ι → A} {g' : A} {k : ℕ}
    (hk : (p : S)^k ∈ Ideal.span (insert g (Set.range a)))
    (hk' : (p : A)^k ∈ Ideal.span (insert g' (Set.range a')))
    (hT : (p : T) ∈ Ring.jacobson T) (f : S →+* T) (f' : A →+* T)
    (he : (p : T)^(k+1) ∣ f g - f' g')
    (ha : ∀ i, (p : T)^(k+1) ∣ f (a i) - f' (a' i)) :
    (∀ i, f g ∣ f (a i)) ↔ (∀ i, f' g' ∣ f' (a' i)) := by
  refine ⟨fun h => test_forward p hT (denominator_bound p hk f h) he ha h,
    fun h => test_forward p hT (denominator_bound p hk' f' h)
      (dvd_sub_comm.mp he) (fun i => dvd_sub_comm.mp (ha i)) h⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
