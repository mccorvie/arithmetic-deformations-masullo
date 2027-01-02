module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreExtension
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreLinear
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreTensor

/-!
# Linear descent from the completed tensor square

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the diagonal
argument, §3. Multiplication by the complementary power of the root converts
the modulus to a power of `p` without changing the vector in the second copy.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Ideal
open scoped TensorProduct

variable {A T : Type} [CommRing A] [CommRing T] {p : ℕ} [hp : Fact p.Prime] {f : A →+* T}

section Reduction

private theorem flat_of_mk (n : ℕ) (hf : (ModP.map n f).FaithfullyFlat)
    {a : A} {b : T} (ha : (n : A) = a) (hb : (n : T) = b)
    (g : A ⧸ span {a} →+* T ⧸ span {b})
    (hg : ∀ x, g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x)) :
    g.FaithfullyFlat := by
  subst a b
  have he : ModP.map n f = g := Ideal.Quotient.ringHom_ext
    (RingHom.ext fun x => (ModP.map_mk n f x).trans (hg x).symm)
  rwa [he] at hf

end Reduction

/-- A cover is faithfully flat at all positive precisions in the quotient
presentation used for linear descent. -/
theorem Cover.reductionMap_faithfullyFlat (hf : Cover p f) (H : ℕ) (hH : 0 < H) :
    (reductionMap p H f).FaithfullyFlat :=
  flat_of_mk (p ^ H) (hf.faithfullyFlat_pow H hH) (Nat.cast_pow p H) (Nat.cast_pow p H)
    (reductionMap p H f) (fun _ => rfl)

variable {I K : Type} [Finite I] [Fintype K]

section Descent

private theorem descend_overlap_mod_pow (hf : Cover p f) (N : ℕ) (hN : 0 < N)
    (V : I → K → T) (b : I → T) (t : K → T)
    (ht : ∀ i, (p : Overlap p f) ^ N ∣
      (∑ k, Overlap.left p f (V i k) * Overlap.right p f (t k)) - Overlap.left p f (b i)) :
    ∃ z : K → A, ∀ i, (p : T) ^ N ∣ (∑ k, V i k * f (z k)) - b i := by
  let _ := Fintype.ofFinite I
  apply descend_tensor_mod_pow p N f (hf.reductionMap_faithfullyFlat N hN) V b t
  obtain ⟨e, hl, hr⟩ := Overlap.quotient_tensor p f N
  dsimp only
  intro i
  have he := congrArg e (Ideal.Quotient.eq.mpr (mem_span_singleton.mpr (ht i)))
  simp only [map_sum, map_mul, hl, hr, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul] at he
  exact he

private theorem root_factor {u : T} (hu : u ^ p = p) (M : ℕ) :
    u ^ (p - 1) * ((p : T) ^ M * u) = (p : T) ^ (M + 1) := by
  rw [mul_left_comm, ← pow_succ, Nat.sub_add_cancel hp.out.pos, hu, pow_succ]

end Descent

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Descent for the finite system
of the diagonal argument. All rows use the same vector in the right copy.
The coefficients and targets in the left copy need not come from the base. -/
theorem descend_overlap_mod_pow_mul_root (hf : Cover p f) {π : A} (hπ : π ^ p = p)
    (M : ℕ) (V : I → K → T) (b : I → T) (t : K → T)
    (ht : ∀ i, (p : Overlap p f) ^ M * Overlap.left p f (f π) ∣
      (∑ k, Overlap.left p f (V i k) * Overlap.right p f (t k)) - Overlap.left p f (b i)) :
    ∃ z : K → A, ∀ i, (p : T) ^ M * f π ∣ (∑ k, V i k * f (z k)) - b i := by
  have hpow : f π ^ p = p := by rw [← map_pow, hπ, map_natCast]
  have hlpow : Overlap.left p f (f π) ^ p = p := by rw [← map_pow, hpow, map_natCast]
  let d := f π ^ (p - 1)
  have hreg : IsRegular (f π) := by
    rw [← IsRegular.pow_iff hp.out.pos, hpow, isRegular_iff_mem_nonZeroDivisors]
    exact hf.regular
  obtain ⟨z, hz⟩ := descend_overlap_mod_pow hf (M + 1) (Nat.succ_pos M)
    (fun i k => d * V i k) (fun i => d * b i) t (fun i => by
      rw [← root_factor hlpow]
      simp only [d, map_mul, map_pow, mul_assoc, ← Finset.mul_sum, ← mul_sub]
      exact mul_dvd_mul_left _ (ht i))
  refine ⟨z, fun i => (hreg.pow (p - 1)).left.dvd_cancel_left.mp ?_⟩
  rw [root_factor hpow, mul_sub, Finset.mul_sum]
  simpa only [d, mul_assoc] using hz i

end Masullo.Foundations.PrismaticSite.AOmega.Andre
