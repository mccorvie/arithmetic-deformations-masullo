module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Faithfully flat descent at finite precision

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the reconstruction
of the Frobenius argument (Direct, §§2, 6–7). We test image membership in a cokernel. The rows of
the system may take values in the larger ring viewed as a module on the base.
-/

public section

open TensorProduct Ideal

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

section Linear

variable {U V : Type} [CommRing U] [CommRing V] [Algebra U V] [Module.FaithfullyFlat U V]

/-- Faithfully flat base change detects whether a vector belongs to a linear image. -/
theorem mem_range_of_baseChange {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module U M] [Module U N] (f : M →ₗ[U] N) {y : N}
    (hy : (1 : V) ⊗ₜ[U] y ∈ LinearMap.range (f.baseChange V)) :
    y ∈ LinearMap.range f := by
  obtain ⟨x, hx⟩ := hy
  apply (Submodule.Quotient.mk_eq_zero f.range).mp
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := U) (B := V) (N ⧸ f.range)
  rw [map_zero]
  change (1 : V) ⊗ₜ[U] f.range.mkQ y = 0
  rw [← LinearMap.baseChange_tmul, ← hx, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, LinearMap.range_mkQ_comp, LinearMap.baseChange_zero,
    LinearMap.zero_apply]

private theorem descend_rows {ι κ E : Type} [Fintype ι] [Fintype κ]
    [AddCommGroup E] [Module U E] (v : ι → κ → E) (b : ι → E) (z : κ → V)
    (hz : ∀ i, ∑ j, z j ⊗ₜ[U] v i j = (1 : V) ⊗ₜ[U] b i) :
    ∃ a : κ → U, ∀ i, ∑ j, a j • v i j = b i := by
  classical
  let f : (κ → U) →ₗ[U] (ι → E) := LinearMap.lsum U (fun _ : κ => U) U
    (fun j => LinearMap.toSpanSingleton U (ι → E) (fun i => v i j))
  have hf (j : κ) : f (Pi.single j 1) = fun i => v i j := by
    unfold f
    rw [LinearMap.lsum_piSingle, LinearMap.toSpanSingleton_apply_one]
  have hb : (1 : V) ⊗ₜ[U] b ∈ LinearMap.range (f.baseChange V) := by
    refine ⟨∑ j, z j ⊗ₜ[U] (Pi.single j (1 : U) : κ → U), ?_⟩
    apply (TensorProduct.piRight U V V (fun _ : ι => E)).injective
    simp only [map_sum, LinearMap.baseChange_tmul, hf, piRight_apply, piRightHom_tmul]
    funext i
    rw [Finset.sum_apply]
    exact hz i
  obtain ⟨a, ha⟩ := mem_range_of_baseChange f hb
  refine ⟨a, fun i => ?_⟩
  simpa only [f, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, Finset.sum_apply, Pi.smul_apply]
    using congrFun ha i

end Linear

section Reduction

variable {A T ι κ : Type} [CommRing A] [CommRing T] [Fintype ι] [Fintype κ]

/-- The map induced by a ring homomorphism modulo a power of a natural number. -/
@[expose] def reductionMap (p N : ℕ) (h : A →+* T) :
    (A ⧸ span {(p : A) ^ N}) →+* (T ⧸ span {(p : T) ^ N}) :=
  Ideal.quotientMap _ h (by
    rw [span_singleton_le_iff_mem, mem_comap, map_pow, map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _))

private theorem descend_tensor {U W : Type} [CommRing U] [CommRing W]
    (g : U →+* W) (hg : g.FaithfullyFlat) (v : ι → κ → W) (b : ι → W) (z : κ → W)
    (hz : letI _coverAlgebra := g.toAlgebra
          ∀ i, ∑ j, v i j ⊗ₜ[U] z j = b i ⊗ₜ[U] (1 : W)) :
    ∃ a : κ → U, ∀ i, ∑ j, v i j * g (a j) = b i := by
  let coverAlgebra := g.toAlgebra
  let coverFlat : Module.FaithfullyFlat U W := hg
  have he (i : ι) := congrArg (TensorProduct.comm U W W) (hz i)
  simp only [map_sum, comm_tmul] at he
  obtain ⟨a, ha⟩ := descend_rows v b z he
  refine ⟨a, fun i => ?_⟩
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm] using ha i

private theorem descend_ordinary {U W : Type} [CommRing U] [CommRing W]
    (g : U →+* W) (hg : g.FaithfullyFlat) (v : ι → κ → U) (b : ι → U) (z : κ → W)
    (hz : ∀ i, ∑ j, g (v i j) * z j = g (b i)) :
    ∃ a : κ → U, ∀ i, ∑ j, v i j * a j = b i := by
  let coverAlgebra := g.toAlgebra
  let coverFlat : Module.FaithfullyFlat U W := hg
  have he (i : ι) : ∑ j, z j ⊗ₜ[U] v i j = (1 : W) ⊗ₜ[U] b i := by
    apply (TensorProduct.rid U W).injective
    simpa only [map_sum, rid_tmul, Algebra.smul_def, mul_one,
      RingHom.algebraMap_toAlgebra] using hz i
  obtain ⟨a, ha⟩ := descend_rows v b z he
  exact ⟨a, fun i => by simpa only [smul_eq_mul, mul_comm] using ha i⟩

/-- Descent for the two copies of the cover in §6. All coefficients and targets
live in the first copy, and the common solution lives in the second copy. -/
theorem descend_tensor_mod_pow (p N : ℕ) (h : A →+* T)
    (hf : (reductionMap p N h).FaithfullyFlat) (V : ι → κ → T) (b : ι → T) (z : κ → T)
    (hz : letI _coverAlgebra := (reductionMap p N h).toAlgebra
          let m := Ideal.Quotient.mk (span {(p : T) ^ N})
          ∀ i, ∑ j, m (V i j) ⊗ₜ[A ⧸ span {(p : A) ^ N}] m (z j) =
            m (b i) ⊗ₜ[A ⧸ span {(p : A) ^ N}] (1 : T ⧸ span {(p : T) ^ N})) :
    ∃ a : κ → A, ∀ i, (p : T) ^ N ∣ (∑ j, V i j * h (a j)) - b i := by
  let m := Ideal.Quotient.mk (span {(p : T) ^ N})
  obtain ⟨c, hc⟩ := descend_tensor (reductionMap p N h) hf
    (fun i j => m (V i j)) (fun i => m (b i)) (fun j => m (z j)) hz
  choose a ha using fun j => Ideal.Quotient.mk_surjective (c j)
  refine ⟨a, fun i => mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  simp only [map_sum, map_mul]
  simpa only [← ha, reductionMap, Ideal.quotientMap_mk, m] using hc i

/-- Descent of a simultaneous solution over the base modulo the same power of
`p`, as used for idempotents in §2 and for cleared coordinates in §7. -/
theorem descend_linear_mod_pow (p N : ℕ) (h : A →+* T)
    (hf : (reductionMap p N h).FaithfullyFlat) (V : ι → κ → A) (b : ι → A) (z : κ → T)
    (hz : ∀ i, (p : T) ^ N ∣ (∑ j, h (V i j) * z j) - h (b i)) :
    ∃ a : κ → A, ∀ i, (p : A) ^ N ∣ (∑ j, V i j * a j) - b i := by
  let m := Ideal.Quotient.mk (span {(p : A) ^ N})
  let n := Ideal.Quotient.mk (span {(p : T) ^ N})
  have he (i : ι) : n (∑ j, h (V i j) * z j) = n (h (b i)) :=
    Ideal.Quotient.eq.mpr (mem_span_singleton.mpr (hz i))
  obtain ⟨c, hc⟩ := descend_ordinary (reductionMap p N h) hf
    (fun i j => m (V i j)) (fun i => m (b i)) (fun j => n (z j))
    (fun i => by
      simpa only [map_sum, map_mul, m, n, reductionMap, Ideal.quotientMap_mk] using he i)
  choose a ha using fun j => Ideal.Quotient.mk_surjective (c j)
  refine ⟨a, fun i => mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  simpa only [map_sum, map_mul, ← ha, m] using hc i

end Reduction

end Masullo.Foundations.PrismaticSite.AOmega.Andre
