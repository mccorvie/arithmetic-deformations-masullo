module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.QPD
public import TauCeti.RingTheory.Regular.Pair
import StacksFrontier.Examples.Completion.CompleteModuleCategory

/-!
# Regular period targets under retraction

Paper: Complete I.3.5.3.1–2, pp. 102–104. The (p,ξ)-adic condition, ideal closedness and the two regularity assertions descend along a split pair of ring maps.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open Masullo.ADII Masullo.ADII.Scholze
open scoped Classical

open RingTheory.Sequence PeriodEnvelope

variable {A D : Type} [CommRing A] [CommRing D]
    (i : A →+* D) (r : D →+* A)

theorem complete_of_split (h : Function.LeftInverse r i) (I : Ideal A)
    (hc : IsAdicComplete (I.map i) D) : IsAdicComplete I A := by
  letI : Algebra A D := i.toAlgebra
  let g : D →ₗ[A] A :=
    { r.toAddMonoidHom with
      map_smul' := fun a x => show r (i a * x) = a * r x by rw [map_mul, h a] }
  have he : g.comp (Algebra.linearMap A D) = LinearMap.id := LinearMap.ext h
  exact Stacks.Examples.isAdicComplete_of_retraction _ _ he
    (by rw [← IsAdicComplete.map_algebraMap_iff (S := D)]
        exact hc)

theorem closed_comap (I : Ideal A) (J : Ideal D)
    (hc : close (I.map i) J = J) : close I (J.comap i) = J.comap i := by
  refine le_antisymm (fun x hx => ?_) (le_close _ _)
  rw [Ideal.mem_comap, ← hc, close, Ideal.mem_iInf]
  intro n
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hx n)
  rw [map_add, ← Ideal.map_pow]
  exact Submodule.add_mem_sup hy (Ideal.mem_map_of_mem i hz)

theorem regular_pair_of_split (h : Function.LeftInverse r i) (a b : A)
    (hr : IsWeaklyRegular D [i a, i b]) : IsWeaklyRegular A [a, b] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top] at hr ⊢
  constructor
  · intro x y e
    exact h.injective (hr.1 (by
      change i a * i x = i a * i y
      rw [← map_mul, ← map_mul]
      exact congrArg i e))
  · intro x hx
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (hr.2 (i x) (by
      change i b * i x ∈ Ideal.span {i a}
      rw [← map_mul]
      exact Ideal.mem_span_singleton.mpr (map_dvd i (Ideal.mem_span_singleton.mp hx))))
    refine Ideal.mem_span_singleton.mpr ⟨r z, ?_⟩
    change i x = i a * z at hz
    simpa only [map_mul, h _] using congrArg r hz

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
