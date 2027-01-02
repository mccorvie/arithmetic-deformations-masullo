module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.TensorProduct.Basic
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Separate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.Etale.Splitting

/-!
# Power generators in the fibres of a finite étale algebra
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct

universe u
variable {R B k Ω : Type*} [CommRing R] [CommRing B] [Algebra R B]
variable [Field k] [Field Ω] [Algebra k Ω]

private theorem span_powers {C : Type*} [CommRing C] [Algebra k C] [Module.Finite k C]
    {n : ℕ} (h : n = Module.finrank k C)
    (f : Fin n → C →ₐ[k] Ω) (x : C) (hx : Function.Injective fun i => f i x) :
    Submodule.span k (Set.range fun i : Fin n => x ^ i.val) = ⊤ := by
  apply LinearIndependent.span_eq_top_of_card_eq_finrank' _ ((Fintype.card_fin n).trans h)
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have hz : (fun l => algebraMap k Ω (c l)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hx
    intro j
    simpa only [map_sum, map_mul, AlgHom.commutes, map_pow, Algebra.smul_def, map_zero] using
      congrArg (f j) hc
  exact (algebraMap k Ω).injective ((congrFun hz i).trans (map_zero _).symm)

variable [Algebra R k] [Algebra R Ω] [IsScalarTower R k Ω]

/-- The powers of a single element of B span the fibre over k. It suffices
that R have infinite image in a separably closed extension of k. -/
theorem span_fibre (B : Type*) [CommRing B] [Algebra R B] [Algebra.Etale R B]
    [Module.Finite R B] (k : Type*) [Field k] [Algebra R k] [Algebra k Ω]
    [IsScalarTower R k Ω] [IsSepClosed Ω] (hR : (Set.range (algebraMap R Ω)).Infinite) :
    ∃ b : B, Submodule.span k (Set.range fun i : Fin (Module.finrank k (k ⊗[R] B)) =>
      (1 : k) ⊗ₜ[R] (b ^ i.val)) = ⊤ := by
  classical
  let Y := (k ⊗[R] B) →ₐ[k] Ω
  let n := Module.finrank k (k ⊗[R] B)
  let := Fintype.ofFinite Y
  have h : Fintype.card Y = n := (Nat.card_eq_fintype_card.symm).trans
    (TauCeti.Algebra.Etale.card_algHom_eq_finrank k (k ⊗[R] B) Ω)
  let f : Fin n ≃ Y := (Fintype.equivFinOfCardEq h).symm
  let e := (AlgHom.liftEquiv R k B Ω).symm
  obtain ⟨b, hb⟩ := separate_homs (fun i => e (f i)) (e.injective.comp f.injective) hR
  refine ⟨b, ?_⟩
  have H := span_powers rfl f ((1 : k) ⊗ₜ[R] b) hb
  simpa only [Algebra.TensorProduct.tmul_pow, one_pow] using H

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
