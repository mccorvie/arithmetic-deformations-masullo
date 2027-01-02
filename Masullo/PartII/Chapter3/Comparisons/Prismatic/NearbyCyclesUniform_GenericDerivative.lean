module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Clearing the generic derivative in the finite monogenic model
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct
open Polynomial AdjoinRoot

universe u
variable {V : Type u} [CommRing V] (p : ℕ) (U : Type u) [CommRing U] [Algebra V U]
variable [IsLocalization.Away (p : V) U]

/-- Étaleness after inverting p supplies a derivative bound in V[X]/P.
There is no need to choose a discriminant or to assume V reduced. -/
theorem generic_derivative (P : V[X])
    [Algebra.Etale U (AdjoinRoot (P.map (algebraMap V U)))] :
    ∃ k : ℕ, aeval (root P) P.derivative ∣ (p : AdjoinRoot P)^k := by
  let D := AdjoinRoot P
  let : Algebra D (U ⊗[V] D) := Algebra.TensorProduct.rightAlgebra
  have hloc : IsLocalization.Away (algebraMap V D p) (U ⊗[V] D) := inferInstance
  rw [map_natCast] at hloc
  rw [aeval_eq, ← IsLocalization.Away.algebraMap_isUnit_iff (S := U ⊗[V] D)]
  change IsUnit ((1 : U) ⊗ₜ[V] (mk P P.derivative))
  let e := algebraTensorAlgEquiv U P
  apply (isUnit_map_iff e _).mp
  rw [algebraTensorAlgEquiv_one_tmul_mk, ← derivative_map]
  exact (P.map (algebraMap V U)).isUnit_mk_derivative_of_formallyUnramified_adjoinRoot

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
