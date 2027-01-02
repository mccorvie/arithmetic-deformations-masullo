module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The generic isomorphism from a change of monic models
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct
open Polynomial AdjoinRoot

universe u
variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]

/-- First pass across the square A → R, V → U on polynomial coefficients,
then extend the specified integral comparison over V to U. -/
theorem generic_square (R U : Type u) [CommRing R] [CommRing U]
    [Algebra A R] [Algebra A U] [Algebra V U] [Algebra R U]
    [IsScalarTower A V U] [IsScalarTower A R U]
    {P : V[X]} {Q : A[X]}
    (e : AdjoinRoot (Q.map (algebraMap A V)) ≃ₐ[V] AdjoinRoot P) :
    Nonempty (U ⊗[R] AdjoinRoot (Q.map (algebraMap A R)) ≃ₐ[U]
      AdjoinRoot (P.map (algebraMap V U))) := by
  let g : U ⊗[V] AdjoinRoot (Q.map (algebraMap A V)) ≃ₐ[U] U ⊗[V] AdjoinRoot P :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) e
  have l := algebraTensorAlgEquiv U (Q.map (algebraMap A R))
  have r := (algebraTensorAlgEquiv U (Q.map (algebraMap A V))).symm.trans
    (g.trans (algebraTensorAlgEquiv U P))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq A R U] at l
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq A V U] at r
  exact ⟨l.trans r⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
