module

import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostDescent_Homotopy

/-!
# Killing a class after tensoring

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. A primitive after scalar extension kills every tensor with the obstruction class.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct TensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type u) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem quotient_tmul (f : M →ₗ[R] N) (x : N) (y : S ⊗[R] M)
    (h : (1 : S) ⊗ₜ[R] x = f.lTensor S y) (s : S) :
    s ⊗ₜ[R] ((LinearMap.range f).mkQ x) = 0 := by
  let q := (LinearMap.range f).mkQ
  have he : q.comp f = 0 := by
    ext m
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m,rfl⟩
  have hy : (q.lTensor S) (f.lTensor S y) = 0 := by
    rw [← LinearMap.lTensor_comp_apply, he, LinearMap.lTensor_zero, LinearMap.zero_apply]
  rw [← h, LinearMap.lTensor_tmul] at hy
  have hz := congrArg ((LinearMap.mul R S s).rTensor (N ⧸ LinearMap.range f)) hy
  rw [LinearMap.rTensor_tmul, LinearMap.mul_apply', mul_one, map_zero] at hz
  exact hz


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
