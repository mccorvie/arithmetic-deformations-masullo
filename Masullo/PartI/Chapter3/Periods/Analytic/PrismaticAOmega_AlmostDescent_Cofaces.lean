module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostDescent_Extract
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Cofaces under extraction

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Separate the zeroth coface before cancelling the remaining terms.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct TensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

theorem extract_front (n : ℕ) (x : (PowT) n) :
    extract R S n (insertUnit R S n 0 x) = 1 ⊗ₜ[R] x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul, map_smul, insertUnit_pure, Fin.insertNth_zero',
      extract_pure, Fin.cons_zero, Fin.tail_cons, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, tmul_add]

theorem extract_other (n : ℕ) (i : Fin (n+1)) (x : (PowT) (n+1)) :
    extract R S (n+1) (insertUnit R S (n+1) i.succ x) =
      (insertUnit R S n i).lTensor S (extract R S n x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    obtain ⟨a,v,rfl⟩ := Fin.exists_cons m
    rw [map_smul, map_smul, insertUnit_pure, Fin.insertNth_succ_cons,
      extract_pure, Fin.cons_zero, Fin.tail_cons, map_smul, map_smul, extract_pure,
      Fin.cons_zero, Fin.tail_cons, LinearMap.lTensor_tmul, insertUnit_pure]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
