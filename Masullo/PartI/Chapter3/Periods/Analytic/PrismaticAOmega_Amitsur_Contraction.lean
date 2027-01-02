module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Insertion

/-!
# Contraction and coface identities

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. The front face contributes the chosen scalar. Every other coface commutes with contraction with its index shifted down by one.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

variable {R S}

theorem contract_front (f : S →ₗ[R] R) (n : ℕ) (x : (PowT) n) :
    contract f n (insertUnit R S n 0 x) = f 1 • x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul, map_smul, insertUnit_pure, Fin.insertNth_zero',
      contract_pure, Fin.cons_zero, Fin.tail_cons, smul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

theorem contract_other (f : S →ₗ[R] R) (n : ℕ) (i : Fin (n+1)) (x : (PowT) (n+1)) :
    contract f (n+1) (insertUnit R S (n+1) i.succ x) =
      insertUnit R S n i (contract f n x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    obtain ⟨a,v,rfl⟩ := Fin.exists_cons m
    rw [map_smul, map_smul, insertUnit_pure, Fin.insertNth_succ_cons,
      contract_pure, Fin.cons_zero, Fin.tail_cons, map_smul, map_smul, contract_pure,
      Fin.cons_zero, Fin.tail_cons, map_smul, insertUnit_pure]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
