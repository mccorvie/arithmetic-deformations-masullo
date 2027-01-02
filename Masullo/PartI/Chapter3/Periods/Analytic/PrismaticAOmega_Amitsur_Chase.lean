module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Evaluation

/-!
# Compatibility with omission of a projection

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Insertion of a unit agrees with pullback to a higher fibre product, also at the augmented degree.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

variable {R S} {T T' : Type*} [CommRing T] [CommRing T']

theorem evaluate_insert {n : ℕ} (i : Fin (n+1))
    (a : R →+* T) (b : Fin n → S →+* T)
    (h : ∀ j r, b j (algebraMap R S r) = a r)
    (a' : R →+* T') (b' : Fin (n+1) → S →+* T')
    (h' : ∀ j r, b' j (algebraMap R S r) = a' r)
    (u : T →+* T') (ha : ∀ r, a' r = u (a r))
    (hb : ∀ j y, b' (i.succAbove j) y = u (b j y)) (x : (PowT) n) :
    evaluate a' b' h' (insertUnit R S n i x) = u (evaluate a b h x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul, evaluate_scalar, evaluate_scalar, map_mul, ha, insertUnit_pure,
      evaluate_pure, evaluate_pure, Fin.prod_univ_succAbove _ i,
      Fin.insertNth_apply_same, map_one, one_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.insertNth_apply_succAbove, hb]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Evaluation of an empty product, in the base ring. -/
@[expose] def baseEval (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] :
    (⨂[R] _ : Fin 0, S) →+ R :=
  evaluate (RingHom.id R) (fun i : Fin 0 => (Fin.elim0 i : S →+* R)) (fun i => Fin.elim0 i)

theorem evaluate_aug (a : R →+* T) (b : Fin 1 → S →+* T)
    (h : ∀ j r, b j (algebraMap R S r) = a r) (x : (PowT) 0) :
    evaluate a b h (boundary R S 0 x) = a (baseEval R S x) := by
  rw [boundary_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  exact evaluate_insert 0 _ _ _ a b h a (fun _ => rfl) (fun j => Fin.elim0 j) x

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
