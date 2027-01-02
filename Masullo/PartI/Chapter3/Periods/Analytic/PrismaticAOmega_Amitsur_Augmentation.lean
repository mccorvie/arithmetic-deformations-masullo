module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Alternating
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Faces

/-!
# The augmented Amitsur comparison

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. The comparison in each degree sends a tensor to the product of the pulled-back sections, and it commutes with the actual differential and augmentation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

variable {D : Type 1} [Category.{0} D] {U : D} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

open PiTensorProduct
open scoped TensorProduct

variable (F : Dᵒᵖ ⥤ CommRingCat.{1}) {S : Type 1} [CommRing S] [Algebra (F.obj (op U)) S]

local notation "R" => F.obj (op U)
local notation "P" => additivePresheaf F
local notation "A" => fun n : ℕ => ⨂[R] _ : Fin n, S

variable (B : CoverAlgebra E F S)

/-- Tensor comparison in Čech degree n. -/
@[expose] def comparison (n : ℕ) : (A) (n+1) →+ (cechComplex E (P)).X n :=
  (productAddEquiv (cochainFactor E (P) n)).symm.toAddMonoidHom.comp
    (AddMonoidHom.pi (fun k => factorMap E F B k))

theorem comparison_apply (n : ℕ) (x : (A) (n+1)) (k : Fin (n+1) → E.I₀) :
    Pi.π (cochainFactor E (P) n) k (comparison E F B n x) = factorMap E F B k x :=
  congrFun ((productAddEquiv (cochainFactor E (P) n)).apply_symm_apply
    (fun k => factorMap E F B k x)) k

theorem comparison_boundary (n : ℕ) (x : (A) (n+1)) :
    comparison E F B (n+1) (boundary (R) S (n+1) x) =
      (cechComplex E (P)).d n (n+1) (comparison E F B n x) := by
  apply cochain_ext
  intro k
  rw [comparison_apply, differential_apply, factorMap_boundary]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comparison_apply]
  rfl

theorem comparison_aug (x : (A) 0) :
    comparison E F B 0 (boundary (R) S 0 x) =
      restrictCochain E (P) (baseEval (R) S x) := by
  apply cochain_ext
  intro k
  rw [comparison_apply]
  unfold restrictCochain
  erw [familyToCochain_π]
  have he := F.map_comp (E.f (k 0)).op (projection E k 0).op
  rw [← op_comp, projection_w] at he
  have hx := evaluate_aug (F.map (meetAt E k).hom.op).hom
    (projected E F B k) (projected_scalar E F B k) x
  exact hx.trans (ConcreteCategory.congr_hom he (baseEval (R) S x))

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
