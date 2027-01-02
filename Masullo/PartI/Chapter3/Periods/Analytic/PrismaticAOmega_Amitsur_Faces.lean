module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Factors

/-!
# Face maps on the tensor comparison

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Projection identities in the slice category imply the exact compatibility for each index before taking alternating sums.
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

theorem projected_omit {n : ℕ} (k : Fin (n+2) → E.I₀) (i : Fin (n+2))
    (j : Fin (n+1)) (y : S) :
    projected E F B k (i.succAbove j) y =
      (F.map (omitFace E k i).op).hom (projected E F B (k ∘ i.succAbove) j y) := by
  have h := F.map_comp (projection E (k ∘ i.succAbove) j).op (omitFace E k i).op
  rw [← op_comp, omitFace_proj] at h
  exact ConcreteCategory.congr_hom h (B.atIndex (k (i.succAbove j)) y)

theorem factorMap_insert {n : ℕ} (k : Fin (n+2) → E.I₀) (i : Fin (n+2)) (x : (A) (n+1)) :
    factorMap E F B k (insertUnit (R) S (n+1) i x) =
      (F.map (omitFace E k i).op).hom (factorMap E F B (k ∘ i.succAbove) x) := by
  refine evaluate_insert i _ _ _ _ _ _ _ ?_ (projected_omit E F B k i) x
  intro r
  have h := F.map_comp (meetAt E (k ∘ i.succAbove)).hom.op (omitFace E k i).op
  rw [← op_comp, omitFace_over] at h
  exact ConcreteCategory.congr_hom h r

theorem factorMap_boundary (n : ℕ) (k : Fin (n+2) → E.I₀) (x : (A) (n+1)) :
    factorMap E F B k (boundary (R) S (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
        (F.map (omitFace E k i).op).hom (factorMap E F B (k ∘ i.succAbove) x) := by
  rw [boundary_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, factorMap_insert]

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
