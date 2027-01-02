module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Evaluation

/-!
# The chosen intersections of the covering family

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Use the very same over-category products as in the Čech complex of a pre-zero hypercover.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

variable {D : Type 1} [Category.{0} D] {U : D} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

/-- The intersection with the indicated ordered tuple of indices. -/
@[expose] def meetAt {n : ℕ} (k : Fin (n+1) → E.I₀) : Over U :=
  ∏ᶜ fun j => Over.mk (E.f (k j))

@[expose] def projection {n : ℕ} (k : Fin (n+1) → E.I₀) (j : Fin (n+1)) :
    (meetAt E k).left ⟶ E.X (k j) :=
  (Pi.π (fun j => Over.mk (E.f (k j))) j).left

theorem projection_w {n : ℕ} (k : Fin (n+1) → E.I₀) (j : Fin (n+1)) :
    projection E k j ≫ E.f (k j) = (meetAt E k).hom :=
  Over.w (Pi.π (fun j => Over.mk (E.f (k j))) j)

/-- Delete one index. -/
@[expose] def omitFace {n : ℕ} (k : Fin (n+2) → E.I₀) (i : Fin (n+2)) :
    (meetAt E k).left ⟶ (meetAt E (k ∘ i.succAbove)).left :=
  (Pi.lift (fun j => Pi.π (fun b => Over.mk (E.f (k b))) (i.succAbove j))).left

theorem omitFace_proj {n : ℕ} (k : Fin (n+2) → E.I₀) (i : Fin (n+2)) (j : Fin (n+1)) :
    omitFace E k i ≫ projection E (k ∘ i.succAbove) j = projection E k (i.succAbove j) := by
  unfold omitFace projection
  exact congrArg (fun t => Over.Hom.left t)
    (Pi.lift_comp_π (fun u => Pi.π (fun b => Over.mk (E.f (k b))) (i.succAbove u)) j)

theorem omitFace_over {n : ℕ} (k : Fin (n+2) → E.I₀) (i : Fin (n+2)) :
    omitFace E k i ≫ (meetAt E (k ∘ i.succAbove)).hom = (meetAt E k).hom := by
  rw [← projection_w E (k ∘ i.succAbove) 0, ← Category.assoc, omitFace_proj]
  exact projection_w E k _

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
