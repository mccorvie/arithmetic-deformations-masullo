module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Singleton
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Almost

/-!
# A single covering arrow

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. For a singleton family one component of the Čech complex suffices to check the two almost conditions.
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

variable {K : Type} [CommRing K]
  (a : (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} K)) ⟶ F)
  [Subsingleton E.I₀] (i : E.I₀)

local notation "tuple" => fun n : ℕ => fun _ : Fin (n+1) => i

/-- A comparison lifting up to one scalar in each degree gives
a lift of the entire cochain up to the same scalar. -/
theorem liftsAfter_singleton (t : K)
    (h : ∀ (n : ℕ) (z : F.obj (op (meetAt E ((tuple) n)).left)),
      ∃ x : (A) (n+1), factorMap E F B ((tuple) n) x =
        (a.app (op (meetAt E ((tuple) n)).left)).hom (ULift.up t) * z) :
    liftsAfter E F B a t := by
  intro n z
  let k := (tuple) n
  obtain ⟨x,hx⟩ := h n (Pi.π (cochainFactor E (P) n) k z)
  refine ⟨x,?_⟩
  apply cochain_ext
  intro l
  have he : l = k := Subsingleton.elim _ _
  rw [he, comparison_apply, cochainMap_apply]
  exact hx

theorem killsKernel_singleton (t : K)
    (h : ∀ (n : ℕ) (x : (A) (n+1)), factorMap E F B ((tuple) n) x = 0 →
      (a.app (op U)).hom (ULift.up t) • x = 0) : killsKernel E F B a t := by
  intro n x hx
  apply h n x
  have he := comparison_apply E F B n x ((tuple) n)
  rw [hx, cochain_zero_apply] at he
  exact he.symm

/-- The three algebra conditions for a single covering arrow. -/
@[expose] def tensorTests : Prop :=
  (∀ t : K, ¬ IsUnit t → ∀ (n : ℕ) (z : F.obj (op (meetAt E ((tuple) n)).left)),
    ∃ x : (A) (n+1), factorMap E F B ((tuple) n) x =
      (a.app (op (meetAt E ((tuple) n)).left)).hom (ULift.up t) * z) ∧
  (∀ t : K, ¬ IsUnit t → ∀ (n : ℕ) (x : (A) (n+1)),
    factorMap E F B ((tuple) n) x = 0 → (a.app (op U)).hom (ULift.up t) • x = 0) ∧
  ∀ t : K, ¬ IsUnit t → ∃ f : S →ₗ[(R)] (R), f 1 = (a.app (op U)).hom (ULift.up t)

attribute [local instance] memberAlgebra

/-- The tests for the canonical algebra of the one member. -/
@[expose] def singleTests : Prop := tensorTests E F (singletonAlgebra E F i) a i

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
