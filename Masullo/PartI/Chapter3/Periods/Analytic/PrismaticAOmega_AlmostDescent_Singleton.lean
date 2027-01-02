module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostDescent_Detection
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostTrace_PerfectoidTest
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Almost

/-!
# One-arrow descent without a finiteness condition

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Detect the class of a lifted cocycle after scalar extension for the given arrow.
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


open TauCeti.Almost

/-- Tests only on the arrow and its iterated intersections. -/
@[expose] def faithfulTests (J : BasicSetup K) : Prop :=
  tensorAlmostIso E F B a i ∧
    TauCeti.Almost.Module.FaithfullyFlat
      ((TauCeti.Almost.Module.toAlmost (sectionSetup (R) J (scalarMap F a U))).obj
        (ModuleCat.of (R) S))

theorem cover_exact_of_faithful (J : BasicSetup K) (h : faithfulTests E F B a i J)
    (z y : K) (hz : ¬ IsUnit z) (hy : y ∈ J.ideal) :
    CechKills E (presheafAction a (y * (z * z))) ∧
    ∀ b : (cechComplex E (P)).X 0, (cechComplex E (P)).d 0 1 b = 0 →
      ∃ r : (P).obj (op U), restrictCochain E (P) r =
        cochainMap E (presheafAction a (y * (z * z))) 0 b := by
  refine cover_exact_of_scaled E F B a z z y
    (liftsAfter_singleton E F B a i z (h.1.1 z hz))
    (killsKernel_singleton E F B a i z (h.1.2 z hz)) ?_
  exact exact_of_faithful (R) S _ h.2 _ (sectionSetup_mem (R) J (scalarMap F a U) y hy)


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
