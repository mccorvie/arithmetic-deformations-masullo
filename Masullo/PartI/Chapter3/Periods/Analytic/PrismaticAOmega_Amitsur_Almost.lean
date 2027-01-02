module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Comparison

/-!
# From almost tensor identities to Čech boundaries

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Use one factor to lift the cocycle, one to kill the differential of the lift and one for the contraction.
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

/-- A scaled cocycle comes from an actual Amitsur boundary. -/
theorem comparison_exact_of_scaled (u v w : K)
    (hu : liftsAfter E F B a u) (hv : killsKernel E F B a v)
    (hw : ∀ (n : ℕ) (x : (A) (n+1)), boundary (R) S (n+1) x = 0 →
      ∃ y : (A) n, boundary (R) S n y = (a.app (op U)).hom (ULift.up w) • x)
    (n : ℕ) (z : (cechComplex E (P)).X n) (hz : (cechComplex E (P)).d n (n+1) z = 0) :
    ∃ y : (A) n, comparison E F B n (boundary (R) S n y) =
      cochainMap E (presheafAction a (w * (v * u))) n z := by
  obtain ⟨x,hx⟩ := hu n z
  have hc : comparison E F B (n+1) (boundary (R) S (n+1) x) = 0 := by
    rw [comparison_boundary, hx, cochainMap_d, hz, map_zero]
  have hd : boundary (R) S (n+1) ((a.app (op U)).hom (ULift.up v) • x) = 0 := by
    rw [map_smul]
    exact hv (n+1) _ hc
  obtain ⟨y,hy⟩ := hw n _ hd
  refine ⟨y,?_⟩
  rw [hy, comparison_scalar, comparison_scalar, hx, presheafAction_mul,
    presheafAction_mul, cochainMap_comp, cochainMap_comp]

theorem cover_exact_of_scaled (u v w : K)
    (hu : liftsAfter E F B a u) (hv : killsKernel E F B a v)
    (hw : ∀ (n : ℕ) (x : (A) (n+1)), boundary (R) S (n+1) x = 0 →
      ∃ y : (A) n, boundary (R) S n y = (a.app (op U)).hom (ULift.up w) • x) :
    CechKills E (presheafAction a (w * (v * u))) ∧
    ∀ z : (cechComplex E (P)).X 0, (cechComplex E (P)).d 0 1 z = 0 →
      ∃ r : (P).obj (op U), restrictCochain E (P) r =
        cochainMap E (presheafAction a (w * (v * u))) 0 z := by
  constructor
  · intro n z hz
    obtain ⟨y,hy⟩ := comparison_exact_of_scaled E F B a u v w hu hv hw (n+1) z hz
    exact ⟨comparison E F B n y,(comparison_boundary E F B n y).symm.trans hy⟩
  · intro z hz
    obtain ⟨y,hy⟩ := comparison_exact_of_scaled E F B a u v w hu hv hw 0 z hz
    exact ⟨baseEval (R) S y,(comparison_aug E F B y).symm.trans hy⟩

theorem cover_exact (u v w : K)
    (hu : liftsAfter E F B a u) (hv : killsKernel E F B a v)
    (hw : ∃ f : S →ₗ[(R)] (R), f 1 = (a.app (op U)).hom (ULift.up w)) :
    CechKills E (presheafAction a (w * (v * u))) ∧
    ∀ z : (cechComplex E (P)).X 0, (cechComplex E (P)).d 0 1 z = 0 →
      ∃ r : (P).obj (op U), restrictCochain E (P) r =
        cochainMap E (presheafAction a (w * (v * u))) 0 z := by
  apply cover_exact_of_scaled E F B a u v w hu hv
  obtain ⟨f,hf⟩ := hw
  intro n x hx
  rw [← hf]
  exact scaled_exact f n x hx

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
