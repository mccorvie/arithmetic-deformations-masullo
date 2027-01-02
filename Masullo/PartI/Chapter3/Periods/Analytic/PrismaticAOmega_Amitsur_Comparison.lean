module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Augmentation

/-!
# The scalar action on the comparison

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. The comparison carries multiplication from the base to the chosen presheaf action on cochains.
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


theorem comparison_scalar (n : ℕ) (x : (A) (n+1)) (t : K) :
    comparison E F B n ((a.app (op U)).hom (ULift.up t) • x) =
      cochainMap E (presheafAction a t) n (comparison E F B n x) := by
  apply cochain_ext
  intro k
  rw [comparison_apply, cochainMap_apply, comparison_apply, factorMap_scalar]
  have h := a.naturality (meetAt E k).hom.op
  erw [Functor.const_obj_map, Category.id_comp] at h
  exact congrArg (fun z : F.obj (op (meetAt E k).left) => z * factorMap E F B k x)
    (ConcreteCategory.congr_hom h.symm (ULift.up t))

/-- The cokernel of the comparison in each degree is killed by t. -/
@[expose] def liftsAfter (t : K) : Prop :=
  ∀ (n : ℕ) (z : (cechComplex E (P)).X n), ∃ x : (A) (n+1),
    comparison E F B n x = cochainMap E (presheafAction a t) n z

/-- The kernel of the comparison in each degree is killed by t. -/
@[expose] def killsKernel (t : K) : Prop :=
  ∀ (n : ℕ) (x : (A) (n+1)), comparison E F B n x = 0 → (a.app (op U)).hom (ULift.up t) • x = 0

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
