module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Assemble

/-!
# The derived comparison is invertible

Paper: Complete I.3.5.3.1, pp. 102–103. The ordinary product adjunction has exact left adjoint.
Finite products also preserve quasi-isomorphisms.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

variable {C : Type} [SmallCategory C] (P : Cᵒᵖ ⥤ Type)

variable (R : Type) [CommRing R]

local notation "I" => P.Elementsᵒᵖ
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "B" => push P (D := (ModuleCat R : Type 2))
local notation "V" => Restriction.along R (projection P)
local notation "T(" J ")" => Restriction.total R J

attribute [local instance] additive limits
open Restriction

theorem compare_resolved (K : CochainComplex (I ⥤ N) ℤ) [K.IsKInjective] :
    IsIso (compare P R K) := by
  have := gather_injective P R K
  have := unit_inv R ((gatherDegrees P R).obj K)
  have := unit_inv R K
  have := compareOrdinary_inv P R K
  rw [← isIso_comp_left_iff (unit R ((gatherDegrees P R).obj K)), unit_compare]
  infer_instance

theorem compare_inv (hf : ∀ i, Finite (P.obj (op i))) (K : CochainComplex (I ⥤ N) ℤ) :
    IsIso (compare P R K) := by
  obtain ⟨E, f, h, hi⟩ := Stacks.Cohomology.Localization.enoughKInjectives K
  have := gather_quasi P R hf f
  have := total_inv R ((gatherDegrees P R).map f)
  have := total_inv R f
  have := compare_resolved P R E
  rw [← isIso_comp_right_iff _ ((T(I)).map f), ← compare_natural]
  infer_instance

end Labelled

end Masullo.Complete.EInfinity.CechLimit
