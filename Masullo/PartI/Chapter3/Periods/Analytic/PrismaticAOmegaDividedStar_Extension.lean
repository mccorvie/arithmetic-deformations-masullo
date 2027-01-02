module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodChange
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Linear

/-!
# Integral factors after completed period change

Paper: Complete I.3.5.3.1, pp. 102–103. Check a scalar factor on the original complete module by mapping to the quotient. The factor persists on the full extension of scalars.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII Masullo.ADII.Affine ToricPresentation MvPolynomial

open CategoryTheory ModuleCat PeriodChange
local notation "S" => Polynomial ℤ
local notation "I" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion I S

variable {B : Type} [CommRing B] (β : Sh →+* B)
  {M : ModuleCat.{0} S} {Y : ModuleCat.{0} B}

/-- Original elements suffice even with a nonunit scalar. -/
theorem factors_of_elements (hm : Function.Surjective (AdicCompletion.of I M)) (d : B)
    (f : (extendScalars β).obj (hCompletion.obj M) ⟶ Y)
    (hf : ∀ x : M, ∃ y : Y, f.hom (element β M x) = d • y) :
    IntegralLift.Factors d f := by
  let P := LinearMap.range (d • LinearMap.id : Y →ₗ[B] Y)
  let q : Y ⟶ ModuleCat.of B (Y ⧸ P) := ModuleCat.ofHom P.mkQ
  have he : f ≫ q = 0 := by
    apply element_ext β hm
    intro x
    obtain ⟨y,hy⟩ := hf x
    exact (Submodule.Quotient.mk_eq_zero P).mpr ⟨y,hy.symm⟩
  intro x
  have hx : f.hom x ∈ P := (Submodule.Quotient.mk_eq_zero P).mp (ConcreteCategory.congr_hom he x)
  obtain ⟨y, hy⟩ := hx
  exact ⟨y,hy.symm⟩

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
