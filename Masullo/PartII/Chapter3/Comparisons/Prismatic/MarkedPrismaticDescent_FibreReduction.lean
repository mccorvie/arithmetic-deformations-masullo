module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_RowReduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_MarkedSections
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# The Cartier fibre of the single derived limit

Paper: Complete Theorem II.3.8.2.1, p. 208. Combine the lifted comparison with the reduction of a degree-zero diagram.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits DerivedCategory
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open DerivedCriterion ProjectionDescent
attribute [local instance] HasDerivedCategory.standard DerivedCriterion.extend_additive

universe u

variable {A : Type u} [CommRing A] (H : Ideal A)

local notation "q₀" => Ideal.Quotient.mk H
open Masullo.PartII.Chapter2

private instance extensionAdditive : (ModuleCat.extendScalars.{u,u,u} q₀).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u} q₀).left_adjoint_additive

local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℤ)
open Masullo.ADIV.Interpolation.HodgeTateSpectral
attribute [local instance] diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts


variable {I : Type u} [SmallCategory I]

open _root_.Masullo.ADIV.PrimeComparison.CechCochains

/-- Termwise quotient by the image ideal and extension of scalars agree, including
the transition maps for all simplex and chart arrows. -/
def baseFibreIso :
    cartierFibre H ⋙ forgetMod (A ⧸ H) ≅
      forgetMod A ⋙ ModuleCat.extendScalars.{u,u,u} q₀ :=
  NatIso.ofComponents
    (fun T => (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T H).toLinearEquiv.toModuleIso)
    (by
      intro T T' f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)

/-- Reduction of the lifted integral calculation can be computed with the
original chart and simplex index, taking the Cartier fibre on algebras. -/
theorem fibreReduction (L : I ⥤ CommAlgCat.{u} A)
    (hr : H = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ H = Ideal.span {c} ∧
      ∀ i, IsSMulRegular ((L ⋙ forgetMod A).obj i) c) :
    Nonempty ((totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.obj
        ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.obj
          (derivedRow (L ⋙ forgetMod A))) ≅
      (ModuleCat.uliftFunctor.{u+1,u} (A ⧸ H)).mapDerivedCategory.obj
        (derivedRow (L ⋙ cartierFibre H ⋙ forgetMod (A ⧸ H)))) := by
  have hH : H = ⊥ ∨ ∃ s : A, IsRegular s ∧ H = Ideal.span {s} := by
    refine hr.imp_right ?_
    rintro ⟨c, hc, h, -⟩
    exact ⟨c, isLeftRegular_iff_isRegular.mp hc, h⟩
  obtain ⟨a⟩ := reduceLift H hH (derivedRow (L ⋙ forgetMod A))
  obtain ⟨b⟩ := rowReduction H (L ⋙ forgetMod A) hr
  let i := derivedRowIso (Functor.isoWhiskerLeft L (baseFibreIso H))
  exact ⟨a ≪≫ (ModuleCat.uliftFunctor.{u+1,u} (A ⧸ H)).mapDerivedCategory.mapIso
    (b ≪≫ i.symm)⟩

/-- The class of a representative goes to its tensor with one. -/
theorem baseFibreIso_hom_mk (T : CommAlgCat.{u} A) (x : T) :
    (baseFibreIso H).hom.app T (Ideal.Quotient.mk (H.map (algebraMap A T)) x) =
      (ModuleCat.extendRestrictScalarsAdj.{u} (Ideal.Quotient.mk H)).unit.app
        ((forgetMod A).obj T) x := by rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent
