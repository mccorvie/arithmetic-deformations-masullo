module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_LargeReduction
public import Masullo.PartII.Chapter2.Globalisation.Classical
import StacksFrontier.Homology.KFlat.Resolution
import StacksFrontier.RingTheory.Flat.Prod

/-!
# Reducing a lifted derived complex

Paper: Complete Theorem II.3.8.2.1, p. 208. Compare reduction in the small module category and in the universe of prismatic sections.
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

/-- Tensor products with the quotient commute with raising the universe of modules. -/
private def tensorLift (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (bc q₀).obj ((mc (ModuleCat.uliftFunctor.{u+1,u} A)).obj K) ≅
      (mc (ModuleCat.uliftFunctor.{u+1,u} (A ⧸ H))).obj
        ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).obj K) := by
  let e (M : ModuleCat.{u} A) :
      (ModuleCat.extendScalars.{u,u,u+1} q₀).obj ((ModuleCat.uliftFunctor.{u+1,u} A).obj M) ≅
        (ModuleCat.uliftFunctor.{u+1,u} (A ⧸ H)).obj
          ((ModuleCat.extendScalars.{u,u,u} q₀).obj M) :=
    LinearEquiv.toModuleIso
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (A ⧸ H) (A ⧸ H))
        (ULift.moduleEquiv (R := A) (M := M))).trans
        (ULift.moduleEquiv (R := A ⧸ H) (M := TensorProduct A (A ⧸ H) M)).symm)
  refine HomologicalComplex.Hom.isoOfComponents (fun i => e (K.X i)) ?_
  intro i j _
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  rfl

/-- Reduction by a regular generator can be performed before raising the
coefficient universe, even for an unbounded derived complex. -/
theorem reduceLift (hH : H = ⊥ ∨ ∃ s : A, IsRegular s ∧ H = Ideal.span {s})
    (X : DerivedCategory (ModuleCat.{u} A)) :
    Nonempty ((totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.obj
        ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.obj X) ≅
      (ModuleCat.uliftFunctor.{u+1,u} (A ⧸ H)).mapDerivedCategory.obj
        ((derivedBaseChange q₀).obj X)) := by
  let D := totalDerivedExtensionScalars.{u,u,0} q₀
  let E := (totalDerivedExtensionScalars.{u,u,u+1} q₀).functor
  let U := ModuleCat.uliftFunctor.{u+1,u} A
  let V := ModuleCat.uliftFunctor.{u+1,u} (A ⧸ H)
  obtain ⟨P, p, hP, hf, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,0}
    (Q.objPreimage X)
  let w : Q.obj P ≅ X := asIso (Q.map p) ≪≫ Q.objObjPreimageIso X
  have := D.comparison_isIso_of_kFlat P hP
  let T := (mc U).obj P
  have hT (n : ℤ) : Module.Flat A (T.X n) :=
    inferInstanceAs (Module.Flat A (ULift.{u+1} (P.X n)))
  obtain ⟨a⟩ := largeReduction H hH T hT
  let b := (U.mapDerivedCategory.mapIso w).symm ≪≫ U.mapDerivedCategoryFactors.app P
  let c := (asIso (D.comparison.app P)).symm ≪≫ D.functor.mapIso w
  exact ⟨E.mapIso b ≪≫ a ≪≫ Q.mapIso (tensorLift H P) ≪≫
    (V.mapDerivedCategoryFactors.app ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).obj P)).symm ≪≫
    V.mapDerivedCategory.mapIso c⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
