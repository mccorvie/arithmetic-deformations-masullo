module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_LiftReduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Raise
import Masullo.PartII.Chapter2.Globalisation.LimitReduction

/-!
# Reducing the derived limit of a diagram of modules

Paper: Complete Theorem II.3.8.2.1, p. 208. Use derived reduction of a bounded-below diagram concentrated in degree zero.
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


private theorem singleRegular (L : I ⥤ ModuleCat.{u} A) (c : A)
    (h : ∀ i, IsSMulRegular (L.obj i) c) (n : ℤ) (i : I) :
    IsSMulRegular ((((HomologicalComplex.single _ (.up ℤ) 0).obj L).X n).obj i) c := by
  by_cases hn : n = 0
  · subst n
    rw [HomologicalComplex.single_obj_X_self]
    exact h i
  · have hz := ((evaluation I (ModuleCat.{u} A)).obj i).map_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 L n hn)
    exact fun _ _ _ => @Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.mp hz) _ _

/-- Reduction of a derived limit over charts and simplices can be computed by
ordinary reduction of the terms if the generator acts regularly in every term. -/
theorem rowReduction (L : I ⥤ ModuleCat.{u} A)
    (hr : H = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ H = Ideal.span {c} ∧
      ∀ i, IsSMulRegular (L.obj i) c) :
    Nonempty ((derivedBaseChange q₀).obj (derivedRow L) ≅
      derivedRow (L ⋙ ModuleCat.extendScalars.{u,u,u} q₀)) := by
  let P : CochainComplex.Plus (I ⥤ ModuleCat.{u} A) :=
    ⟨(HomologicalComplex.single _ (.up ℤ) 0).obj L, 0, inferInstance⟩
  have : P.obj.IsStrictlyGE 0 := by dsimp [P]; infer_instance
  obtain ⟨d⟩ := Reduction.limitReduction (H := H) P (hr.imp_right (by
    rintro ⟨c, hc, h, h'⟩
    exact ⟨c, hc, h, singleRegular L c h'⟩))
  let U := (Functor.whiskeringRight I _ _).obj (ModuleCat.extendScalars.{u,u,u} q₀)
  let a : (Plus.singleFunctor _ 0).obj L ≅ Plus.Q.obj P :=
    Plus.ι.preimageIso ((Plus.singleFunctorιIso _ 0).app L ≪≫
      (singleFunctorIsoCompQ _ 0).app L)
  let b : Plus.Q.obj (U.mapCochainComplexPlus.obj P) ≅
      (Plus.singleFunctor _ 0).obj (U.obj L) :=
    Plus.ι.preimageIso (Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex U
      (.up ℤ) 0).app L) ≪≫ ((singleFunctorIsoCompQ _ 0).app (U.obj L)).symm ≪≫
      ((Plus.singleFunctorιIso _ 0).app (U.obj L)).symm)
  exact ⟨(reduceToBase H).mapIso (lim.rightDerivedFunctorPlus.mapIso a) ≪≫ d ≪≫
    Plus.ι.mapIso (lim.rightDerivedFunctorPlus.mapIso b)⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
