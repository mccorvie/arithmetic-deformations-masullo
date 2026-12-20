module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Fibre
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Projection
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Tensor

/-!
# Reduction to the completed PD diagram

Apply the derived projection formula to the effective module before truncation.
The equivalence with compatible systems then gives the comparison on systems.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Adic
open AlgebraicGeometry CategoryTheory Limits Opposite Masullo.PartII.Chapter2 AdicComparison CompletionBridge
attribute [local instance] HasDerivedCategory.standard ChartComparison.smallPairs
universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)
local notation "Pairs" => Chart f × SimplexCategory
local notation "A₀" => A ⧸ G.I

/-- Derived sections of the completed PD diagram. -/
@[expose] public def pdSections : EtaleStratified N f ⥤ DerivedCategory (ModuleCat.{u} A₀) :=
  pdDiagram f N ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A₀ (Pairs) ⋙
    DerivedCategory.Plus.ι

section
variable {B C D : Type*} [Category* B] [Category* C] [Category* D]

private def cancel (F : B ⥤ C) [F.IsEquivalence] {P Q : C ⥤ D} (e : F ⋙ P ≅ F ⋙ Q) :
    P ≅ Q :=
  let a := F.asEquivalence
  Functor.isoWhiskerRight a.counitIso.symm P ≪≫ Functor.isoWhiskerLeft a.inverse e ≪≫
    Functor.isoWhiskerRight a.counitIso Q
end

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Derived reduction of the limit
of an adic stratification on the completed affine diagonals computes the limit
of its first reduction, transported to the completed PD diagonals. -/
public theorem reduceStratification [Smooth f] (hc : G.IsICrystalline) :
    Nonempty (ChartComparison.completedValues f N k ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
      derivedLimit A (Pairs) ⋙ reduceToBase G.I ≅
      firstStratification f N k hc ⋙ pdSections f N) := by
  have := reduce_isEquivalence f N k
  obtain ⟨e⟩ := Projection.comparison (values f N k) (toPD f N k hc ⋙ pdDiagram f N)
    (CoefficientReduction.quotient_perfect N.principal) (baseChange f N k hc)
    (fibre_iso f N k hc)
  refine ⟨cancel (reduce f N k) ?_⟩
  exact Functor.isoWhiskerRight (valuesIso f N k).symm
      (DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A (Pairs) ⋙ reduceToBase G.I) ≪≫
    e ≪≫ Functor.isoWhiskerRight (toPDIso f N k hc) (pdSections f N)

end Masullo.ADIV.UncompletedCoefficientComparison.Adic
