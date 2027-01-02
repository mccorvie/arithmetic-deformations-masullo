module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_WeightedSquare

/-!
# Change of ring on the relative algebra of a cosimplicial diagram
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open AlgebraicTopology CategoryTheory HomologicalComplex
open Masullo.ADII.Higher
open Masullo.ADII.Scholze RelativeTotal RelativeAlgebra
open scoped Simplicial

open Masullo.ADII.Higher.Weighted Cell
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard FintypeCat.fintype
variable {R S : CommRingCat.{0}} (φ : R →+* S)

local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
local notation "Δ" => SimplexCategory

local notation "ResN" t:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras t)
local notation "pt" => FintypeCat.of (Fin 1)

local notation "Dgm" T:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (DiscreteAlgebras.embed (discrete T))

variable {J : Type 1} [SmallCategory J]
variable {A : J ⥤ Δ ⥤ CommAlgCat.{0} R} {B : J ⥤ Δ ⥤ CommAlgCat.{0} S}
variable (u : A ⟶ B ⋙ ResN φ)

/-- Lift a family of semilinear maps to the given relative algebras by
transport along the two presentations with the same cellular orders. -/
theorem relative :
    ∃ t : SemilinearChains φ (A ⋙ RelativeAlgebra.functor R) (B ⋙ RelativeAlgebra.functor S),
      ∀ j, Q.map (t.app j pt ≫ (UC φ).map ((toAlternating S).app (B.obj j))) =
        Q.map ((toAlternating R).app (A.obj j) ≫ alternating φ (moduleMap φ (u.app j))) := by
  obtain ⟨o, h⟩ := RelativeAlgebra.cellFunctorPresentation
  obtain ⟨O, h₁, h₂, p⟩ := h R
  obtain ⟨P, h₃, h₄, q⟩ := h S
  refine p (fun F f => Compatible φ u F f (RelativeAlgebra.functor S)
    (fun Y => (toAlternating S).app Y)) ?_
  refine q (fun G g => Compatible φ u
    (Dgm R ⋙ (diagram R o).toSimplexWeights.functor O)
    (fun X => weightEvaluation R X pt ((diagram R o).simplexEquiv pt ⟨0⟩).inv) G g) ?_
  exact compatible_orders φ u o O P h₁ h₂ h₃ h₄

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
