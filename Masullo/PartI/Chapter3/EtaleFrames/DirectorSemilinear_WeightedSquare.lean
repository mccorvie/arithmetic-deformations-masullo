module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadSquare
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellAlgebra

/-!
# Simultaneous multiplicativity and compatibility with both evaluations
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

/-- Compatibility asks for a single family of multiplicative maps and, at
every parameter, commutation with the prescribed singleton evaluations. -/
@[expose] def Compatible
    (F : (Δ ⥤ CommAlgCat.{0} R) ⥤ ChainAlgebra R)
    (f : ∀ X, (F.obj X).level pt ⟶ (((alternatingCofaceMapComplex _).obj
      ((RelativeAlgebra.modules R).obj X)).extend ComplexShape.embeddingUpNat))
    (G : (Δ ⥤ CommAlgCat.{0} S) ⥤ ChainAlgebra S)
    (g : ∀ Y, (G.obj Y).level pt ⟶ (((alternatingCofaceMapComplex _).obj
      ((RelativeAlgebra.modules S).obj Y)).extend ComplexShape.embeddingUpNat)) : Prop :=
  ∃ t : SemilinearChains φ (A ⋙ F) (B ⋙ G), ∀ j,
    Q.map (t.app j pt ≫ (UC φ).map (g (B.obj j))) =
      Q.map (f (A.obj j) ≫ alternating φ (moduleMap φ (u.app j)))

/-- The same orders may be used for the two presentations of the
cosimplicial algebra functor, without relating their proofs of coherence. -/
theorem compatible_orders (o : Orders)
    (O : (diagram R o).toSimplexWeights.Operations)
    (P : (diagram S o).toSimplexWeights.Operations)
    (h₁ : O.unit = (diagram R o).unit) (h₂ : O.mul = (products R o).mul)
    (h₃ : P.unit = (diagram S o).unit) (h₄ : P.mul = (products S o).mul) :
    Compatible φ u (Dgm R ⋙ (diagram R o).toSimplexWeights.functor O)
      (fun X => weightEvaluation R X pt ((diagram R o).simplexEquiv pt ⟨0⟩).inv)
      (Dgm S ⋙ (diagram S o).toSimplexWeights.functor P)
      (fun Y => weightEvaluation S Y pt ((diagram S o).simplexEquiv pt ⟨0⟩).inv) :=
  ⟨(atDiscrete φ u).chains o O P h₁ h₂ h₃ h₄, fun j =>
    weight_square (R := R) (S := S) φ o (u.app j) pt⟩

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
