module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellOperations
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Chains

/-!
# Cellular scalar transport on the positive chain algebra
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell
attribute [local instance] FintypeCat.fintype

variable {R S : CommRingCat.{0}} (φ : R →+* S) (o : Orders)

local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
local notation "Δ" => SimplexCategory
local notation "cf" I:max => SimplexWeights.coefficients I
local notation "ε" => FintypeCat.of (Fin 0)
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

variable {J : Type 1} [SmallCategory J]
variable {F : J ⥤ Δ ⥤ ChainAlgebra R} {G : J ⥤ Δ ⥤ ChainAlgebra S}

namespace DiagramMap

variable {φ} (u : DiagramMap φ F G)
local notation "W" T:max m:max I:max => cellWeight T (m I)
local notation "D" T:max m:max => diagram T m

/-- Applying the cell-weighted totalization at each parameter preserves the
given semilinear transformation. All four multiplicative coherence proofs in
each ring may be chosen independently. -/
@[expose] def chains
    (O : (diagram R o).toSimplexWeights.Operations)
    (P : (diagram S o).toSimplexWeights.Operations)
    (h₁ : O.unit = (diagram R o).unit) (h₂ : O.mul = (products R o).mul)
    (h₃ : P.unit = (diagram S o).unit) (h₄ : P.mul = (products S o).mul) :
    SemilinearChains φ (F ⋙ (diagram R o).toSimplexWeights.functor O)
      (G ⋙ (diagram S o).toSimplexWeights.functor P) where
  app := u.level o
  natural := u.level_natural o
  param := u.level_param o
  unit j := by
    change (u.level o j ε).f 0 (O.unit (F.obj j)) = P.unit (G.obj j)
    rw [h₁, h₃]
    exact u.level_unit o j
  mul j I K p q x y := by
    change (u.level o j sumI(I,K)).f (p+q) (O.mul (F.obj j) I K p q x y) =
      P.mul (G.obj j) I K p q ((u.level o j I).f p x) ((u.level o j K).f q y)
    rw [h₂, h₄]
    exact u.level_mul o j I K p q x y

end DiagramMap

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
