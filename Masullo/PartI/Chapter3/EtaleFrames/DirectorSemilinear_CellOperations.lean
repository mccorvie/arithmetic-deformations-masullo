module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellUnit
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellLevels
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellMultiplication
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellProducts

/-!
# The semilinear level maps preserve the operations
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

theorem level_unit (j : J) :
    (u.level o j ε).f 0 ((diagram R o).unit (F.obj j)) = (diagram S o).unit (G.obj j) :=
  move_unit φ o (X := F.obj j) (Y := G.obj j) (u.app j ε) (u.unit j)

theorem level_mul (j : J) (I K : FintypeCat.{0}) (p q : ℤ)
    (x : (((diagram R o).toSimplexWeights.level I).obj (F.obj j)).X p)
    (y : (((diagram R o).toSimplexWeights.level K).obj (F.obj j)).X q) :
    (u.level o j sumI(I,K)).f (p+q) ((products R o).mul (F.obj j) I K p q x y) =
      (products S o).mul (G.obj j) I K p q ((u.level o j I).f p x) ((u.level o j K).f q y) :=
  @move_product R S _ _ I _ φ (o I) _ _ (u.app j I) K sumI(I,K) _
    (@FintypeCat.fintype sumI(I,K)) (o K) (o sumI(I,K))
    _ _ _ _ (u.app j K) (u.app j sumI(I,K)) _ _ ((products R o).rep I K) ((products S o).rep I K)
    (coefficientPairing (F.obj j) I K) (coefficientPairing (G.obj j) I K)
    (fun {_ _ _} l k => incl_products φ o I K l k) (fun a => u.mul j a I K) p q x y

end DiagramMap

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
