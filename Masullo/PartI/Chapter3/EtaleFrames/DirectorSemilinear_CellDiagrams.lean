module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellNaturality

/-!
# Semilinear maps of cosimplicial chain algebras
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
variable (F : J ⥤ Δ ⥤ ChainAlgebra R) (G : J ⥤ Δ ⥤ ChainAlgebra S)

/-- A semilinear transformation before taking the cellular total, in each
cosimplicial degree and on each parameter. -/
structure DiagramMap where
  app : ∀ j I, F.obj j ⋙ cf I ⟶ (G.obj j ⋙ cf I) ⋙ UC φ
  natural : ∀ j {I K : FintypeCat.{0}} (a : I ↪ K) b,
    ((F.obj j).obj b).rename a ≫ (app j K).app b =
      (app j I).app b ≫ (UC φ).map (((G.obj j).obj b).rename a)
  param : ∀ {j k} (f : j ⟶ k) (I : FintypeCat.{0}) b,
    ((F.map f).app b).app I ≫ (app k I).app b =
      (app j I).app b ≫ (UC φ).map (((G.map f).app b).app I)
  unit : ∀ j b, ((app j ε).app b).f 0 ((F.obj j).obj b).unit = ((G.obj j).obj b).unit
  mul : ∀ j b (I K : FintypeCat.{0}) (p q : ℤ)
      (x : (((F.obj j).obj b).level I).X p) (y : (((F.obj j).obj b).level K).X q),
    ((app j sumI(I,K)).app b).f (p+q) (((F.obj j).obj b).mul I K p q x y) =
      ((G.obj j).obj b).mul I K p q (((app j I).app b).f p x) (((app j K).app b).f q y)

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
