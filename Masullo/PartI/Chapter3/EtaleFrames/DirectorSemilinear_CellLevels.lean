module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellDiagrams

/-!
# The semilinear level maps retain both naturalities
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

/-- Semilinear map on every weighted level. -/
@[expose] def level (j : J) (I : FintypeCat.{0}) :
    ((diagram R o).toSimplexWeights.level I).obj (F.obj j) ⟶
      (UC φ).obj (((diagram S o).toSimplexWeights.level I).obj (G.obj j)) :=
  transport φ (o I) (u.app j I)

theorem level_param {j k : J} (f : j ⟶ k) (I : FintypeCat.{0}) :
    ((diagram R o).toSimplexWeights.level I).map (F.map f) ≫ u.level o k I =
      u.level o j I ≫ (UC φ).map (((diagram S o).toSimplexWeights.level I).map (G.map f)) :=
  transport_map φ (o I) (u.app j I) (u.app k I)
    (Functor.whiskerRight (F.map f) (cf I)) (Functor.whiskerRight (G.map f) (cf I)) (u.param f I)

theorem level_natural (j : J) {I K : FintypeCat.{0}} (a : I ↪ K) :
    ((diagram R o).toSimplexWeights.rename a).app (F.obj j) ≫ u.level o j K =
      u.level o j I ≫ (UC φ).map (((diagram S o).toSimplexWeights.rename a).app (G.obj j)) := by
  let f := Functor.whiskerLeft (F.obj j) (SimplexWeights.changeIndex a)
  let g := Functor.whiskerLeft (G.obj j) (SimplexWeights.changeIndex a)
  let l := (precomp (restrictWeight R (o I) (o K) a)).app (F.obj j ⋙ cf K)
  let m := (precomp (restrictWeight S (o I) (o K) a)).app (G.obj j ⋙ cf K)
  have h : (total (W R o I)).map f ≫ transport φ (o I) (u.app j K) =
      transport φ (o I) (u.app j I) ≫ (UC φ).map ((total (W S o I)).map g) :=
    transport_map φ (o I) (u.app j I) (u.app j K) f g (u.natural j a)
  have e : l ≫ u.level o j K = transport φ (o I) (u.app j K) ≫ (UC φ).map m :=
    transport_precomp φ (o I) (u.app j K) (o K) a
  change ((total (W R o I)).map f ≫ l) ≫ u.level o j K = transport φ (o I) (u.app j I) ≫
    (UC φ).map ((total (W S o I)).map g ≫ m)
  erw [Category.assoc, e, ← Category.assoc, h, Category.assoc]

end DiagramMap

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
