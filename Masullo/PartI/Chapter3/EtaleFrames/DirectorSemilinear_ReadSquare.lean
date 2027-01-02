module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadLevel
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SingletonSquare
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra

/-!
# The required square for the specified evaluation of algebra coefficients
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher
open Masullo.ADII.Scholze RelativeTotal RelativeAlgebra
open scoped Simplicial

open Masullo.ADII.Higher.Weighted Cell
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard FintypeCat.fintype
variable {R S : CommRingCat.{0}} (φ : R →+* S) (o : Orders)

local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
local notation "Δ" => SimplexCategory
local notation "cf" I:max => SimplexWeights.coefficients I
local notation "ε" => FintypeCat.of (Fin 0)
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

local notation "Res" t:max => ModuleCat.restrictScalars t
local notation "D" T:max => discrete T
local notation "da" T:max => DiscreteAlgebras.embed (discrete T)
local notation "ResA" t:max => restrictAlgebras t
local notation "ResN" t:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras t)
local notation "pt" => FintypeCat.of (Fin 1)
local notation "σ" T:max => single (ModuleCat T : Type 1) (ComplexShape.up ℤ) 0

local notation "Dgm" T:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (DiscreteAlgebras.embed (discrete T))

variable {X : Δ ⥤ CommAlgCat.{0} R} {Y : Δ ⥤ CommAlgCat.{0} S}
variable (f : X ⟶ (ResN φ).obj Y)

variable (I : FintypeCat.{0})

variable [Unique I]

/-- The precise alternating comparison after reading the discrete inputs. -/
theorem read_square :
    Q.map (transport φ (o I) (atIndex φ f I) ≫ (UC φ).map
      ((total (cellWeight S (o I))).map (readLevel I Y).hom ≫
        chosen o I S (Y ⋙ underlying S))) =
    Q.map (((total (cellWeight R (o I))).map (readLevel I X).hom ≫
      chosen o I R (X ⋙ underlying R)) ≫ alternating φ (moduleMap φ f)) := by
  have h := transport_map φ (o I) (atIndex φ f I) (readTransformation φ f I)
    (readLevel I X).hom (readLevel I Y).hom (read_natural φ f I)
  have e := chosen_square (R := R) (S := S) φ (moduleMap φ f) o I
    (readTransformation φ f I) (read_zero φ f I)
  erw [(UC φ).map_comp, ← Category.assoc, ← h, Category.assoc, Category.assoc,
    Q.map_comp, e, Q.map_comp ((total (cellWeight R (o I))).map (readLevel I X).hom)]

/-- After changing coefficients and taking a weighted total, the singleton
map agrees on the nose in the derived category with the map of alternating
cochains and the actual chosen evaluation. -/
theorem weight_square :
    Q.map (transport φ (o I) (atIndex φ f I) ≫ (UC φ).map
      (weightEvaluation S Y I ((diagram S o).simplexEquiv I inferInstance).inv)) =
    Q.map (weightEvaluation R X I ((diagram R o).simplexEquiv I inferInstance).inv ≫
      alternating φ (moduleMap φ f)) :=
  read_square φ o f I

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
