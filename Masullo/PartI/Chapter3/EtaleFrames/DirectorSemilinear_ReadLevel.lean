module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_DiscreteFamily

/-!
# Recovering the specified map on the discrete coefficients
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher
open Masullo.ADII.Scholze RelativeTotal RelativeAlgebra
open scoped Simplicial

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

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

/-- Identify the discrete complex at index I with the ordinary single complex. -/
@[expose] def readLevel (I : FintypeCat.{0}) (X : Δ ⥤ CommAlgCat.{0} R) :
    (X ⋙ da R) ⋙ cf I ≅ (X ⋙ underlying R) ⋙ σ R :=
  Functor.isoWhiskerLeft X (eqToIso (discrete_level R I))

theorem readLevel_zero (X : Δ ⥤ CommAlgCat.{0} R) (b : Δ) :
    ((readLevel I X).hom.app b).f 0 = ((D R).value (X.obj b) I).hom :=
  discrete_level_zero R I (X.obj b)

/-- The semilinear transformation on the concentration in degree zero. -/
@[expose] def readTransformation :
    (X ⋙ underlying R) ⋙ σ R ⟶ ((Y ⋙ underlying S) ⋙ σ S) ⋙ UC φ :=
  (readLevel I X).inv ≫ atIndex φ f I ≫ Functor.whiskerRight (readLevel I Y).hom (UC φ)

theorem read_natural (b : Δ) :
    (readLevel I X).hom.app b ≫ (readTransformation φ f I).app b =
    (atIndex φ f I).app b ≫ (UC φ).map ((readLevel I Y).hom.app b) := by
  rw [readTransformation, NatTrans.comp_app, Iso.hom_inv_id_app_assoc,
    NatTrans.comp_app, Functor.whiskerRight_app]

theorem read_zero (b : Δ) :
    ((readTransformation φ f I).app b).f 0 = (moduleMap φ f).app b := by
  apply (cancel_epi ((D R).value (X.obj b) I).hom).mp
  have e := congrArg (fun t => t.f 0) (read_natural φ f I b)
  change ((readLevel I X).hom.app b).f 0 ≫ ((readTransformation φ f I).app b).f 0 =
      ((atIndex φ f I).app b).f 0 ≫ (Res φ).map (((readLevel I Y).hom.app b).f 0) at e
  rw [readLevel_zero, readLevel_zero] at e
  exact e.trans (discrete_value φ (f.app b) I)

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
