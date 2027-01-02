module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_DiscreteNaturality
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_DiscreteProducts
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellDiagrams

/-!
# Semilinear families of discrete cosimplicial algebras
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

local notation "Dgm" T:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (DiscreteAlgebras.embed (discrete T))

variable {X : Δ ⥤ CommAlgCat.{0} R} {Y : Δ ⥤ CommAlgCat.{0} S}
variable (f : X ⟶ (ResN φ).obj Y)

/-- The coefficient transformation of the two diagrams of underlying modules. -/
@[expose] def moduleMap :
    X ⋙ underlying R ⟶ (Y ⋙ underlying S) ⋙ Res φ where
  app a := underlyingMap φ (f.app a)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ (fun x =>
    ConcreteCategory.congr_hom (f.naturality g) x)

/-- The semilinear cochain map of cosimplicial discrete coefficients at
a fixed finite index. -/
@[expose] def atIndex (I : FintypeCat.{0}) :
    (X ⋙ da R) ⋙ cf I ⟶ ((Y ⋙ da S) ⋙ cf I) ⋙ UC φ where
  app a := discreteMap φ (f.app a) I
  naturality _ _ g := discrete_natural φ _ _ (X.map g) (Y.map g) (f.naturality g) I

variable {J : Type 1} [SmallCategory J]
variable {F : J ⥤ Δ ⥤ CommAlgCat.{0} R} {G : J ⥤ Δ ⥤ CommAlgCat.{0} S}

/-- Regard a strict semilinear transformation as a transformation of the
input diagrams for cellular totalization. -/
@[expose] def atDiscrete (t : F ⟶ G ⋙ ResN φ) :
    DiagramMap (R := CommRingCat.of R) (S := CommRingCat.of S) φ (F ⋙ Dgm R) (G ⋙ Dgm S) where
  app j I := atIndex φ (t.app j) I
  natural j {_ _} a b := discrete_injection φ ((t.app j).app b) a
  param {_ _} w I b := discrete_natural φ _ _ ((F.map w).app b) ((G.map w).app b)
    (NatTrans.congr_app (t.naturality w) b) I
  unit j b := discrete_one φ ((t.app j).app b)
  mul j b I K p q x y := discrete_mul φ ((t.app j).app b) I K p q x y

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
