module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_DiscreteMap

/-!
# Semilinearity of the discrete multiplication including off-zero degrees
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

variable {A A' : CommAlgCat.{0} R} {B B' : CommAlgCat.{0} S}
variable (u : A ⟶ (ResA φ).obj B)

theorem discrete_one :
    (discreteMap φ u ε).f 0 ((da R).obj A).unit = ((da S).obj B).unit := by
  apply (ConcreteCategory.bijective_of_isIso ((D S).value B ε).hom).injective
  erw [discrete_value_apply, (D R).unit_value, (D S).unit_value, map_one]
  rfl

theorem discrete_mul (I J : FintypeCat.{0}) (p q : ℤ)
    (x : (((da R).obj A).level I).X p) (y : (((da R).obj A).level J).X q) :
    (discreteMap φ u sumI(I,J)).f (p+q) (((da R).obj A).mul I J p q x y) =
      ((da S).obj B).mul I J p q ((discreteMap φ u I).f p x) ((discreteMap φ u J).f q y) := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst p q
      apply (ConcreteCategory.bijective_of_isIso ((D S).value B sumI(I,J)).hom).injective
      erw [discrete_value_apply, (D R).mul_value, map_mul, (D S).mul_value,
        discrete_value_apply, discrete_value_apply]
      rfl
    have hz : y = 0 := (ModuleCat.isZero_iff_subsingleton.mp ((D R).zero_off A J q hq)).elim _ _
    subst y
    erw [map_zero, map_zero, map_zero, map_zero]
    rfl
  have hz : x = 0 := (ModuleCat.isZero_iff_subsingleton.mp ((D R).zero_off A I p hp)).elim _ _
  subst x
  erw [map_zero (((da R).obj A).mul I J p q), LinearMap.zero_apply, map_zero,
    map_zero ((discreteMap φ u I).f p).hom, map_zero (((da S).obj B).mul I J p q), LinearMap.zero_apply]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
