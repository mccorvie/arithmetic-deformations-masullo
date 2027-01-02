module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_DiscreteMap

/-!
# Naturality in the input ring diagrams and index category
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

private theorem coeff_ext {I J : FintypeCat.{0}}
    {f g : ((da R).obj A).level I ⟶ (UC φ).obj (((da S).obj B).level J)}
    (h : ∀ x, ((D S).value B J).hom (f.f 0 x) = ((D S).value B J).hom (g.f 0 x)) :
    f = g := by
  apply Hom.ext
  funext n
  by_cases hn : n = 0
  · subst n
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (ConcreteCategory.bijective_of_isIso ((D S).value B J).hom).injective (h x)
  exact ((D R).zero_off A I n hn).eq_of_src _ _

theorem discrete_natural (v : A' ⟶ (ResA φ).obj B') (f : A ⟶ A') (g : B ⟶ B')
    (h : f ≫ v = u ≫ (ResA φ).map g) (I : FintypeCat.{0}) :
    ((da R).map f).app I ≫ discreteMap φ v I =
      discreteMap φ u I ≫ (UC φ).map (((da S).map g).app I) := by
  refine coeff_ext φ fun x => ?_
  let y := (discreteMap φ u I).f 0 x
  change ((D S).value B' I).hom ((discreteMap φ v I).f 0 ((((da R).map f).app I).f 0 x)) =
    ((D S).value B' I).hom ((((da S).map g).app I).f 0 y)
  have hx := ConcreteCategory.congr_hom ((D R).map_value f I) x
  have hy := ConcreteCategory.congr_hom ((D S).map_value g I) y
  change ((D R).value A' I).hom ((((da R).map f).app I).f 0 x) =
    f.hom (((D R).value A I).hom x) at hx
  change ((D S).value B' I).hom ((((da S).map g).app I).f 0 y) =
    g.hom (((D S).value B I).hom y) at hy
  rw [discrete_value_apply, hx, hy]
  change v.hom (f.hom (((D R).value A I).hom x)) = g.hom (((D S).value B I).hom y)
  unfold y
  rw [discrete_value_apply]
  exact ConcreteCategory.congr_hom h _

theorem discrete_injection {I J : FintypeCat.{0}} (a : I ↪ J) :
    ((da R).obj A).rename a ≫ discreteMap φ u J =
      discreteMap φ u I ≫ (UC φ).map (((da S).obj B).rename a) := by
  refine coeff_ext φ fun x => ?_
  let y := (discreteMap φ u I).f 0 x
  have hx := ConcreteCategory.congr_hom ((D R).injection A a) x
  have hy := ConcreteCategory.congr_hom ((D S).injection B a) y
  change ((D R).value A J).hom ((((da R).obj A).rename a).f 0 x) =
    ((D R).value A I).hom x at hx
  change ((D S).value B J).hom ((((da S).obj B).rename a).f 0 y) =
    ((D S).value B I).hom y at hy
  change ((D S).value B J).hom ((discreteMap φ u J).f 0 ((((da R).obj A).rename a).f 0 x)) =
    ((D S).value B J).hom ((((da S).obj B).rename a).f 0 y)
  rw [discrete_value_apply, hx, hy]
  exact (discrete_value_apply φ u I x).symm

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
