module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_RestrictTower
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_QuotientIdentification

/-!
# The Taylor comparison on scalar-extended quotient algebras

Paper: Complete I.3.5.1.1, p. 98. The map of completed coefficient rings
makes the identification of both quotient systems into one over Ŝ.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "H₀" => algebraMap S Habiro h
local notation "hs" => algebraMap S Sh h
local notation "HA" => (CommAlgCat Habiro : Type 1)
local notation "SA" => (CommAlgCat Sh : Type 1)

open PrincipalTower Masullo.ADII.Scholze.RelativeTotal
open Masullo.Complete.CrystallineSite.TaylorSite

local notation "Q₀" n:max X:max => quotient H₀ n X
local notation "π₀" n:max X:max => project H₀ n X

local notation "HN" => (SimplexCategory ⥤ HA)
local notation "SN" => (SimplexCategory ⥤ SA)
local notation "U" => restrictAlgebras taylor
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U

local notation "HB" => Hab.commonFunctor habiroData
local notation "SB" => Affine.commonFunctor
local notation "Q" Y:max => (Functor.obj HB Y : SimplexCategory ⥤ HA)
local notation "J" Y:max => (Functor.obj SB Y : SimplexCategory ⥤ SA)

/-- A comparison in Ŝ-algebras at once in all powers and all Čech degrees. -/
@[expose] def comparisonTower (Y : Sm) :
    extendTower (Q Y) ≅ tower hs (J Y) :=
  @asIso _ _ _ _ _ (liftTower_iso (algebraPowersAt Y parameter_eq).hom (by infer_instance))

theorem comparisonTower_natural {Y Z : Sm} (f : Y ⟶ Z) :
    extendTowerMap ((HB).map f) ≫ (comparisonTower Z).hom =
      (comparisonTower Y).hom ≫ changeTower hs ((SB).map f) :=
  liftTower_square ((HB).map f) (changeTower hs ((SB).map f))
    (algebraPowersAt Y parameter_eq).hom (algebraPowersAt Z parameter_eq).hom
    (powersAt_natural parameter_eq f)

theorem comparisonTower_projection (Y : Sm) (n : ℕᵒᵖ) :
    (reductions H₀ (Q Y)).π.app n ≫ (restrictTower (Q Y)).app n ≫ (W).map ((comparisonTower Y).hom.app n) =
      taylorAlgebra Y ≫ (W).map ((reductions hs (J Y)).π.app n) :=
by
  have h : (restrictTower (Q Y)).app n ≫ (W).map ((comparisonTower Y).hom.app n) =
      (algebraPowersAt Y parameter_eq).hom.app n :=
    NatTrans.congr_app (restrictTower_lift (algebraPowersAt Y parameter_eq).hom) n
  rw [h]
  exact powersAt_projection Y parameter_eq n

end Masullo.Complete.EInfinity.AbsoluteTaylor
