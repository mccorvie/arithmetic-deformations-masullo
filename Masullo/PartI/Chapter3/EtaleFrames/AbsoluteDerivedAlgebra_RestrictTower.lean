module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Lift

/-!
# Recovery of the original Habiro system

Paper: Complete I.3.5.1.1, p. 98. Restriction from Ŝ to ℋ recovers
the original quotient tower, with the identity on the underlying rings.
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


/-- The unit of scalar extension on each power quotient. -/
@[expose] def extendUnit (n : ℕ) (X : HA) : Q₀ n X ⟶ (U).obj (extended n X) :=
  ConcreteCategory.ofHom (C := CommAlgCat Habiro)
    (show ↑(Q₀ n X) →ₐ[Habiro] ↑((U).obj (extended n X)) from
      { RingHom.id (Q₀ n X) with commutes' := fun r => (coefficients_taylor n X r).symm })

theorem extendUnit_iso (n : ℕ) (X : HA) : IsIso (extendUnit n X) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id

theorem extendUnit_natural {n m : ℕ} {X Y : HA} (u : Q₀ n X ⟶ Q₀ m Y) :
    u ≫ extendUnit m Y = extendUnit n X ≫ (U).map (extendedMap u) := rfl

/-- The identification on the underlying ℋ-algebra diagram. -/
@[expose] def extendUnitLevel (n : ℕ) (X : HN) :
    level H₀ X n ⟶ (W).obj (extendLevel X n) where
  app a := extendUnit n (X.obj a)
  naturality _ _ f := extendUnit_natural ((level H₀ X n).map f)

theorem extendUnitLevel_natural {n m : ℕ} {X Y : HN} (u : level H₀ X n ⟶ level H₀ Y m) :
    u ≫ extendUnitLevel m Y = extendUnitLevel n X ≫ (W).map (extendArrow u) :=
  NatTrans.ext (funext fun a => extendUnit_natural (u.app a))

/-- The identification on towers, with all transitions. -/
@[expose] def restrictTower (X : HN) :
    tower H₀ X ⟶ extendTower X ⋙ W where
  app j := extendUnitLevel j.unop X
  naturality _ _ θ := extendUnitLevel_natural ((tower H₀ X).map θ)

theorem restrictTower_iso (X : HN) : IsIso (restrictTower X) := by
  have hi (j : ℕᵒᵖ) : IsIso ((restrictTower X).app j) := by
    have hj (a : SimplexCategory) : IsIso (((restrictTower X).app j).app a) :=
      extendUnit_iso j.unop (X.obj a)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

theorem restrictTower_natural {X Y : HN} (u : X ⟶ Y) :
    changeTower H₀ u ≫ restrictTower Y =
      restrictTower X ≫ Functor.whiskerRight (extendTowerMap u) W :=
  NatTrans.ext (funext fun j => extendUnitLevel_natural ((changeTower H₀ u).app j))

theorem restrictTower_lift {X : HN} {F : ℕᵒᵖ ⥤ SN} (u : tower H₀ X ⟶ F ⋙ W) :
    restrictTower X ≫ Functor.whiskerRight (liftTower u) W = u :=
  NatTrans.ext (funext fun j => NatTrans.ext (funext fun a =>
    CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)))

end Masullo.Complete.EInfinity.AbsoluteTaylor
