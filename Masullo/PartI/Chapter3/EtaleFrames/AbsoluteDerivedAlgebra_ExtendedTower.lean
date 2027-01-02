module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_ExtendedScalars

/-!
# Extending a Habiro power diagram to the Taylor ring

Paper: Complete I.3.5.1.1, p. 98. The action of the completed ring on
the power quotients is natural in precision and in the given algebras.
No completeness assumption on the original algebras is required.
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


theorem extendedMap_comp {n m l : ℕ} {X Y Z : HA} (u : Q₀ n X ⟶ Q₀ m Y)
    (v : Q₀ m Y ⟶ Q₀ l Z) :
    extendedMap u ≫ extendedMap v = extendedMap (u ≫ v) :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

theorem extendedMap_id (n : ℕ) (X : HA) :
    extendedMap (𝟙 (Q₀ n X)) = 𝟙 (extended n X) :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- Cosimplicial algebra at a single precision. -/
@[expose] def extendLevel (X : HN) (n : ℕ) : SN where
  obj a := extended n (X.obj a)
  map u := extendedMap (PrincipalTower.change H₀ (le_refl n) (X.map u))
  map_id a := by rw [CategoryTheory.Functor.map_id, change_id, extendedMap_id]
  map_comp u v := by rw [Functor.map_comp, extendedMap_comp, change_comp]

variable {X Y Z : HN} {n m l : ℕ}

/-- The map between levels is the original algebra map with the
previously proved equivalence of the two scalar actions. -/
@[expose] def extendArrow (u : level H₀ X n ⟶ level H₀ Y m) :
    extendLevel X n ⟶ extendLevel Y m where
  app a := extendedMap (u.app a)
  naturality a b θ := by
    change extendedMap ((level H₀ X n).map θ) ≫ extendedMap (u.app b) =
      extendedMap (u.app a) ≫ extendedMap ((level H₀ Y m).map θ)
    exact (extendedMap_comp _ _).trans ((congrArg extendedMap (u.naturality θ)).trans
      (extendedMap_comp _ _).symm)

theorem extendArrow_comp (u : level H₀ X n ⟶ level H₀ Y m)
    (v : level H₀ Y m ⟶ level H₀ Z l) :
    extendArrow u ≫ extendArrow v = extendArrow (u ≫ v) :=
  NatTrans.ext (funext fun a => extendedMap_comp (u.app a) (v.app a))

theorem extendArrow_id (X : HN) (n : ℕ) :
    extendArrow (𝟙 (level H₀ X n)) = 𝟙 (extendLevel X n) :=
  NatTrans.ext (funext fun a => extendedMap_id n (X.obj a))

/-- The tower of the actual original quotients equipped with Ŝ-actions. -/
@[expose] def extendTower (X : HN) : ℕᵒᵖ ⥤ SN where
  obj j := extendLevel X j.unop
  map v := extendArrow ((tower H₀ X).map v)
  map_id j := by erw [CategoryTheory.Functor.map_id]; exact extendArrow_id X j.unop
  map_comp u v := by
    rw [Functor.map_comp]
    exact (extendArrow_comp _ _).symm

/-- Functoriality of this tower over the completed base. -/
@[expose] def extendTowerMap (u : X ⟶ Y) : extendTower X ⟶ extendTower Y where
  app j := extendArrow ((changeTower H₀ u).app j)
  naturality j k θ := by
    change extendArrow ((tower H₀ X).map θ) ≫ extendArrow ((changeTower H₀ u).app k) =
      extendArrow ((changeTower H₀ u).app j) ≫ extendArrow ((tower H₀ Y).map θ)
    exact (extendArrow_comp _ _).trans ((congrArg extendArrow
      ((changeTower H₀ u).naturality θ)).trans (extendArrow_comp _ _).symm)

end Masullo.Complete.EInfinity.AbsoluteTaylor
