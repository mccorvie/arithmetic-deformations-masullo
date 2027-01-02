module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_ExtendedTower

/-!
# Lifting maps out of the extended tower

Paper: Complete I.3.5.1.1, p. 98. The comparison on ℋ-algebras
lifts to Ŝ-algebras. Compatibility on the dense Taylor image suffices
since the source and its image are killed by a power of h.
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


section Scalar

variable {n : ℕ} {X : HA} {Y : SA} (f : Q₀ n X ⟶ (U).obj Y)

theorem map_coefficients (z : Sh) :
    f.hom (coefficients n X z) = (show (U).obj Y from algebraMap Sh Y z) := by
  have he : f.hom.toRingHom.comp (coefficients n X) = (algebraMap Sh Y) := by
    apply Eq.symm
    apply residue_unique n
    · erw [RingHom.comp_assoc, coefficients_comp]
      exact RingHom.ext fun a => (f.hom.commutes a).symm
    · erw [RingHom.comp_apply, coefficients_taylor, quotient_scalar_zero, map_zero]
      rfl
  exact DFunLike.congr_fun he z

/-- A map out of a quotient automatically commutes with Taylor scalars
if it commutes with the given Habiro scalars. -/
@[expose] def liftMap : extended n X ⟶ Y :=
  ConcreteCategory.ofHom (C := CommAlgCat Sh)
    (show ↑(extended n X) →ₐ[Sh] ↑Y from
      { f.hom.toRingHom with commutes' := map_coefficients f })

theorem liftMap_iso (hf : IsIso f) : IsIso (liftMap f) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ((ConcreteCategory.isIso_iff_bijective f).mp hf)

end Scalar

theorem liftMap_square {n m : ℕ} {X X' : HA} {Y Y' : SA}
    (u : Q₀ n X ⟶ Q₀ m X') (v : Y ⟶ Y')
    (f : Q₀ n X ⟶ (U).obj Y) (g : Q₀ m X' ⟶ (U).obj Y')
    (h : u ≫ g = f ≫ (U).map v) :
    extendedMap u ≫ liftMap g = liftMap f ≫ v :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => ConcreteCategory.congr_hom h x)

variable {X X' : HN} {Y Y' : SN} {n m : ℕ}

/-- Lift a compatible family of maps out of one quotient. -/
@[expose] def liftArrow (f : level H₀ X n ⟶ Y ⋙ U) :
    extendLevel X n ⟶ Y where
  app a := liftMap (f.app a)
  naturality _ _ θ :=
    liftMap_square _ _ _ _ (f.naturality θ)

theorem liftArrow_square (u : level H₀ X n ⟶ level H₀ X' m)
    (v : Y ⟶ Y') (f : level H₀ X n ⟶ Y ⋙ U) (g : level H₀ X' m ⟶ Y' ⋙ U)
    (h : u ≫ g = f ≫ (W).map v) :
    extendArrow u ≫ liftArrow g = liftArrow f ≫ v :=
  NatTrans.ext (funext fun a => liftMap_square (u.app a) (v.app a) (f.app a) (g.app a)
    (NatTrans.congr_app h a))

theorem liftArrow_iso (f : level H₀ X n ⟶ Y ⋙ U) (hf : IsIso f) :
    IsIso (liftArrow f) := by
  have hi (a : SimplexCategory) : IsIso ((liftArrow f).app a) :=
    liftMap_iso (f.app a) ((asIso f).app a).isIso_hom
  exact NatIso.isIso_of_isIso_app _

variable {F F' : ℕᵒᵖ ⥤ SN}

/-- The corresponding lift for an arbitrary inverse system. -/
@[expose] def liftTower (f : tower H₀ X ⟶ F ⋙ W) :
    extendTower X ⟶ F where
  app j := liftArrow (f.app j)
  naturality _ _ θ := liftArrow_square _ _ _ _ (f.naturality θ)

theorem liftTower_iso (f : tower H₀ X ⟶ F ⋙ W) (hf : IsIso f) : IsIso (liftTower f) := by
  have hi (j : ℕᵒᵖ) : IsIso ((liftTower f).app j) := liftArrow_iso (f.app j) ((asIso f).app j).isIso_hom
  exact NatIso.isIso_of_isIso_app _

theorem liftTower_square (u : X ⟶ X') (v : F ⟶ F')
    (f : tower H₀ X ⟶ F ⋙ W) (g : tower H₀ X' ⟶ F' ⋙ W)
    (h : changeTower H₀ u ≫ g = f ≫ Functor.whiskerRight v W) :
    extendTowerMap u ≫ liftTower g = liftTower f ≫ v :=
  NatTrans.ext (funext fun j => liftArrow_square ((changeTower H₀ u).app j)
    (v.app j) (f.app j) (g.app j) (NatTrans.congr_app h j))

end Masullo.Complete.EInfinity.AbsoluteTaylor
