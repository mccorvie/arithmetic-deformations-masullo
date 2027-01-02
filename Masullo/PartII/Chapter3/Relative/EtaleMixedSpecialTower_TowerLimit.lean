module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Systems
import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Canonical
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Identification of `LevelSystem.towerLimit` with `LevelSystem.complexCompare`

Paper: Complete ed. 2026-12-13, II.3.5.2.1–2, pp. 187–189, TeX 15619–15675.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory CategoryTheory.Limits DerivedCategory SpecialTower AlgebraicGeometry
open Masullo.Foundations.ChartSite
open Masullo.PartII.Chapter2 (Chart normalizedMap)

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule
attribute [local instance] orders_enoughInjectives

section
variable {K : Type v} [Category.{u} K] {R : Type u} [CommRing R]
variable (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R)

/-- The Čech limit isomorphism agrees with `cechOrders`. -/
theorem cechLimit_eq : (cechLimit D).hom = cechOrders D :=
  ObjectProperty.hom_ext _ ((cechLimit_hom D).trans
    (cechOrders_eq D (cechLimitNat D).hom (cechLimitNat_f D)).symm)

variable [EssentiallySmall.{u} K]

/-- The inverse of `recoverLimit` agrees with `exchangeTower`. -/
theorem recover_exchange (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R))
    (h : SurjectiveOrders L) : (recoverLimit L h).inv = (exchangeTower K R).app L := by
  have ha : ∀ M, Injective M →
      (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic ((orderLimit K R).obj M) :=
    fun M hM => by
      have := SpecialTower.orderLimit_injective K R M hM
      exact Functor.rightAcyclic_of_injective lim _
  refine (recoverLimit_inv L h).trans (Eq.trans ?_ (exchangeTower_eq K R L ha).symm)
  exact congrArg (_ ≫ ·) ((exchangeDerived_inv_app R K _ ha).trans (Category.assoc _ _ _))

/-- The inverse of `EtaleMixed.towerLimit` agrees with `towerCompare`. -/
theorem towerLimit_compare (h : SurjectiveOrders (levelDiagram D)) :
    (EtaleMixed.towerLimit D h).inv = towerCompare D :=
  (towerLimit_inv D h).trans (congrArg₂ (· ≫ ·)
    (congrArg (fun z => (derivedLimit R K).map (Plus.Q.map z)) (cechLimit_eq D))
    (recover_exchange _ h))
end

section
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

/-- The inverse of `LevelSystem.towerLimit` equals `LevelSystem.complexCompare`. -/
theorem LevelSystem.towerLimit_inv_eq (S : LevelSystem g f) (h : S.SurjectiveLevels) (C : Chart g)
    (a : SimplexCategory) (h' : SurjectiveOrders (levelDiagram (algebraOver (S.cone C a)))) :
    (S.towerLimit h C a).inv = S.complexCompare C a :=
  (congrArg Iso.inv (S.towerLimit_eq h C a h')).trans (EtaleMixed.towerLimit_compare _ h')
end

end Masullo.PartII.Chapter3.EtaleMixed
