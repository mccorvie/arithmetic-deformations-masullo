module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Powers
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Comparison

/-!
# Completion commutes with the algebra of cochains on strings

Paper: Complete I.3.2.1.4, p. 85. This comparison is determined on
every power and carries the completion unit to the pointwise one.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily.Completed

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.EInfinity.PrincipalTower

local notation "Alg" => (CommAlgCat Habiro : Type 1)
local notation "Nerve" => SimplexCategory ⥤ Alg
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

variable {J : Type} [SmallCategory J]

variable (F : J ⥤ Nerve)
/-- Completion of a cosimplicial algebra, in cosimplicial algebras. -/
@[expose] def complete : (Nerve) ⥤ Nerve := powers ⋙ lim

/-- The unit on every entry of a chart diagram. -/
@[expose] def unit : F ⟶ F ⋙ complete where
  app j := taylorNerveUnit (F.obj j)
  naturality _ _ u := (taylorNerveUnit_natural (F.map u)).symm

/-- The diagram of completed rings with all finite projections. -/
@[expose] def completedCone : Cone (family F) where
  pt := F ⋙ complete
  π :=
    { app := fun n =>
        { app := fun j => limit.π (tower H (F.obj j)) n
          naturality := fun _ _ g => limMap_π (changeTower H (F.map g)) n }
      naturality := fun _ _ f =>
        (Category.id_comp _).trans (NatTrans.ext (funext fun j =>
          (limit.w (tower H (F.obj j)) f).symm)) }

private def completedLimit : IsLimit (completedCone F) :=
  evaluationJointlyReflectsLimits _ fun j => limit.isLimit (tower H (F.obj j))

private def leftLimit :
    IsLimit ((Cone.postcompose (comparison F).hom).obj (limit.cone (tower H (bar F)))) :=
  (IsLimit.postcomposeHomEquiv (comparison F) _).symm (limit.isLimit (tower H (bar F)))

/-- The bar on the completed rings is the strict Taylor limit of the bar. -/
def completedIso : taylorNerveLimit (bar F) ≅ bar (F ⋙ complete) :=
  (leftLimit F).conePointUniqueUpToIso (stringsLimit (completedLimit F))

theorem completedIso_proj (n : ℕᵒᵖ) :
    (completedIso F).hom ≫ barMap ((completedCone F).π.app n) =
      limit.π (tower H (bar F)) n ≫ (comparison F).hom.app n :=
  (leftLimit F).conePointUniqueUpToIso_hom_comp (stringsLimit (completedLimit F)) n

theorem completedIso_unit :
    taylorNerveUnit (bar F) ≫ (completedIso F).hom = barMap (unit F) := by
  apply (stringsLimit (completedLimit F)).hom_ext
  intro n
  change (_ ≫ _) ≫ barMap ((completedCone F).π.app n) =
    barMap (unit F) ≫ barMap ((completedCone F).π.app n)
  have e : unit F ≫ (completedCone F).π.app n = (familyCone F).π.app n :=
    NatTrans.ext (funext fun j => taylorNerveUnit_π (F.obj j) n)
  refine (Category.assoc _ _ _).trans ?_
  erw [completedIso_proj]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ (comparison F).hom.app n) (taylorNerveUnit_π (bar F) n)).trans
    ((compare_proj F n).trans ((congrArg (strings J).map e.symm).trans
      ((strings J).map_comp _ _)))

end Masullo.Complete.EInfinity.HabiroFamily.Completed
