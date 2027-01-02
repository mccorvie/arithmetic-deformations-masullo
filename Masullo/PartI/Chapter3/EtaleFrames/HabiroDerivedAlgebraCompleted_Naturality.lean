module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Limit

/-!
# Naturality of completion on strings

Paper: Complete I.3.2.1.4, p. 85. The comparison between the two orders
of completion and forming cochains commutes with the actual morphisms
of diagrams. Equality is proved before passing to derived algebras.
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

variable {F G : J ⥤ Nerve} (f : F ⟶ G)

private def changeFamily (n : ℕᵒᵖ) : (family F).obj n ⟶ (family G).obj n :=
  ((flipFunctor _ _ _).map (Functor.whiskerRight f powers)).app n

private theorem completedChange (n : ℕᵒᵖ) :
    Functor.whiskerRight f complete ≫ (completedCone G).π.app n =
      (completedCone F).π.app n ≫ changeFamily f n :=
  NatTrans.ext (funext fun j => limMap_π (changeTower H (f.app j)) n)

private theorem powerChange (n : ℕᵒᵖ) :
    f ≫ (familyCone G).π.app n = (familyCone F).π.app n ≫ changeFamily f n :=
  NatTrans.ext (funext fun j => (reductions_natural H (f.app j) n).symm)

theorem bar_comp {K : J ⥤ Nerve} (g : G ⟶ K) :
    barMap f ≫ barMap g = barMap (f ≫ g) :=
  ((strings J).map_comp f g).symm

private theorem powerComparison_natural (n : ℕᵒᵖ) :
    (changeTower H (barMap f)).app n ≫ (comparison G).hom.app n =
      (comparison F).hom.app n ≫ barMap (changeFamily f n) := by
  have e := reductions_natural H (barMap f) n
  let r := (reductions H (bar F)).π.app n
  have hh {Y : Nerve} (g k : (tower H (bar F)).obj n ⟶ Y)
      (h : r ≫ g = r ≫ k) : g = k :=
    NatTrans.ext (funext fun a => project_ext H (congr_app h a))
  apply hh
  dsimp only [r]
  erw [← Category.assoc, e, Category.assoc, compare_proj, ← Category.assoc _ ((comparison F).hom.app n),
    compare_proj, bar_comp, bar_comp, powerChange]
  rfl

theorem completedIso_natural :
    taylorMap (barMap f) ≫ (completedIso G).hom =
      (completedIso F).hom ≫ barMap (Functor.whiskerRight f complete) := by
  apply (stringsLimit (c := completedCone G) (evaluationJointlyReflectsLimits _ fun j =>
    limit.isLimit (tower H (G.obj j)))).hom_ext
  intro n
  change (_ ≫ _) ≫ barMap ((completedCone G).π.app n) =
    (_ ≫ _) ≫ barMap ((completedCone G).π.app n)
  erw [Category.assoc, completedIso_proj, ← Category.assoc, taylorMap, limMap_π,
    Category.assoc, powerComparison_natural, ← Category.assoc, ← completedIso_proj,
    Category.assoc, bar_comp, Category.assoc, bar_comp, completedChange]
  rfl

end Masullo.Complete.EInfinity.HabiroFamily.Completed
