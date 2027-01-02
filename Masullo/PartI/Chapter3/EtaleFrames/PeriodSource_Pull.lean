module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Totals
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Mark

/-!
# Restricting a simultaneously marked family of algebra limits

The cones and the markings on their underlying complexes can both
be restricted along the same functor. This will keep the last span
of the period diagram unchanged.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher Masullo.Complete.EInfinity CechLimit
open CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
variable {S : Type 1} [SmallCategory S] {W : Type} [Category.{0} W]
local notation "D₀" => TotalLoc.derivedAlgebras R

open CategoryTheory.Functor AlgebraRoof.Family OperatorSingleton

attribute [local instance] HasDerivedCategory.standard
variable {I : Type} [Category.{0} I] {V : W ⥤ S × J ⥤ ChainAlgebra R}
variable {F : I ⥤ S × J ⥤ ChainAlgebra R}
variable (T : Total (Rows.together V)) (k : I ⥤ W)
local notation "K" => nerveMap (CategoryTheory.Functor.prod k (𝟭 S))
local notation "δ" => Rows.derived R S J

section

private theorem family_pull :
    family (Rows.together V) ≫ (MonoidalClosed.pre K).app (D₀).obj =
      family (Rows.together (k ⋙ V)) := by
  rw [CechLimit.family, curry_pre_app]
  rfl

end

/-- Restrict the limiting cones and their universal property. -/
@[expose] def pullTotal (h : k ⋙ V = F) : Total (Rows.together F) where
  cone := T.cone ≫ (MonoidalClosed.pre K).app _
  along := by rw [← Category.assoc, T.along, family_pull, h]
  limits s := by
    rw [Category.assoc, pre_eval]
    exact T.limits _

theorem pullTotal_functor (h : k ⋙ V = F) : (pullTotal T k h).functor = K ≫ T.functor := by
  refine (Equiv.eq_symm_apply _).mp ((apex_comp T.cone _).trans ?_)
  exact (congrArg _ T.at_apex.symm).trans (pre_app_app_ihomObj₀Equiv_symm _ _)

theorem pullTotal_row (h : k ⋙ V = F) (i : I) : Rows.row (pullTotal T k h) i = Rows.row T (k.obj i) := by
  have e : (Rows.insertRow I S).obj i ⋙ k.prod (𝟭 S) =
      (Rows.insertRow W S).obj (k.obj i) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro a b f
    change (k.map (𝟙 i) ×ₘ f) = 𝟙 _ ≫ (𝟙 (k.obj i) ×ₘ f) ≫ 𝟙 _
    rw [k.map_id, Category.id_comp, Category.comp_id]
  rw [Rows.row, pullTotal_functor]
  exact congrArg (fun a => nerveMap a ≫ T.functor) e

theorem pullTotal_values (h : k ⋙ V = F) :
    curry.obj (pullTotal T k h).values = k ⋙ curry.obj T.values := by
  rw [Total.values, pullTotal_functor, read_pre]
  refine CategoryTheory.Functor.ext (fun i => ?_) ?_
  · refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro a b f
    change T.values.map (k.map (𝟙 i) ×ₘ f) = 𝟙 _ ≫ T.values.map (𝟙 (k.obj i) ×ₘ f) ≫ 𝟙 _
    rw [k.map_id, Category.id_comp, Category.comp_id]
  · intro i j f
    refine NatTrans.ext (funext fun s => ?_)
    erw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app, eqToHom_refl,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- Keep the given simultaneous markings. -/
@[expose] def pullMarks (h : k ⋙ V = F) (m : curry.obj T.values ≅ V ⋙ δ) :
    curry.obj (pullTotal T k h).values ≅ F ⋙ δ :=
  eqToIso (pullTotal_values T k h) ≪≫ isoWhiskerLeft k m ≪≫
    isoWhiskerRight (eqToIso h) (δ)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
