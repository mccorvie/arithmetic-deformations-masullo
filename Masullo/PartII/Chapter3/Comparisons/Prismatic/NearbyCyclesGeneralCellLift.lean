module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralCellExtension
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChartCriterion

/-!
# A complete cell lifts analytic covering sieves
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter

open AdicConstants

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)
variable {W D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    [TauCeti.IsCell p W] [TauCeti.IsCell p D] {X Y Z : PadicFormalTarget P}

open TauCeti

theorem lift_over_chart (w : Sp W ⟶ X) {U Y : AdicEt (eta X)} (f : Y ⟶ U)
    (x : model w ⟶ (inclusion X).obj U)
    (a : W ⟶ D) (ha : Function.Injective a.hom) (hl : IsLocalHom a.hom)
    (z : Sp D ⟶ ((adicModel X).obj Y).left)
    (e : z ≫ ((adicModel X).map f).left = sp a ≫ x.down.left) :
    ∃ y, y ≫ (inclusion X).map f = x := by
  have hx : x.down.left ≫ ((adicModel X).obj U).hom = w := Over.w x.down
  have he : z ≫ ((adicModel X).obj Y).hom = sp a ≫ w := by
    rw [← Over.w ((adicModel X).map f), ← assoc, e]
    exact (assoc _ _ _).trans (congrArg (sp a ≫ ·) hx)
  obtain ⟨t, ht, hz⟩ := chart_descends Y W D a ha hl w z he
  refine ⟨ULift.up (Over.homMk t ht), ULift.ext (Over.OverMorphism.ext ?_)⟩
  have H : sp a ≫ t ≫ ((adicModel X).map f).left = sp a ≫ x.down.left := by
    rw [← assoc, hz, e]
  exact cell_cancel (A := (ULift.down U.unop).obj.obj) a ha H

theorem cell_lifts (w : Sp W ⟶ X) (hr : Refines (inclusion X) (model w)) :
    Lifts (inclusion X) (JAdic (eta X)) (model w) := by
  have : IsDomain W := IsCell.toIsDomain (p := p)
  have : ValuationRing W := IsCell.toValuationRing (p := p)
  apply hr.lifts
  intro U S hS x
  obtain ⟨v, hv⟩ := models_map_surjective (P := P) (S := (ULift.down U.unop).obj.obj)
    (cell_plus p W).1 x.down.left
  obtain ⟨Y, f, hf, L, c, d, r, e, y, hi, hl, hs, he⟩ :=
    hS W (IsCell.p_ne_zero (p := p)) (IsCell.not_isUnit_p (p := p))
      (cell_plus p W).1.toIsHausdorff v.hom.toRingHom
  obtain ⟨D, cD, a, z, ha, hL, hz⟩ := extend_point f.unop.down.hom.hom v e y hi hl he
  refine ⟨Y, f, hf, lift_over_chart w f x a ha hL (sp z) ?_⟩
  rw [adicModel_map_left, ← hv]
  exact (sp_comp _ _).symm.trans ((congrArg (fun l => sp l) hz).trans (sp_comp _ _))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
