module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittPullback
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Coefficients

/-!
# Pulling the integral sections of a pro-object through a change of base

Paper: Complete I.3.5.3.1–2, pp. 102–104. Evaluate the actual integral pullback
on the colimit presentation by finite stages.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite TauCeti ProEtale
open AnalyticSite AnalyticEtale

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)
local notation "S" h:max => ProEtale.analyticData X h
local notation "S'" h:max => ProEtale.analyticData Y h
local notation "Γ" => analyticPlus X
local notation "Γ'" => analyticPlus Y
local notation "I" h:max => integralPresheaf (S h) Γ
local notation "I'" h:max => integralPresheaf (S' h) Γ'

theorem sectionLeg_mapped (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (Z : AnalyticProEtale X hX)
    (A : Stages Z.obj ℕᵒᵖ) (n : ℕ) :
    sectionLeg («S» := S hX) («Y» := Z) A Γ n ≫ (integralChange m hX hY).app (op Z) =
      (chartSectionsChange m hY).app (op (A.F.obj (op n))) ≫
      sectionLeg («S» := S' hY) («Y» := (proChange m hX hY).obj Z)
        (mappedStages (baseChange m hY) A) Γ' n := by
  letI := finiteLimits hX
  letI := finiteLimits hY
  let V := A.F.obj (op n)
  let f : Z ⟶ (ν (S hX)).obj V := ObjectProperty.homMk (A.π.app (op n))
  have e : sectionLeg («S» := S hX) («Y» := Z) A Γ n =
      (Pro.atConstant (Γ).rightOp V).unop ≫ (I hX).map f.op := by
    erw [sectionLeg_def, unop_comp]
    rfl
  erw [e, Category.assoc]
  have h := (integralChange m hX hY).naturality f.op
  erw [h, ← Category.assoc, integralChange_constant, Category.assoc, Category.assoc,
    sectionLeg_def, unop_comp]
  refine congrArg (_ ≫ ·) ?_
  refine congrArg (_ ≫ ·) ?_
  have hm : (mappedStages (baseChange m hY) A).π.app (op n) =
      (Pro.map (baseChange m hY)).map (A.π.app (op n)) ≫
        Pro.atConstant (baseChange m hY ⋙ constPro _) V :=
    congrArg ((Pro.map (baseChange m hY)).map (A.π.app (op n)) ≫ ·)
      (Pro.mapConst_hom_app (baseChange m hY) V)
  erw [hm]
  exact congrArg Quiver.Hom.unop ((Pro.extend (Γ').rightOp).map_comp
      ((Pro.map (baseChange m hY)).map (A.π.app (op n)))
      (Pro.atConstant (baseChange m hY ⋙ constPro _) V)).symm

end Masullo.Foundations.PrismaticSite.AOmega
