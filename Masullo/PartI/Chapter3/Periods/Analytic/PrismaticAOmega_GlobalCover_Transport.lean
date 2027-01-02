module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Rigid

/-!
# Transport of completed Witt sections on a chart

Paper: Complete I.3.5.3.2, pp. 103–104. Compare the rigid map from a smooth model with the
chosen affine presentation and transport the completed Witt comparison along this
identification.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover.Chart

open CategoryTheory Limits Opposite TauCeti
open Masullo.ADII Masullo.Complete.BettiLattices
open Analytification AnalyticSite ProEtale PrincipalOpens GlobalComparison PullbackClosure
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {R T : smoothZ.FullSubcategory}
  (A : Chart Y R) (D : QIntegralModel c Y)

local notation "M" => smoothModel c R
local notation "N" => QIntegralModel.atlas D
local notation "j" => model A D
local notation "hj" => model_over A D

open FixedCech DirectComparison.Refinement FormalLeg.PushComposition ProperPullback PullbackFinal
open ConstantsAssembly Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard frameGrothendieck towerLimitAdditive
  completeTowerInjectives
attribute [local instance 10000] directSheafify

local notation "B" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology (ModelCover.rigid N) (rigid_analytic N)
local notation "K" => ProEtale.analyticTopology (ModelCover.rigid M) (rigid_analytic M)
local notation "L" => ProEtale.analyticTopology (affineGeneric c R)
  (affineGeneric_isLocallyNoetherianAnalytic c R)
local notation "m" => embed A D
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c R
local notation "b" => affineGenericScalars c R
local notation "a" => Specialization.scalars N
local notation "f" => formalMap M N j hj
local notation "u" => proChange m (rigid_analytic N) hn
local notation "w" => wittModuleChange c m (rigid_analytic N) hn a b (embed_scalars A D)
local notation "U" => Functor.sheafPushforwardContinuous u (ModuleCat B : Type 2) J L

/-- The pullback of analytic period sections along the model map. -/
@[expose] def periodChange :
    (RΓ J B).obj (formalPeriodComplex c N) ⟶ (RΓ K B).obj (formalPeriodComplex c M) :=
  sectionsMap J K B (proChange (X := ModelCover.rigid N) (Y := ModelCover.rigid M)
    f (rigid_analytic N) (rigid_analytic M)) (formalPeriodComplex_pullback c M N j hj)

theorem completed_triangle :
    completedWittMap c f (rigid_analytic N) (rigid_analytic M) a
      (Specialization.scalars M) (formalMap_scalars c M N j hj) =
    completedWittMap c m (rigid_analytic N) hn a b (embed_scalars A D) ≫
      completedWittMap c (smoothModelRigidIso c R).hom hn (rigid_analytic M)
        b (Specialization.scalars M) (smoothModelRigidIso_scalars c R) := by
  apply completedWittMap_comp
  unfold embed
  exact Iso.hom_inv_id_assoc _ _

private theorem sectionPaste {C : Type*} [Category* C]
    {P Q T U₁ V W X₀ : C} {r : P ⟶ Q} {s : Q ⟶ T} {l : P ⟶ U₁} {g : U₁ ⟶ T}
    {e : T ⟶ X₀} [Mono e] {i : Q ⟶ V} {k : U₁ ⟶ W} {u₁ : V ⟶ X₀}
    {w₁ : W ⟶ V} {t : W ⟶ X₀} {z : P ⟶ W}
    (a₁ : r ≫ i = z ≫ w₁) (a₂ : s ≫ e = i ≫ u₁)
    (a₃ : g ≫ e = k ≫ t) (a₄ : l ≫ k = z) (a₅ : t = w₁ ≫ u₁) : r ≫ s = l ≫ g := by
  rw [← cancel_mono e, Category.assoc, a₂, ← Category.assoc, a₁, Category.assoc,
    Category.assoc l, a₃, ← Category.assoc l, a₄, a₅]

theorem change_completion :
    sectionsMap J L B u (singlePush U w) ≫ completeToModel c R =
      (RΓ J B).map (completionUnit J B p.val (formalPeriodModule c N)) ≫ periodChange A D := by
  have h := sections_completion_unit J L B u p.val w
  have e := formal_completed_witt c M N j hj
  have hw : completionUnit J B p.val (formalPeriodModule c N) ≫
      eqToHom (formalPeriodComplex_completion c N) = unitModel p.val (formalPeriodModule c N) :=
    completion_factor_model J B p.val (formalPeriodModule c N)
  have hw₀ := ((RΓ J B).map_comp _ _).symm.trans (congrArg (RΓ J B).map hw)
  exact sectionPaste h (completeToModel_completed_witt c R) e hw₀ (completed_triangle A D)

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover.Chart
