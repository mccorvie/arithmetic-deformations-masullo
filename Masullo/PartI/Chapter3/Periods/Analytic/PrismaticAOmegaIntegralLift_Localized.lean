module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaTransportPairs

/-!
# Comparison after localization

Paper: Complete I.3.5.3.1, p. 102 and A.7.6.11, p. 595. On inverting the parameter, removing
décalage from the lift recovers the original map with the prescribed power convention.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Masullo.ADI.Scholze
variable {R : Type} [CommRing R] {c : R}


open DerivedCategory GlobalComparison InvertMu DirectComparison DirectComparison.UniverseChange
attribute [local instance] HasDerivedCategory.standard

variable {X K : CochainComplex (ModuleCat.{0} R) ℤ}

theorem remove_lift {f : X ⟶ K} (h : Data c f) :
    (invertMu (ULift.up.{1} c)).map
      ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (Q.map h.lift) ≫
        (raisePair c K).hom) ≫
      (removeEta (ULift.up.{1} c)).hom.app
        ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj (Q.obj K)) =
      (invertMu (ULift.up.{1} c)).map
        ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (Q.map f)) := by
  let ρ := moduleLEtaResolve c ≪≫ moduleLEtaFactors c
  let u : Q.obj X ⟶ Q.obj ((leta c).obj K) := Q.map h.lift ≫ ρ.inv.app K
  have hu : u ≫ ρ.hom.app K = Q.map h.lift := by
    unfold u
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have E := lifted_comparison c h.lift f u hu h.negative h.realizes
  unfold u at E
  erw [(ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map_comp, Category.assoc] at E
  exact E

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
