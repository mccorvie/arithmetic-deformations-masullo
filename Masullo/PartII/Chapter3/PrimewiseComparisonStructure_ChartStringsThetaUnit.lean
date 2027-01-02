module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsTheta

/-!
# The unit class under the completion map

Complete, Theorem II.3.7.1.2, p. 202 (setup). The completion map `RΓ(O_fac) → RΓ(Ô_P)` preserves the
unit classes. The definitions `completionTheta` and `qSingleIso` cannot be unfolded outside their
module, so the result is proved for the same map written as an instance of `sectionsMap`
(`thetaModel_unit`), and transferred along the two defining equations (`thetaUnit_of_model`).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 UncompletedSiteCompletion StringCobar CompletedSupplements
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] restrictSheaf_preservesFiniteLimits restrictSheaf_preservesFiniteColimits

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The map `RΓ(O_fac) → RΓ(Ô_P)` of derived global
sections induced by the completion map `O_fac → Ô_P` of sheaves, as an instance of
`sectionsMap`. -/
@[expose] def thetaModel : siteCohomology f N k ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A))).mapDerivedCategoryPlus.obj
      (completedSiteCohomology f N k) :=
  @sectionsMap A (AdicCompletion G.I A) _ _ _ _ _ _ (EtaleChart.topology f N k) inferInstance
    (instAdditiveRestrictSheaf f N k) (restrictSheaf_preservesFiniteLimits f N k)
    (restrictSheaf_preservesFiniteColimits f N k)
    (completedSheaf f N k) (EtaleChart.structureSheaf f N k) (completionSheafMap f N k)
    (fun I _ => restrictSheaf_rightAcyclic f N k I)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The map `thetaModel` preserves the unit
classes. The unit class of `C_A(X)` is written with `zeroIso` in place of `qSingleIso`. -/
theorem thetaModel_unit : siteUnit f N k ≫ DerivedCategory.Plus.ι.map (thetaModel f N k) =
    baseClass A (AdicCompletion G.I A) ≫ (restrictAdic G).map
      ((DerivedCategory.Plus.singleFunctorιIso (ModuleCat.{u} (AdicCompletion G.I A)) 0).inv.app
          (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A)) ≫
        DerivedCategory.Plus.ι.map
          ((zeroIso (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A))).inv ≫
            completedUnitClass f N k)) :=
  @sectionsMap_unit A (AdicCompletion G.I A) _ _ _ _ _ _ (EtaleChart.topology f N k) inferInstance
    (instAdditiveRestrictSheaf f N k) (restrictSheaf_preservesFiniteLimits f N k)
    (restrictSheaf_preservesFiniteColimits f N k)
    (completedSheaf f N k) (EtaleChart.structureSheaf f N k) (completionSheafMap f N k)
    (fun I _ => restrictSheaf_rightAcyclic f N k I)
    (chartUnitFamily (levelFunctor f N k)) (chartUnitFamily_naturality (levelFunctor f N k))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The completion map preserves the unit
classes, given the defining equations of `completionTheta` and `qSingleIso`. Both equations hold by
`rfl` where the two definitions can be unfolded, that is in `UncompletedSiteCompletion`. -/
theorem thetaUnit_of_model (h : completionTheta f N k = thetaModel f N k)
    (hq : qSingleIso (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A)) =
      zeroIso (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A))) : ThetaUnit f N k := by
  unfold ThetaUnit completedUnit
  rw [h, hq]
  exact thetaModel_unit f N k

end Masullo.ADIV.PrimewiseComparisonUncompleted
