module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsThetaUnit
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsComparison

/-!
# Unconditional unit-class preservation for `completionTheta`

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204; Lemma II.3.3.3.1, p. 179.
Using the additive characterizing equations landed in `UncompletedSiteCompletion`,
`completionTheta` equals `thetaModel` and `qSingleIso` equals `zeroIso`, discharging
`ThetaUnit` unconditionally for every Adams twist `k` and every smooth scheme `X`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open CategoryTheory AlgebraicGeometry
open Masullo.PartII.Chapter2 UncompletedSiteCompletion StringCobar CompletedSupplements

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] restrictSheaf_preservesFiniteLimits restrictSheaf_preservesFiniteColimits

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- `qSingleIso` agrees with `zeroIso` under the standard derived category. -/
theorem qSingleIso_eq_zeroIso {C : Type*} [Category* C] [Abelian C] (M : C) :
    qSingleIso M = zeroIso M :=
  qSingleIso_def M

/-- `completionTheta` agrees with `thetaModel` on the nose. -/
theorem completionTheta_eq_thetaModel : completionTheta f N k = thetaModel f N k := by
  have h1 : structureIncl f N k = ObjectProperty.homMk
      ((CochainComplex.singleFunctor _ 0).map (completionSheafMap f N k)) := structureIncl_def f N k
  have h2 : (restrictSingleIso f N k (completedSheaf f N k)).hom =
      (zeroIso ((restrictSheaf f N k).obj (completedSheaf f N k))).hom ≫
        ((restrictSheaf f N k).mapDerivedCategoryPlusObjSingleIso (completedSheaf f N k)).inv ≫
        (restrictSheaf f N k).mapDerivedCategoryPlus.map (zeroIso (completedSheaf f N k)).inv := by
    rw [restrictSingleIso_def, qSingleIso_eq_zeroIso, qSingleIso_eq_zeroIso]; rfl
  have h3 : derivedSectionsRestrict f N k =
      Stacks.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso
        (restrictSheaf f N k) (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A)))
        (globalSections (AdicCompletion G.I A) (EtaleChart.topology f N k))
        (globalSections A (EtaleChart.topology f N k))
        (sectionsScalars (EtaleChart.topology f N k))
        (fun I _ => restrictSheaf_rightAcyclic f N k I) := by
    rw [derivedSectionsRestrict_def, sectionsRestrictIso_def]; rfl
  rw [completionTheta_def, h1, h2, h3]; rfl

/-- Paper: Complete, Theorem II.3.7.1.2, p. 202. Unconditional preservation of the unit class
by `completionTheta : RΓ(𝒪_fac) ⟶ res RΓ(𝒪̂_P)`. -/
theorem thetaUnit : ThetaUnit f N k :=
  thetaUnit_of_model f N k (completionTheta_eq_thetaModel f N k) (qSingleIso_eq_zeroIso _)

/-- Paper: Complete, Theorem II.3.7.1.2, p. 202. Unconditional preservation of the unit class
by the adjoint completion map `completionMap`. -/
theorem extendedUnit_completion_unconditional :
    extendedUnit f N k ≫ completionMap f N k = completedUnit f N k :=
  extendedUnit_completion f N k (thetaUnit f N k)

end Masullo.ADIV.PrimewiseComparisonUncompleted
