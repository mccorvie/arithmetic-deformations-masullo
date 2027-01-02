module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Unit
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Completion
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedSquareCommShift

/-!
# The comparison from Witt sections to a model

Reduction modulo p makes the completion unit invertible. This leaves
transport along the rigid isomorphism of the model as a separate map.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti GlobalComparison
open AnalyticSite Analytification AnalyticEtale ConstantsArrow ModMuBypass
open Masullo.ADIV.PrimeComparison.FiniteFixed
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 2000] frameSheafify frameGrothendieck

section

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (R : Type 1) [CommRing R]

/-- On any site the canonical unit induces an equivalence modulo p on derived sections. -/
theorem completionUnit_modP (p : ℕ) (X : Sheaf J (ModuleCat.{1} R)) :
    IsIso ((derivedReduction p).map ((RΓ J R).map (completionUnit J R p X))) := by
  have := completeTowerInjectives J R
  have := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
  let V := RΓ J R ⋙ derivedReduction p
  change IsIso (V.map _)
  rw [← isIso_comp_right_iff _ (V.map (eqToHom (completeDerived_eq J R p X))),
    ← V.map_comp, completionUnit_factor]
  dsimp only [V, Functor.comp_map]
  rw [RΓ_def]
  exact reduce_unit _ p X (toKoszul p X) (toKoszul_hom p X)

end

open Masullo.ADI.Scholze
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

/-- Invertibility of transport modulo p suffices to remove the entire
completion and model-change step from the Čech comparison. -/
theorem completeToModel_modP
    (h : IsIso ((derivedReduction p.val).map (rigidPeriodTransport c E))) :
    IsIso ((derivedReduction p.val).map (completeToModel c E)) := by
  let V := RΓ (ProEtale.analyticTopology (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E)) (ULift.{1} (Ainf c)) ⋙
      derivedReduction p.val
  let X := analyticPeriodModule c (affineGenericScalars c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E)
  have hi : IsIso (V.map (completionUnit _ _ p.val X)) := completionUnit_modP _ _ _ _
  rw [completeToModel_factor, Functor.map_comp]
  refine IsIso.comp_isIso' ?_ h
  let H := (analyticPeriodComplex_eq c (affineGenericScalars c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E)).symm
  change IsIso (V.map (completionUnit _ _ p.val X ≫ eqToHom H))
  rw [V.map_comp]
  exact IsIso.comp_isIso' hi (V.map_isIso _)

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
