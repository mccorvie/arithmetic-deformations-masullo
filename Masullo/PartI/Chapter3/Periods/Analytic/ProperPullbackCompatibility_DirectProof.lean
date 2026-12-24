module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_LocalizedDirect
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_DirectProof_Imports

/-!
# Pullback compatibility for proper models

Paper: Complete, Theorem I.3.5.3.2, pp. 103–104, equation (I.3.5.3.6).
Pass the two naturality squares to cohomology and paste them through
specialization on the chosen integral models.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open AOmega.ProperPullback AOmega.ConstantsAssembly
open AlgebraicGeometry (IsProper)
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 10000] directSheafify

attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

private theorem mapSquare {C D : Type*} [Category* C] [Category* D]
    {W X Y Z : C} (F : C ⥤ D) {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {e : Y ⟶ Z}
    (h : a ≫ b = c ≫ e) : F.map a ≫ F.map b = F.map c ≫ F.map e := by
  rw [← F.map_comp, h, F.map_comp]

/-- Paper: Complete, Theorem I.3.5.3.2, pp. 103–104. The localized
comparison commutes with pullback between proper smooth models. -/
theorem properPullbackCompatibility_direct {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime]
    (d : PeriodData N p) : ProperPullbackCompatibility d := by
  apply properPullbackCompatibility_of_witt_classes d
  intro X Y u v hX hY f i _
  have : IsProper (integralModel d X.hom u hX).a := properStructure d X.hom hX
  have : IsProper (integralModel d Y.hom v hY).a := properStructure d Y.hom hY
  let D := (integralModel d X.hom u hX).atlas
  let E := (integralModel d Y.hom v hY).atlas
  let S := Localization.Away (periodMu (cyclo d))
  let H := DerivedCategory.homologyFunctor (ModuleCat.{1} S) i
  let L := localizeModules (periodMu (cyclo d)) S
  exact wittClass_natural_of_factors (cyclo d) D E (modelMap d f) (modelMap_over d f) i
    (mapSquare H (removeFormalEta_natural (cyclo d) D E (modelMap d f) (modelMap_over d f)))
    (mapSquare H (mapSquare L
      (completedToWitt_natural (cyclo d) D E (modelMap d f) (modelMap_over d f))))

end Masullo.Complete.BettiLattices.ProperBetaBMS57
