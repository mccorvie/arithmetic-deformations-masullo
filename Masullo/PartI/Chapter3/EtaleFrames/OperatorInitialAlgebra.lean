module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitialCover
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulDetected_Marked

/-!
# Integral algebra comparisons on marked and unmarked charts

Paper: Complete I.3.5.3.1, pp. 102–103. The same geometric covering
theorem supplies both the Kummer and formal criteria. The comparison
on diagrams includes the terminal object for empty completions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory CategoryTheory.MonoidalClosed OperatorDescent
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "D₀" => TotalLoc.derivedAlgebras (CommRingCat.of (Ainf c))
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

namespace Marked

open Masullo.ADII.Scholze Masullo.ADII.Higher AlgebraRoof.Family
open AlgebraRoof OperatorSingleton NormalizedLimit
open Masullo.ADI.Scholze BEDecalage.Residue
open DirectComparison.Starred.Frame.Labelled GlobalComparison
attribute [local instance] good modelNonunit SplitEnvelope.frameEnvelopes frameModelNonunit

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Principal Mayer–Vietoris
holds for the formal model of every marked chart. -/
theorem formalCriteria : ∀ M : Marked c, formalCriterion c M :=
  fun M ↦ formalCriterion_of_cover c M (coverCriterion c M)

/-- The specified Kummer map is a quasi-isomorphism on every enlarged chart. -/
theorem kummer_quasiIso (M : Marked c) :
    QuasiIso (IntegralLift.kummer c M.frame M.units) :=
  kummer_of_covers c M (coverCriterion c M)

theorem wittTest (M : Marked c) : WittTest c M :=
  witt_of_covers c M (coverCriterion c M)

/-- The integral edge is an equivalence of diagrams of derived algebras. -/
theorem integral_equivalence : (integral c).IsEquivalence :=
  integral_of_covers c (coverCriterion c)

theorem chartComparison_isIso : IsIso (chartComparison c) :=
  chart_isIso_of_covers c (coverCriterion c)

theorem targetComparison_isIso : IsIso (targetComparison c) :=
  target_isIso c (coverCriterion c) (formalCriteria c)

theorem integralModules_isIso : IsIso (integralModules c) :=
  modules_isIso c (integral_equivalence c)

/-- Forgetting the algebra structure recovers the prescribed marked comparison. -/
theorem markedComparison :
    (integral c).IsEquivalence ∧ IsIso (targetComparison c) ∧
      (sourceComparison c).hom ≫ integralModules c ≫ targetComparison c = chartComparison c :=
  marked_algebra_comparison c (coverCriterion c) (formalCriteria c)

local notation "pr" => forgetLists c

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The descended algebra equivalence
on nonempty charts has both specified identifications and realizes the unmarked map. -/
theorem unmarkedAlgebras :
    ∃ (A B : nerve (Unmarked c) ⟶ (D₀).obj) (z : Edge pt(A) pt(B)),
      z.IsEquivalence ∧
      Equivalent _ (Strings.arrows (F := markedSource c) (G := markedTarget c) (integral c))
        (nerveMap (pr) ≫ Strings.arrows z) ∧
      ∃ (i : Arrow.mk (integralModules c) ≅ Arrow.mk (Functor.whiskerLeft (pr) (comparison c z)))
      (l : Unmarked.baseFunctor c ⋙ qSections (.period c) ≅ modules c A)
      (m : modules c B ≅ Unmarked.baseFunctor c ⋙ IntegralLift.formalFunctor c),
      l.hom ≫ comparison c z ≫ m.hom = unmarkedComparison c ∧
      Functor.whiskerLeft (pr) l.hom = (sourceComparison c).hom ≫ i.hom.left ∧
      Functor.whiskerLeft (pr) m.hom = i.inv.right ≫ targetComparison c :=
  unmarked_algebra_comparison c (coverCriterion c) (formalCriteria c)

theorem unmarkedComparison_isIso : IsIso (unmarkedComparison c) := by
  obtain ⟨A, B, z, hz, _, _, l, m, eq, _⟩ := unmarkedAlgebras c
  have := Strings.readMap_iso z hz
  have hc : IsIso (comparison c z) := (Functor.isoWhiskerRight
    (asIso (Strings.readMap z)) (readModules c)).isIso_hom
  rw [← eq]
  exact IsIso.comp_isIso' l.isIso_hom (IsIso.comp_isIso' hc m.isIso_hom)

namespace Boundary

theorem integral_equivalence : (integral c).IsEquivalence :=
  (integral_iff c).mpr (Marked.integral_equivalence c)

theorem targetMap_isIso : IsIso (targetMap c) :=
  target_isIso c (targetComparison_isIso c)

/-- The integral section map including all boundary arrows is invertible. -/
theorem sectionMap_isIso : IsIso (sectionMap c) := by
  obtain ⟨A, B, z, hz, _, _, l, m, eq, _⟩ :=
    algebra_comparison c (coverCriterion c) (formalCriteria c)
  have := Strings.readMap_iso z hz
  have hc : IsIso (comparison c z) := (Functor.isoWhiskerRight
    (asIso (Strings.readMap z)) (readModules c)).isIso_hom
  rw [← eq]
  exact IsIso.comp_isIso' l.isIso_hom (IsIso.comp_isIso' hc m.isIso_hom)

end Boundary

end Marked

namespace SmallCharts

open Marked.Boundary
local notation "pr" => WithTerminal.map (Marked.forgetLists c)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. One algebra comparison with its
two specified markings restricts to every diagram of very small rings. -/
theorem allDiagrams :
    ∃ (A B : nerve (WithTerminal (Unmarked c)) ⟶ (D₀).obj) (z : Edge pt(A) pt(B)),
      z.IsEquivalence ∧
      Equivalent _ (Strings.arrows (F := sourceAlg c) (G := targetAlg c) (Marked.Boundary.integral c))
        (nerveMap (pr) ≫ Strings.arrows z) ∧
      ∃ (i : Arrow.mk (integralModules c) ≅
        Arrow.mk (Functor.whiskerLeft (pr) (Marked.Boundary.comparison c z)))
      (l : qFamily c ≅ modules c A)
      (m : modules c B ≅ formalFamily c),
      l.hom ≫ Marked.Boundary.comparison c z ≫ m.hom = sectionMap c ∧
      Functor.whiskerLeft (pr) l.hom = sourceMap c ≫ i.hom.left ∧
      Functor.whiskerLeft (pr) m.hom = i.inv.right ≫ targetMap c ∧
      ∀ (I : Type 1) [SmallCategory I] (W : I ⥤ smoothZ.FullSubcategory)
        (K : ∀ i, VerySmallFrame (W.obj i).obj), OnDiagram c W K z l m :=
  all_small c (Marked.coverCriterion c) (Marked.formalCriteria c)

/-- On an arbitrary diagram the named family itself is an isomorphism. -/
theorem family_isIso {I : Type 1} [SmallCategory I] (W : I ⥤ smoothZ.FullSubcategory)
    (K : ∀ i, VerySmallFrame (W.obj i).obj) : IsIso (IntegralLift.family c W K) := by
  have := sectionMap_isIso c
  rw [← geometric_comparison c W K]
  exact IsIso.comp_isIso' (qIso c W K).isIso_hom (IsIso.comp_isIso'
    (Functor.isoWhiskerLeft (collapse c W K) (asIso (sectionMap c))).isIso_hom
    (formalIso c W K).isIso_inv)

end SmallCharts

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
