module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerEvaluation_Natural
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Charts
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Level

/-!
# The canonical crystalline comparison on a smooth scheme

Paper: Complete Theorem II.3.8.2.1, p. 208. The inverse of evaluation on the ordinary
PD thickenings gives the comparison on coherent towers. Taking its derived limit gives
an equivalence on the marked sections on X, natural for label-preserving changes.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian

open Marked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
open Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))


variable [Smooth f]
local notation "Charts" => chartEvaluation p N f

local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Every extension of evaluation on the
actual PD thickenings gives a quasi-isomorphism at precision n+1. -/
theorem cechAlexander_quasiIso {n : ℕ}
    {L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))} (y : FibreExtension Charts n L) :
    QuasiIso (cechAlexander y) := by
  let := crystallineBaseAlgebra p N
  let e := (chartEvaluation p N f).functionsIso
  have he : IsIso e.inv := e.isIso_inv
  exact level_quasi (T := (chartEvaluation p N f).thickenings) (n := n)
    (Z := (pdPrecision p N f).positiveTower)
    (ChartThickening.finiteThickeningsIso p N f n) e.inv (resolution p γ special) L
    (chartEvaluation p N f).affine (chartEvaluation p N f).reaches (chart_isIso p N f n)
    (fun M _ => chart_acyclic p N f n M) y.map y.extends_unit

variable (p N f) in
/-- The finite Čech–Alexander test holds at every precision on X. -/
theorem cechAt (n : ℕ) : CechAt p N f n := by
  let L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
    ModuleCat.restrictScalars (red (n+1))) := InjectiveResolution.of _
  obtain ⟨y⟩ := fibreExtension_nonempty Charts n L
  exact ⟨L, y, cechAlexander_quasiIso y⟩

section Towers

variable (J : InjectiveResolution (pdPrecision p N f).positiveTower) (R : FibreResolution p N f)

/-- Evaluation on the diagonal charts is an isomorphism in the derived category of towers. -/
theorem chartMap_isIso : IsIso (chartMap J R) :=
  (chartMap_isIso_iff J R).mpr (cechAt p N f)

/-- The comparison on towers, with inverse given by evaluation. -/
@[expose] def crystallineTowerIso : coherentPlus J ≅ fibreTower R :=
  letI := chartMap_isIso J R
  (asIso (chartMap J R)).symm

theorem crystallineTowerIso_inv : (crystallineTowerIso J R).inv = chartMap J R :=
  chartComparison_inv J R (cechAt p N f)

/-- The derived limit of ordinary PD sections on X computes the crystalline sections
of its untwisted special fibre. -/
@[expose] def pdCrystallineIso :
    letI := crystallineBaseAlgebra p N
    coherentLimit J ≅ crystallineSections p γ special (Ideal.mem_span_singleton_self _) :=
  letI := crystallineBaseAlgebra p N
  Plus.ι.mapIso ((towerLimit (ModuleCat.{u+1} S)).mapIso (crystallineTowerIso J R)) ≪≫
    (siteLimitIso R).symm

end Towers

variable {M M₂ : MarkedFamily p N f} (K : InjectiveResolution M.fibreModules)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical crystalline equivalence on
X in the marked model of the reduced Adams diagonals, over S. -/
@[expose] def canonicalCrystallineIso :
    letI := crystallineBaseAlgebra p N
    M.sections K ≅ crystallineSections p γ special (Ideal.mem_span_singleton_self _) :=
  M.chartSections K (cechAt p N f)

/-- The marked comparison is induced by the coherent PD comparison, before passage
to the individual precision projections. -/
theorem canonicalCrystallineIso_factor :
    (canonicalCrystallineIso K).hom =
      (M.sectionsIso K (standardChartResolution p N f)).hom ≫
        (pdCrystallineIso (standardChartResolution p N f) (standardFibreResolution p N f)).hom :=
  Category.assoc _ _ _

/-- The comparison on X is natural under changes of marked family and resolution. -/
theorem canonicalCrystallineIso_natural
    {a : M.algebras ⟶ M₂.algebras} (ha : MarkedFamily.KeepsLabels a)
    {L : InjectiveResolution M₂.fibreModules}
    (x : InjectiveResolution.Hom K L (MarkedFamily.fibreModuleMap a)) :
    largeMap x ≫ (canonicalCrystallineIso L).hom = (canonicalCrystallineIso K).hom :=
  MarkedFamily.chartSections_natural K (cechAt p N f) ha x

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. At every precision the canonical
equivalence cancels the strict Čech–Alexander map, giving precisely reduction of
the marked sections followed by the finite PD identification. -/
theorem canonicalCrystallineIso_precision (n : ℕ)
    (L : InjectiveResolution (M.quotientModules (n+1))) (H : InjectiveResolution (PD (n+1)))
    {T : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))} (y : FibreExtension Charts n T) :
    letI := crystallineBaseAlgebra p N
    (canonicalCrystallineIso K).hom ≫ leg p γ special n ≫
      (finiteComplexIso p γ special n).hom ≫ Q.map (cechAlexander y) ≫
        (restrictedLevelIso (red (n+1)) T H).hom =
      M.sectionLeg n K L ≫ (res (red (n+1))).map (M.levelSectionIso n L H).hom :=
  MarkedFamily.chartSections_precision K (cechAt p N f) n L H y

end Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian
