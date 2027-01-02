module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_Family
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The single diagram of framed q-PD envelopes

Paper: Complete I.3.5.3.1, pp. 102–103. Spread one resolution over all
the actual slots before passing to any limits.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal

namespace Frames

open DerivedCategory PointResolution Masullo.ADII ToricNerve

variable {I : Type} [SmallCategory I] (P : Frames I)
local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "F(" i ")" => CategoryTheory.Functor.obj (qPoints b)
  (op (CategoryTheory.Functor.obj (Frames.rings P) i))
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)


open AlgebraicTopology ChartSite.NormalizedLimit
open Masullo.Foundations.PrismaticSite.CoherentLimit

local notation "Mw" => (ModuleCat W : Type 2)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

/-! ### The restricted resolution as a single complex of diagrams -/

/-- Spread a coefficient diagram on tests over all small envelopes at once. -/
@[expose] def spread : (AsSmall.{1} (QTest b) ⥤ M) ⥤ (Δ₁ ⥤ I ⥤ M) :=
  Functor.whiskeringRight I (AsSmall.{1} (QTest b)) M ⋙
    (Functor.whiskeringLeft Δ₁ (I ⥤ (AsSmall.{1} (QTest b))) (I ⥤ M)).obj (P.testFamily c).flip

/-- Spreading is additive since every component is an evaluation. -/
theorem spreadAdditive : (P.spread c).Additive where
  map_add := by
    intros
    rfl

attribute [local instance] spreadAdditive

/-- The small nerve modules, raised to the universe of the site. -/
@[expose] def raisedNerves : Δ₁ ⥤ I ⥤ M := (P.spread c).obj (AsSmall.down ⋙ N)

/-- The restriction of the single resolution to all the small envelopes. -/
@[expose] def restrictedAll : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) :=
  (P.spread c).mapCochainComplexPlus.obj (PointResolution.model N)

section Spread

private theorem spread_quasiIso {K L : CochainComplex (AsSmall.{1} (QTest b) ⥤ M) ℤ} (φ : K ⟶ L)
    (hφ : QuasiIso φ) :
    QuasiIso (((P.spread c).mapHomologicalComplex upZ).map φ) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro n
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro i
  have h := (HomologicalComplex.quasiIso_iff_evaluation φ).mp hφ
    (((P.testFamily c).obj i).obj n)
  exact h

private def spreadSingle : (P.spread c).mapCochainComplexPlus.obj (inDegreeZero (AsSmall.down ⋙ N)) ≅
    inDegreeZero (P.raisedNerves c) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).app
    (AsSmall.down ⋙ N))

/-- The augmentation of the restricted resolution. -/
def augmentAll : inDegreeZero (P.raisedNerves c) ⟶ P.restrictedAll c :=
  (P.spreadSingle c).inv ≫ (P.spread c).mapCochainComplexPlus.map (PointResolution.unit N)

/-- The augmentation of the spread nerves into the spread resolutions is a
quasi-isomorphism. -/
theorem augmentAll_quasiIso : QuasiIso (P.augmentAll c).hom := by
  let e := P.spreadSingle c
  have : IsIso e.inv.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.inv))
  exact (quasiIso_iff_comp_left e.inv.hom _).mpr (P.spread_quasiIso c _ (unit_quasiIso N))

end Spread


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
