module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenKummer_Sections
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsGeometric_Detection
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAugmentWitt

/-!
# The augmented Kummer comparison on a marked chart

Paper: Complete I.3.5.3.1, pp. 102–103. Invert the total of the presheaf comparison after module décalage using the actual geometric augmentation. The transport and resolution identifications are invertible before décalage.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued

namespace CoverRows


open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic


open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition PointwiseEta
open EtaleKummerTower EnlargedKummer
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 2000] frameSheafify frameGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) (X : Marked c)

local notation "A" => LargeRing (Ainf c)
local notation "B" => (ULift (Ainf c) : Type 1)
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c X.base
local notation "J" => ProEtale.analyticTopology (affineGeneric c X.base) hn
local notation "M" => analyticPeriodModule c (affineGenericScalars c X.base) hn
local notation "N" => TiltedCech.periodDiagram c (E := X.base) X.frame X.units
local notation "I" => PrincipalCech.periodModel c X.base
local notation "g" => unitRepresentative c X.base
local notation "μ" => periodMu c
local notation "W" => moduleLEta μ
local notation "C₀" => PeriodCech.cechToSections c (E := X.base) X.frame X.units B M

private theorem removeTransport {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (F : C ⥤ D) (V : D ⥤ H) {S T U R : C} {L Z : D}
    (a : L ⟶ F.obj S) (i : S ⟶ T) (t : T ⟶ U)
    (u : U ⟶ R) [IsIso u] (v : F.obj R ⟶ Z) [IsIso v]
    (h : IsIso (V.map (a ≫ F.map (i ≫ t ≫ u) ≫ v))) :
    IsIso (V.map (a ≫ F.map (i ≫ t))) := by
  rw [← Category.assoc i t u, F.map_comp, ← Category.assoc a, ← Category.assoc a,
    V.map_comp, isIso_comp_right_iff, V.map_comp _ (F.map u), isIso_comp_right_iff] at h
  exact h

private theorem test_augment (h : Marked.CoverCriterion c X) :
    IsIso ((W).map ((C₀) ≫ (RΓ J B).map
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫ Q.map g))) := by
  have ht := Marked.geometricAugment_iso c X h
  erw [Marked.geometricAugment, completeToModel_factor, ← unitRepresentative_completionUnit c X.base,
    Category.assoc, Category.assoc (Q.map g)] at ht
  have hi := rigidPeriodTransport_isIso c X.base
  let e := eqToIso (analyticPeriodComplex_eq c (affineGenericScalars c X.base) hn).symm
  exact @removeTransport _ _ _ _ _ _ (RΓ J B) W _ _ _ _ _ _ (C₀) _ _ _
    (IsIso.comp_isIso' (I).iso.isIso_hom e.isIso_hom) (rigidPeriodTransport c X.base) hi ht

theorem test_marked (h : Marked.CoverCriterion c X) :
    IsIso ((W).map (Q.map (cechTotal.map (nerveValuesMap (Functor.leftOp N)
      (siteComparison c (E := X.base) g))))) := by
  have hl := test_augment c X h
  rw [PeriodCech.cechToSections_eq_fixed] at hl
  have := (I).bounded
  have := (I).injective
  exact (values_fromSections (Functor.leftOp N) (ainfToSheaf c X.base) g
    (markedWitt_isIso c X h) (fun n => (periodFibrePowers c X.frame X.units n).proj)
    _ _ (PeriodCech.coversTop c X.frame X.units) (I).bound W).mpr hl

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
