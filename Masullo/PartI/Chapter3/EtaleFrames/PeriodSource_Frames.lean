module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Restriction
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Collapse

/-!
# The completed source on the full framed diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The normalization of the unit
roof realizes the actual restriction of Taylor sections. Both maps use
the original intersection rings, including the ones with zero completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open Masullo.Foundations.ChartSite NormalizedLimit BlockEvaluation Principal
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "Qh" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh) ⋙ DerivedCategory.Q)
local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "Ext" => extension c
local notation "C₀" => derivedCompletionFunctor W J
local notation "T₀" => (Qh ⋙ Ext ⋙ C₀ ⋙ L)

local notation "b₀" => QBase.period c
local notation "T₁" => (Affine.normalization ⋙ T₀)

variable {I : Type 1} [SmallCategory I] (P : Frames I)

theorem stage_iso (i : I) :
    IsIso ((Qh).map (normalizeMap ((toCommon P).app i))) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (toCommon_quasi P i))

/-- Base change followed by derived completion on the backwards leg. -/
@[expose] def completedStage : stages P ⋙ T₁ ≅ P.rings ⋙ taylorOverPeriod c := by
  let t := Functor.whiskerRight (toCommon P) (T₁)
  have h (i : I) : IsIso (t.app i) := by
    have := stage_iso P i
    exact (Ext ⋙ C₀ ⋙ L).map_isIso ((Qh).map (normalizeMap ((toCommon P).app i)))
  exact @asIso _ _ _ _ t (NatIso.isIso_of_isIso_app t)

/-- Restriction on the particular frame envelopes. -/
@[expose] def siteRestriction : P.rings ⋙ qSections b₀ ≅ P.nerves c ⋙ nerveTotalFunctor (Ainf c) :=
  NatIso.ofComponents
    (fun i => @asIso _ _ _ _ _ (smallRes_isIso b₀ (P.rings.obj i)
      (framePolynomial b₀ (P.frame i))))
    (fun f => smallRes_slotMap c (P.rings.map f) _ _ (P.images f))

/-- The isomorphism from restriction of the global q-site comparison. -/
@[expose] def onFrames :
    P.rings ⋙ taylorOverPeriod c ≅ P.nerves c ⋙ liftNormalizedFunctor W :=
  Functor.isoWhiskerLeft P.rings (taylorQ c) ≪≫
    siteRestriction c P ≪≫
    Functor.isoWhiskerLeft (P.nerves c) (normalizationLimitIso W).symm

/-- An isomorphism on completed normalized cochains on the entire diagram. -/
@[expose] def normalizedUnits : stages P ⋙ T₁ ≅ P.nerves c ⋙ liftNormalizedFunctor W :=
  completedStage c P ≪≫ onFrames c P

/-- The isomorphism is induced on the completion unit by the specified
semilinear map in each cosimplicial degree, functorially in all frames. -/
theorem normalizedUnits_spec (i : I) :
    ReadsUnit c ((units c P).app i) ((normalizedUnits c P).hom.app i) :=
  frame_onUnit c (P.frame i)

/-- The actual chain algebra on the uncollapsed envelopes. -/
@[expose] def frameMark :
    P.rings ⋙ taylorOverPeriod c ≅ P.complexes c ⋙ DerivedCategory.Q ⋙
      (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory :=
  onFrames c P ≪≫ P.mark c

theorem frameMark_spec :
    (completedStage c P).hom ≫ (frameMark c P).hom =
      (normalizedUnits c P).hom ≫ (P.mark c).hom :=
  (Category.assoc (completedStage c P).hom (onFrames c P).hom (P.mark c).hom).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
