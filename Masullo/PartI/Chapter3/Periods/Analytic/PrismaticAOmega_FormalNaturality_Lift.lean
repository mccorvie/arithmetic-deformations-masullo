module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalNaturality_Push

/-!
# The formal specialization isomorphism

Paper: Complete I.3.5.3.1, p. 102. Identify the inverse of the original section isomorphism with the sections of direct image.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open PullbackClosure PullbackFinal ProperPullback GlobalComparison Masullo.ADI.Scholze InvertMu
open CategoryTheory Limits Opposite Analytification ProEtale
open AlgebraicGeometry (Scheme Spec)
open Masullo.Complete.BettiLattices
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "ZD" => formalZariski p
local notation "ZE" => formalZariski q
local notation "P" D:max => Functor.obj (RνFormal A D) (formalPeriodComplex c D)
local notation "U" => Functor.mapDerivedCategory (ModuleCat.restrictScalars (largeUp (Ainf c)))
local notation "TD" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "TE" => ProEtale.analyticTopology E.rigid (rigid_analytic E)
local notation "v" f:max hf:max => proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)
local notation "L" => moduleLEta (periodMu c)
local notation "analyticObj" D:max => Functor.obj (RΓ (ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)) A) (formalPeriodComplex c D)

local notation "T" f:max => @IsTerminal (FormalOpens (formalSpace f)) _ ⟨⊤⟩
local notation "leg" f:max h:max => sectionsMap TE TD A (v f h) (formalPeriodComplex_pullback c D E f h)
local notation "push" m:max => Iso.hom (sectionsPush (formalZariski _) (ProEtale.analyticTopology (ModelCover.rigid m)
  (rigid_analytic m)) A (ν_formal m))

theorem formal_inv_push :
    (Functor.isoWhiskerLeft (RνFormal A D) (eqToIso (RΓ_def ZD A)) ≪≫
        InvertMu.formalPushSections A D ≪≫ (eqToIso (RΓ_def TD A)).symm).inv.app
        (formalPeriodComplex c D) =
      (sectionsPush ZD TD A (ν_formal D)).hom.app (formalPeriodComplex c D) := by
  have h := pushSections_hom_eq_sectionsPush_inv ZD TD A (ν_formal D)
    (fun X => sectionsPush_unit_app ZD TD A (ν_formal D) X)
    (fun X => pushSections_inv_unit ZD TD A (ν_formal D) X) (formalPeriodComplex c D)
  let i := Functor.isoWhiskerLeft (RνFormal A D) (eqToIso (RΓ_def ZD A)) ≪≫
        InvertMu.formalPushSections A D ≪≫ (eqToIso (RΓ_def TD A)).symm
  have hi : i.hom.app (formalPeriodComplex c D) =
      (sectionsPush ZD TD A (ν_formal D)).inv.app (formalPeriodComplex c D) := by
    dsimp only [i]
    rw [formalPushSections_eq]
    exact h
  apply (cancel_mono (i.hom.app (formalPeriodComplex c D))).mp
  change i.inv.app _ ≫ _ = _
  erw [Iso.inv_hom_id_app, hi, Iso.hom_inv_id_app]


end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
