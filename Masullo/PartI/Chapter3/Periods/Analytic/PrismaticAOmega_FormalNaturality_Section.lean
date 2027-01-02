module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Map
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_LocalizedDirect
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Derived

/-!
# Formal specialization and sections

Paper: Complete I.3.5.3.1, p. 102. Apply the global décalage square to the actual change of formal period complexes.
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

theorem eta_formal_transfer (f : Y ⟶ Z) (hf : f ≫ q = p) (hs : T q) (ht : T p) :
    (L).map (sectionsMap ZE ZD A (formalOpenMap f hf) (beforeEtaPush c D E f hf)) ≫
        (sheafEtaSections ZD A (periodMu c) ht).app (P D) =
      (sheafEtaSections ZE A (periodMu c) hs).app (P E) ≫ etaTransfer c D E f hf := by
  exact sheafEtaSections_map ZE ZD A (formalOpenMap f hf) (periodMu c)
    hs ht (beforeEtaPush c D E f hf)


end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
