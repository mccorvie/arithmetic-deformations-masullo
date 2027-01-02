module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalNaturality_Section

/-!
# Formal transfer over the lifted coefficient ring

Paper: Complete I.3.5.3.1, p. 102. Use the specialization square before changing coefficients. The two maps to sections of the sheafified diagram agree.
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

@[expose] def liftedComparison (ht : T p) :
    (L).obj (analyticObj D) ⟶ ProperPullback.etaSections c D :=
  (L).map ((sectionsPush ZD TD A (ν_formal D)).hom.app (formalPeriodComplex c D)) ≫
    (sheafEtaSections ZD A (periodMu c) ht).app (P D)

theorem liftedComparison_change (f : Y ⟶ Z) (hf : f ≫ q = p) (hs : T q) (ht : T p) :
    (L).map (leg f hf) ≫ liftedComparison c D ht =
      liftedComparison c E hs ≫ etaTransfer c D E f hf := by
  rw [← sectionsMap_beforeEtaPush c D E f hf]
  dsimp only [liftedComparison]
  erw [(L).map_comp, (L).map_comp]
  simp only [Category.assoc]
  erw [← Category.assoc ((L).map ((sectionsPush ZD TD A (ν_formal D)).inv.app _)),
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    eta_formal_transfer c D E f hf hs ht]
  exact (Category.assoc _ _ _).symm


end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
