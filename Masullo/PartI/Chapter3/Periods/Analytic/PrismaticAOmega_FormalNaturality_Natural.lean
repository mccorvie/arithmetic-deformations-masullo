module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalNaturality_Arrow

/-!
# Naturality of the pro-étale to formal comparison

Paper: Complete I.3.5.3.1, p. 102. Both sides use the actual pullbacks of period coefficients. This comparison is functorial before inverting μ.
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

local notation "smallEta" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))
local notation "cancellation" => Functor.isoWhiskerRight (scalarCancellation (Ainf c)) ((L) ⋙ (U))

private def topTerminal (W : Type) [TopologicalSpace W] : @IsTerminal (FormalOpens W) _ ⟨⊤⟩ :=
  IsTerminal.ofUniqueHom (fun V => homOfLE (show V.down ≤ ⊤ from le_top))
    (fun _ _ => Subsingleton.elim _ _)

theorem proEtaleToFormalSections_change (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (smallEta).map ((U).map (leg f hf)) ≫ proEtaleToFormalSections c D =
      proEtaleToFormalSections c E ≫ formalSections_pullback c D E f hf := by
  let hs := topTerminal (formalSpace q)
  let ht := topTerminal (formalSpace p)
  have hn := (cancellation).hom.naturality (leg f hf)
  change (smallEta).map ((U).map (leg f hf)) ≫ (cancellation).hom.app (analyticObj D) =
      (cancellation).hom.app (analyticObj E) ≫ (U).map ((L).map (leg f hf)) at hn
  apply (cancel_mono ((U).mapIso (etaPresentation c D)).hom).mp
  erw [Category.assoc, comparison_presented c D ht, ← Category.assoc, hn, Category.assoc,
    ← (U).map_comp, liftedComparison_change c D E f hf hs ht, (U).map_comp]
  erw [Category.assoc (proEtaleToFormalSections c E), formalSections_pullback_transfer,
    ← Category.assoc (proEtaleToFormalSections c E), comparison_presented c E hs, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
