module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenKummer_Marked
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenNerve_Piece
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChartZero

/-!
# The Kummer comparison for arbitrary principal pieces

Paper: Complete I.3.5.3.1, pp. 102–103. The framed comparison on a nonempty ring and descent for the empty sieve handle all principal pieces. No choice of framing of the ambient affine is needed.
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

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {R : smoothZ.FullSubcategory} (Z : Principal.Piece R)
    (s : Set.Ici (Z.frame.completedUnits (.period c)))

open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition PointwiseEta OpenRows
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "Site" B:max => AnalyticProEtale (affineGeneric c B) (hA B)
local notation "J" B:max => ProEtale.analyticTopology (affineGeneric c B) (hA B)
local notation "scl" B:max => affineGenericScalars c B
local notation "q" => (p : ℕ)
local notation "A" => LargeRing (Ainf c)
local notation "m" => affineGenericMap c Z.base
local notation "post" => analyticProPost m (hA R) (hA Z.ring)
local notation "endpt" => Functor.obj (ν (ProEtale.analyticData (affineGeneric c Z.ring) (hA Z.ring)))
  (AnalyticEtale.base (hA Z.ring))
local notation "diag" => TiltedCech.periodDiagram c (E := Z.ring) Z.frame s
local notation "top" => TiltedCech.periodNerveCover c (E := Z.ring) Z.frame s
local notation "μ" => periodMu c
local notation "cmp" X:max => siteComparison c (E := X) (unitRepresentative c X)
local notation "mdl" X:max => PrincipalCech.periodModel c X
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
local notation "der" t:max => Functor.mapDerivedCategory t

variable {D : Type 1} [Category.{0} D]

open Masullo.Complete.EInfinity.OperatorEmpty.Boundary

private theorem empty_piece {Y : TauCeti.AdicSpace.{0}} (hy : Y.IsLocallyNoetherianAnalytic)
    (h : IsEmpty Y.obj) (X : AnalyticProEtale Y hy) :
    (⊥ : Sieve X) ∈ ProEtale.analyticTopology Y hy X := by
  let := AnalyticEtale.finiteLimits hy
  let S := ProEtale.analyticData Y hy
  let T := (ν_X Y hy).obj (AnalyticEtale.base hy)
  let j := ProEtale.analyticTopology Y hy
  have ht : (⊥ : Sieve T) ∈ j T := by
    have hx : (⊥ : Presieve T) ∈ families (arrows S) (proPoints S) T :=
      (mem_families _ _).mpr ⟨fun _ _ e => False.elim e, fun x =>
        (h.false ((νPoints S).hom.app (AnalyticEtale.base hy) x)).elim⟩
    refine j.superset_covering ?_ (covers _ hx)
    rintro _ _ ⟨_, _, _, hf, _⟩
    exact False.elim hf
  have hi : IsTerminal T := (AnalyticEtale.baseIsTerminal hy).isTerminalObj (ν_X Y hy)
  simpa only [Sieve.pullback_bot] using j.pullback_stable (hi.from X) ht

theorem test_local (h : ∀ X, Marked.CoverCriterion c X) :
    IsIso ((moduleLEta μ).map (Q.map (cechTotal.map
      (nerveValuesMap (Functor.leftOp diag) (cmp Z.ring))))) := by
  cases subsingleton_or_nontrivial ((qTarget (.period c)).obj Z.ring) with
  | inl hz =>
    have he := Z.analytic_isEmpty c (Z.principalFormalOpen_empty c hz)
    exact values_empty (Functor.leftOp diag) (ainfToSheaf c Z.ring) (unitRepresentative c Z.ring)
      (pieceWitt_isIso c Z s h) (fun _ => empty_piece (hA Z.ring) he _) (moduleLEta μ)
  | inr hz =>
    let X : Marked c := ⟨Z.ring, Z.frame, s, hz⟩
    exact test_marked c X (h X)

theorem test_chart (hw : WittOnOpen c m (hA R) (hA Z.ring) (scl R) (scl Z.ring)
      (affineGenericScalars_natural c Z.base))
    (hc : ∀ X, Marked.CoverCriterion c X)
    {P : SimplicialObject (D ⥤ Site R)} {T : D ⥤ Site R}
    (b : Augments P T) (h : CechCovering (J R) T P) (z : D)
    (e : nerveAt P z ≅ Z.chartNerve c s) :
    IsIso ((moduleLEta μ).map ((der (ev (op z))).map
      (mapToSections (mdl R) b h (cmp R)))) :=
  test_piece c Z s hw (test_local c Z s hc) b h z e

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
