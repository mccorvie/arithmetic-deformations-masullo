module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeScalarPair
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeGeometricPair
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeLiveRaised
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalPairs

/-!
# Integral value of the scalar comparison

Paper: Complete I.3.5.3.1, pp. 102–103. Identify the pair over a live
factor and track transport along the proof of nonemptiness.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.Complete.EInfinity Masullo.ADI.Scholze OperatorEmpty.Boundary
open Principal.Tuple hiding pull pull_comp pull_id
open PointwiseEta CoverRows BEDecalage FixedCech FormalLeg
open CechLimit.Restriction
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
open GlobalComparison
attribute [local instance] Marked.good modelNonunit
local notation "ν" => BEPeriods.parameter c
local notation "μ" => periodMu c
local notation "V" => (ModuleCat (LargeRing (Ainf c)) : Type 2)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "Lower" => (ModuleCat.restrictScalars (largeUp (Ainf c)) : V ⥤ N)
local notation "low" => Functor.mapDerivedCategory Lower
local notation "φ" => Functor.mapDerivedCategoryFactors Lower
local notation "τ" => largeModuleLEtaIso (Ainf c) μ
local notation "smallEta" => largeModuleLEta (Ainf c) ν
variable (X : Factor) [hX : Nontrivial ((qTarget (.period c)).obj (Factor.rings.obj X))]
local notation "Y" => liveMark c X hX
local notation "K" => Functor.obj (Marked.edgePlain c) Y
local notation "T" => Functor.obj (raisedFactors c) X
local notation "v" => Factor.eval_live c X hX

theorem live_factor {B : DerivedCategory V}
    (a : Q.obj ((enlarge (Ainf c)).obj K) ⟶ B) :
    Q.map ((pairComparison c).hom.app X) ≫ (φ).inv.app ((etaComplex μ).obj T) ≫
      (low).map ((moduleLEtaFactors μ).inv.app T ≫ (moduleLEta μ).map
        (Q.map ((padded (Marked.edgePlain c) ⋙ enlarge (Ainf c)).map (eqToHom v)) ≫ a)) =
    (livePairs c X).hom ≫ (IntegralLift.raisePair ν K).hom ≫
      (smallEta).map ((PointwiseEta.raised K).hom ≫ (low).map a) ≫ (τ).hom.app B :=
  pair_at ν (Marked.edgePlain c) v a

theorem live_geometric (h : ∀ Z, Marked.CoverCriterion c Z) :
    Q.map ((pairComparison c).hom.app X) ≫ (φ).inv.app ((etaComplex μ).obj T) ≫
      (low).map ((moduleLEtaFactors μ).inv.app T ≫ (moduleLEta μ).map
        (Q.map ((raisedIso c h).hom.app X) ≫ Marked.geometricAugment c Y)) =
    (livePairs c X).hom ≫ (IntegralLift.raisePair ν K).hom ≫
      (smallEta).map (periodCechToModel c (Marked.frame Y) (Marked.units Y)) ≫
        (τ).hom.app (Marked.proSections c Y) := by
  erw [raised_live c X h, Q.map_comp _ ((Marked.edgeEvaluationZ c h).hom.app Y),
    Category.assoc _ (Q.map ((Marked.edgeEvaluationZ c h).hom.app Y)), live_factor c X,
    Marked.raised_geometric c h Y]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
