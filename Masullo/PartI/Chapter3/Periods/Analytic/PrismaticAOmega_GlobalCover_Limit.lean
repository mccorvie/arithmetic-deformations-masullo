module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Vertex

/-!
# The specified limit comparison on the spectrum

Paper: Complete I.3.5.3.2, pp. 103–104. Use the prescribed isomorphism from the one-chart
derived limit to evaluation to compute the affine map on the spectrum cover.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

open FiniteAffines GlobalComparison Masullo.ADI.Scholze
open Hab.TaylorNatural DirectComparison
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  (E : smoothZ.FullSubcategory)
local notation "Y" => Functor.obj smoothSpec (op E)
local notation "U" => spectrumCover E
local notation "D" => QIntegralModel.ofAffine c E
local notation "v" => spectrumTop E
local notation "r" => periodRestriction E U v
local notation "x" => formalCoverFun c Y U D
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "ψ" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "X" => AΩ_formal c (QIntegralModel.atlas D)
local notation "Z" => formalZariski (QIntegralModel.a D)
local notation "Qb" => QBase.period c
local notation "α" => isoOfMap c (diagramMap c) (diagramMap_vertex c)
local notation "M" => (ModuleCat (Ainf c) : Type 2)
local notation "ev" => Functor.mapDerivedCategory (Functor.obj
  (CategoryTheory.evaluation (FiniteAffines.intersections U) M) v)
local notation "top" hs:max => topCover ψ Z x v hs X
local notation "limIso" => coverDerivedLimitUniqueIso c E
local notation "γ" => formalCoverDescent c Y U D
local notation "formal" => formalCoverDiagram c Y U D
local notation "site" => qDiagram Qb Y U

theorem read_spectrum (hs : IsTerminal ((x).obj v).unop) :
    (γ).hom ≫ (limIso).hom.app (formal) ≫ (top hs).hom = 𝟙 _ := by
  rw [formalCoverDescent_eq, limitNormalized c E]
  let : HasLimitsOfShape (FormalOpens (formalSpace (D).a))ᵒᵖ (ModuleCat.{1} R₀) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  exact readTop ψ Z x (formalCover_exactLan c Y U D) (fun P => limit_formal c Y U D P) v hs X

theorem affine_at (hs : IsTerminal ((x).obj v).unop) :
    (affineIsoOfCoherent c (α) E).hom =
      (qSections Qb).map r ≫ (qDiagramAt Qb Y U v).inv ≫
        (ev).map (diagramMap c Y U D) ≫ (top hs).hom := by
  have hc : (γ).inv = (limIso).hom.app (formal) ≫ (top hs).hom := by
    apply (cancel_epi (γ).hom).mp
    erw [Iso.hom_inv_id, read_spectrum c E hs]
  have hn := (limIso).hom.naturality ((α) Y U D).hom
  erw [affineIsoOfCoherent_hom, hc, ← Category.assoc _ ((limIso).hom.app (formal)), hn,
    Category.assoc ((limIso).hom.app (site)), Iso.inv_hom_id_app_assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
