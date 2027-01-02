module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Spectrum

/-!
# Terminal supports for the spectrum calculation

Paper: Complete I.3.5.3.2, pp. 103–104. All tuples of the one-chart system have full support
on the formal model. Identify their open diagram with the restriction of the spectrum cover.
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
namespace Spectrum

open Hab.TaylorNatural AlgebraicGeometry
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "Y" => Functor.obj smoothSpec (op E)
local notation "U" => spectrumCover E
local notation "D" => QIntegralModel.ofAffine c E
local notation "v" => spectrumTop E
local notation "A" => system (E := E) F
local notation "s" => CoverDiagram.atlas A
local notation "k" => outer s
local notation "T" => tupleCharts A
local notation "I" => (Functor.Elements (labels s))ᵒᵖ
local notation "i₀" => index (E := E) F
local notation "a" i:max => NatTrans.app (tupleBase s) i
local notation "x" => formalCoverFun c Y U D
local notation "y" => Charts.opens T D

open TopologicalSpace
local notation "Z" => formalSpace (QIntegralModel.a D)
local notation "full" => (⟨⊤⟩ : FormalOpens Z)

private theorem support_iso {S : smoothZ.FullSubcategory} (j : Chart Y S)
    (u : E ⟶ S) (h : j.j = Spec.map u.hom) (hu : IsIso u) :
    j.support D = full := by
  have h₀ : IsIso u.hom := (smoothZ.ι).map_isIso u
  have h₁ : IsIso j.j := h.symm ▸ (show IsIso (Spec.map u.hom) from Scheme.Spec.map_isIso u.hom.op)
  apply ULift.ext
  apply Opens.ext
  ext z
  exact iff_of_true ((Chart.mem_support j D z).2 (j.j.surjective _)) trivial

theorem formal_full (i : (spectrumCover E).intersections) :
    ((x).obj i).unop = full :=
  (Chart.intersection_support D U i).symm.trans
    (support_iso c _ _ (intersection_j i) (restriction_iso E i))

theorem tuple_full (i : I) : ((y).obj i).unop = full :=
  support_iso c _ _ (tuple_j F i) (ringMap_iso F i)

theorem opens_eq : k ⋙ x = y := by
  refine CategoryTheory.Functor.ext (fun i =>
    congrArg op ((formal_full c ((k).obj i)).trans (tuple_full c F i).symm)) ?_
  intro _ _ _
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

@[expose] def terminal : IsTerminal ((x).obj v).unop := by
  rw [formal_full c v]
  exact IsTerminal.ofUniqueHom (fun V => homOfLE (show V.down ≤ ⊤ from le_top))
    (fun _ _ => Subsingleton.elim _ _)

@[expose] def terminalTuple : IsTerminal ((y).obj i₀).unop := by
  rw [← opens_eq c F]
  exact terminal c

end Spectrum

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
