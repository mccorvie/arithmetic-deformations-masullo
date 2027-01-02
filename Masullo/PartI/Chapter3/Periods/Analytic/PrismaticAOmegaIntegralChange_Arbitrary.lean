module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Refinement

/-!
# Integral comparison over a common presentation

Paper: Complete I.3.5.3.1–2, pp. 102–104. For arbitrary frames, the extra hypothesis concerns only the existence of the q-PD envelopes of a specified integral presentation. No comparison or invertibility is assumed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t


local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))
local notation "Mod₀" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E)
local notation "Mod₁" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E')
local notation "Cₛ" => Completed c b U
local notation "Cₜ" => Completed c b' V
local notation "Wₛ" => WittVector q (PreTilt Cₛ q)
local notation "Wₜ" => WittVector q (PreTilt Cₜ q)
local notation "Gₛ" => gamma q (Finset.card (Subtype.val s)) O
local notation "Gₜ" => gamma q (Finset.card (Subtype.val t)) O
local notation "P₀" => framePolynomial Qb F
local notation "Dₛ" => normalizedPoint c F s
local notation "Dₜ" => normalizedPoint c G t
local notation "vₜ" => RingHom.comp (modelToTower c G t)
  (AlgHom.toRingHom (CommAlgCat.Hom.hom (CategoryTheory.Functor.map R f)))


local notation "P₁" => framePolynomial Qb G
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
open scoped Simplicial
variable {m n : SimplexCategory}

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
  [d' : SmallEnvelopes (.period c) E' (framePolynomial (.period c) G)]

local notation "N" => smallNerve Qb E P₀
local notation "N'" => smallNerve Qb E' P₁
local notation "T" => SmallEnvelopes.tests Qb E P₀
local notation "T'" => SmallEnvelopes.tests Qb E' P₁

open DirectComparison GlobalComparison PullbackClosure FormalLeg.PushComposition
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "basePull" => formalSections_pullback c (D') (D)
  (smoothModelMap c f) (smoothModelMap_over c f)
attribute [local instance] IntegralQPeriod.modelNonunit
variable [Nontrivial ((qTarget (.period c)).obj E)]
  [Nontrivial ((qTarget (.period c)).obj E')]

theorem toFormal_same_base (F G : VerySmallFrame E.obj)
    [SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
    [SmallEnvelopes (.period c) E (framePolynomial (.period c) G)]
    (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
    (i : PreservesGenerators c (𝟙 E) F G) : toFormal c F s = toFormal c G t := by
  have e := toFormal_natural c (𝟙 E) F G s t i
  erw [(qSections Qb).map_id, Category.id_comp, FormalLeg.smooth_pullback_id_unconditional,
    Category.comp_id] at e
  exact e.symm

/-- Naturality for an arbitrary change of smooth charts, using the envelopes
on the union of the integral generators as a common refinement. -/
theorem toFormal_joint
    [SmallEnvelopes (.period c) E' (framePolynomial (.period c) (jointFrame f F G))] :
    (qSections Qb).map f ≫ toFormal c G t = toFormal c F s ≫ basePull := by
  let J := jointFrame f F G
  let v : Set.Ici (J.completedUnits (.period c)) := ⊥
  exact (congrArg ((qSections Qb).map f ≫ ·)
    (toFormal_same_base c G J t v (jointFrame_target c f F G))).trans
      (toFormal_natural c f F J s v (jointFrame_source c f F G))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
