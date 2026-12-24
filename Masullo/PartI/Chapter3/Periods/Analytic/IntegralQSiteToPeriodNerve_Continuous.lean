module

public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Evaluation

/-!
# The continuous functions on the geometric Witt test

Paper: Complete I.3.5.3.1, p. 102 and BMS §9. We identify the
pointwise evaluation of the Witt tests with the explicit equivalence
induced by the integral trivialization of the geometric fibre powers.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => periodFibrePowers c F s k
local instance continuousLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "N" k:max => PComp(q, LC k)

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
attribute [local instance] periodNerve_nonunit nerve_nonunit periodNerveCompleted_perfectoid
local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "W" => WittVector q (PreTilt B q)
local instance weakContinuous : TopologicalSpace W := weakTopology c b U
local instance ringContinuous : IsTopologicalRing W := topologicalWitt c b U
local notation "P₀" => framePolynomial (QBase.period c) F

/-- The explicit continuous trivialization using the isomorphism of
integral section rings, followed by completion, tilt and Witt vectors. -/
def edgeEquiv (k : ℕ) : Tₖ k ≃+* C(H k, W) :=
  have : Fact ¬IsUnit (q : (completeRing q).obj (Dₖ k)) := periodNerve_nonunit c F s k
  have : Fact ¬IsUnit (q : (completeRing q).obj (CommRingCat.of (LC k))) := nerve_nonunit c b U k
  (WittVector.mapEquiv (PreTilt.mapEquiv q ((completeRing q).mapIso
    (periodNerveIntegral c F s k).toCommRingCatIso).commRingCatIsoToRingEquiv)).trans
      (nerveWittEquiv c b U k)

/-- Coefficients of the geometric trivialization can be evaluated on the
integral presheaf before completion. -/
theorem edgeEquiv_apply (k : ℕ) (x : Tₖ k) :
    edgeEquiv c F s k x = edgeValues c F s k x := by
  have := periodNerve_nonunit c F s k
  have : Fact ¬IsUnit (q : (completeRing q).obj (Dₖ k)) := periodNerve_nonunit c F s k
  have : Fact ¬IsUnit (q : (completeRing q).obj (CommRingCat.of (LC k))) := nerve_nonunit c b U k
  have := nerve_nonunit c b U k
  apply ContinuousMap.ext
  intro g
  refine WittVector.ext fun i => PreTilt.ext fun j => ?_
  dsimp only [edgeEquiv, RingEquiv.trans_apply]
  erw [nerveWittEquiv_coeff c b U k, edgeValues_apply c F s, edgeMap_apply c F s]
  erw [WittVector.coeff_mapEquiv, PreTilt.mapEquiv_apply, PreTilt.coeff_map,
    periodMap_eq_map, WittVector.map_coeff, PreTilt.coeff_map]
  let z := PreTilt.coeff j (x.coeff i)
  obtain ⟨y,hy⟩ := completionMod_surj q (Dₖ k : CommRingCat) z
  dsimp only [z] at hy
  let f := (periodNerveIntegral c F s k).toRingHom
  have hh : ((completeRing q).mapIso (periodNerveIntegral c F s k).toCommRingCatIso).commRingCatIsoToRingEquiv.toRingHom
      (algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) y) =
      algebraMap (LC k) (N k) (f y) :=
    KummerTorus.extend_of q f.toIntAlgHom y
  erw [← hy, ModP.map_mk, ModP.map_mk, hh, completedFunctionsMod_of, edge_of, finish_def]
  rfl

/-- In particular all continuous values are realized, without any
continuity assertion for an arbitrary homogeneous function. -/
theorem edgeValues_bijective (k : ℕ) : Function.Bijective (edgeValues c F s k) := by
  have h := funext (edgeEquiv_apply c F s k)
  exact h ▸ (edgeEquiv c F s k).bijective

/-- The continuous evaluation is obtained by transporting the one
universal geometric evaluation through the explicit equivalence. -/
theorem continuousEvaluation_eq {m : SimplexCategory} (D : SmallEnvelope Qb E P₀ m)
    (x : D.test.obj.U.right.obj.carrier) :
    continuousEvaluation c F s D x =
      edgeEquiv c F s m.len ((evaluate c F s D).hom.map.right.hom.toRingHom x) := by
  refine Eq.trans ?_ (edgeEquiv_apply c F s m.len
    ((evaluate c F s D).hom.map.right.hom.toRingHom x)).symm
  apply ContinuousMap.ext
  intro g
  erw [continuousEvaluation_apply, edgeValues_apply c F s, ← evaluate_edge]
  exact Prism.Hom.comp_apply (edgeMap c F s g).hom.map.right.hom
    (evaluate c F s D).hom.map.right.hom x

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
