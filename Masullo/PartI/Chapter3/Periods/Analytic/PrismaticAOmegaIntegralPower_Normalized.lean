module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Evaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Division

/-!
# Normalized cochains admit the required continuous division

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. The morphism is the evaluation
already used for the comparison after inverting μ. The conclusion is a divisibility statement in
the actual modules of continuous cochains.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open IntegralQPeriod PeriodChart Masullo.Foundations.ChartSite
variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Qb" => QBase.period c
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt B q)
local notation "P" => framePolynomial (QBase.period c) F
local notation "ι" => towerScalars c b U

open scoped Simplicial
open NormalizedLimit
variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
local notation "V" n:max => (d.env ⦋n⦌)
local notation "M" => levelModules (smallNerve Qb E P)
local notation "CC" => continuousCochains c b U
local notation "H" k:max => (Fin k → G)

attribute [local instance] weak weakRing

theorem evaluation_apply (k : ℕ) (x : (M).obj ⦋k⦌) :
    ((evaluationComplex c F s).f k).hom x = continuousEvaluation c F s (V k) x := by
  erw [← evaluationComplex_fac, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, powerComplex_f, powerLinear_apply]
  apply ContinuousMap.ext
  intro g
  change edgeValues c F s k ((evaluate c F s (V k)).hom.map.right.hom.toRingHom x) g =
    continuousEvaluation c F s (V k) x g
  erw [edgeValues_apply c F s, continuousEvaluation_apply c F s, ← evaluate_edge]
  exact (Prism.Hom.comp_apply (edgeMap c F s g).hom.map.right.hom
    (evaluate c F s (V k)).hom.map.right.hom x).symm

theorem continuous_power (k : ℕ) (x : (normComplex M).X k) (g : H k) :
    ι μ ^ k ∣ continuousEvaluation c F s (V k) (((inclusion M).f k).hom x) g := by
  cases k with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n =>
    have h : normalized (((inclusion M).f (n+1)).hom x) :=
      (mem_cosimplicialNormSubmodule_succ M n _).mp
        (show (((inclusion M).f (n+1)).hom x) ∈ cosimplicialNormSubmodule M (n+1) from
          Subtype.property x)
    erw [continuousEvaluation_apply]
    exact witt_power c F s h (Fin.partialProd g)

theorem evaluation_divisible (k : ℕ) (x : (normComplex M).X k) :
    ∃ y : (CC).X k, ((inclusion M ≫ evaluationComplex c F s).f k).hom x = μ ^ k • y := by
  erw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, evaluation_apply]
  obtain ⟨g,hg⟩ := continuous_division c b U _ k (continuous_power c F s k x)
  refine ⟨g, ContinuousMap.ext fun z => ?_⟩
  change _ = ι (μ ^ k) * g z
  rw [map_pow]
  exact hg z

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
