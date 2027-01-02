module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreCriterion
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceCompletedSquare
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceWeight
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# Perfectoidness and residue exactness for a single tower step

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 3.10 and 5.6,
Sch1 Lemma 4.10 and SchPS Theorem 7.9(iii). The completed upper plus ring
is the integral closure in its generic fibre. Once it is integral perfectoid,
it supplies the trace weights for the uncompleted residue complex.
The approximation in Diagonal §4 and Direct §7 remains an explicit input.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry
open TauCeti TauCeti.Perfectoid AnalyticSite Analytification KummerTorus Andre Stacks.CechSite
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Permanence for complete integral closures in finite étale generic algebras
of arbitrary rank, with the base and scalar hypotheses of the approximation criterion. -/
@[expose] def IntegralClosurePermanence (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A R : Type) [CommRing A] [CommRing R] [IsIntegralPerfectoid p A]
    [Algebra A R] [IsLocalization.Away (p : A) R] [IsIntegrallyClosedIn A R],
    (p : A) ∈ A⁰ → (∀ n : ℕ, 0 < n → IsUnit (n : R)) →
    ∀ ℓ ρ : A, ℓ ^ (4 * p + 2) = p → ρ ^ p = ℓ ^ (2 * p + 1) →
    ∀ (B S : Type) [CommRing B] [CommRing S] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
      [Module.Finite R B] [Algebra.Etale R B] [Algebra A S] [Algebra S B] [IsScalarTower A S B]
      [IsIntegralClosure S A B] [IsLocalization.Away (p : S) B]
      [IsAdicComplete (Ideal.span {(p : S)}) S], (p : S) ∈ S⁰ → IsIntegralPerfectoid p S

section Rings

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A S : Type} [CommRing A] [CommRing S]

local notation "R" => GenericRing p.val A
local notation "B" => GenericRing p.val S

private theorem generic_units (i : 𝒪[c.C] →+* A) (n : ℕ) (hn : 0 < n) : IsUnit (n : R) := by
  have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] c.C).injective
  have : IsLocalization.Away (p.val : 𝒪[c.C]) c.C :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing
      (Nat.cast_ne_zero.mpr hp.out.ne_zero) c.C
  have h : IsUnit (n : c.C) := (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)).isUnit
  simpa only [map_natCast] using h.map (localMap p.val c.C R i)

variable {f : A →+* S} {t : S →+ A}

private theorem perfectoid_of_square [IsIntegralPerfectoid p.val A]
    [IsAdicComplete (Ideal.span {(p.val : S)}) S]
    (perm : IntegralClosurePermanence p.val) (sq : CompletedSquare p.val f t)
    (i : 𝒪[c.C] →+* A) : IsIntegralPerfectoid p.val S := by
  have : TauCeti.IsAbsolutelyIntegrallyClosed 𝒪[c.C] :=
    .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨ℓ, hℓ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq
    (p.val : 𝒪[c.C]) (show 0 < 4 * p.val + 2 by omega)
  obtain ⟨ρ, hρ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (ℓ ^ (2 * p.val + 1)) hp.out.pos
  let := f.toAlgebra
  let := ((algebraMap S B).comp f).toAlgebra
  let := (localMap p.val R B f).toAlgebra
  have : IsScalarTower A S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A R B :=
    IsScalarTower.of_algebraMap_eq fun a => (localMap_apply p.val R B f a).symm
  have := sq.base_closed
  have : IsIntegralClosure S A B := sq.closure
  have : Module.Finite R B := sq.finite
  have : Algebra.Etale R B := sq.etale
  exact perm A R sq.base_regular (generic_units c i) (i ℓ) (i ρ)
    (by rw [← map_pow, hℓ, map_natCast]) (by rw [← map_pow, hρ, map_pow]) B S sq.source_regular

private theorem weight_of_square (sq : CompletedSquare p.val f t)
    (hA : IsIntegralPerfectoid p.val A) (hS : IsIntegralPerfectoid p.val S)
    (i : 𝒪[c.C] →+* A) (x : 𝒪[c.C]) (hx : ¬ IsUnit x) :
    letI := (localMap p.val R B f).toAlgebra
    letI : Module.Finite R B := sq.finite
    letI : Algebra.Etale R B := sq.etale
    ∃ y : B, (∃ w : S, algebraMap S B w = y) ∧
      finiteTrace R B y = ((algebraMap A R).comp i) x := by
  let := f.toAlgebra
  let := ((algebraMap S B).comp f).toAlgebra
  let := (localMap p.val R B f).toAlgebra
  have : IsScalarTower A S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A R B :=
    IsScalarTower.of_algebraMap_eq fun a => (localMap_apply p.val R B f a).symm
  have := sq.base_closed
  have : Algebra.IsIntegral A S := ⟨sq.integral⟩
  have : Module.Finite R B := sq.finite
  have : Algebra.Etale R B := sq.etale
  have : FaithfulSMul R B := sq.faithful
  obtain ⟨w, hw⟩ := exists_trace_weight_of_integral p.val A R B S i hx
  exact ⟨algebraMap S B w, ⟨w, rfl⟩, hw⟩

end Rings

section Analytic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {X : AdicSpace.{0}}
  (u : X ⟶ (Analytification.ground c.C).space)

local notation "DataX" h:max => ProEtale.analyticData X h

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10.
Perfectoidness of the upper plus rings suffices for the residue test.
For each nonunit the weight comes from that same completed ring. -/
theorem stepExact_of_stepPerfectoid (hX : X.IsLocallyNoetherianAnalytic)
    (preserve : StepPerfectoid hX p.val) : StepExact c hX u := by
  let := AnalyticEtale.finiteLimits hX
  apply stepExact_of_traceWeight c u hX
  intro D k U hu V Y Z d a q b s
  have hV : IsIntegralPerfectoid p.val (analyticPlusRing hX p.val V) :=
    preserve U hu (Over.mk q) ((relative_iff _ _).mpr ⟨Y, Z, d, a.hom, b.hom, s.trans, s.pb⟩)
  exact weight_of_square c (completedSquare c u hX U hu s) hu.2 hV
    (completedScalars D (analyticPlus X) c k (op U))

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via SchPS Theorem 7.9(iii).
The completed square identifies the upper plus ring with the complete
integral closure to which the arbitrary-rank permanence input applies. -/
theorem steps_of_permanence (hX : X.IsLocallyNoetherianAnalytic)
    (perm : IntegralClosurePermanence p.val) :
    StepPerfectoid hX p.val ∧ StepExact c hX u := by
  let := AnalyticEtale.finiteLimits hX
  suffices h : StepPerfectoid hX p.val from ⟨h, stepExact_of_stepPerfectoid c u hX h⟩
  intro U hu E he
  obtain ⟨Y, Z, d, a, b, hd, pb⟩ := (relative_iff _ _).mp he
  let l : E.left ⟶ (ν (DataX hX)).obj Y := ObjectProperty.homMk a
  let r : U ⟶ (ν (DataX hX)).obj Z := ObjectProperty.homMk b
  have s : Square (DataX hX) (affinoids X) d l E.hom r := ⟨hd, hu.1, pb⟩
  have : IsIntegralPerfectoid p.val (analyticPlusRing hX p.val U) := hu.2
  have : IsAdicComplete (Ideal.span {(p.val : analyticPlusRing hX p.val E.left)})
      (analyticPlusRing hX p.val E.left) :=
    KummerTorus.complete p.val ((integralPresheaf (DataX hX) (analyticPlus X)).obj (op E.left))
  let k := analyticScalars c (geometricScalars c u) hX
  exact perfectoid_of_square c (A := analyticPlusRing hX p.val U)
    (S := analyticPlusRing hX p.val E.left) perm (completedSquare c u hX U hu s)
    (completedScalars (DataX hX) (analyticPlus X) c k (op U))

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemma 3.10.
Both single-step tests follow from the scaled approximation for positive
constant rank. The criterion handles variable rank and the zero ring. -/
theorem steps_of_constantRankApproximation (hX : X.IsLocallyNoetherianAnalytic)
    (approx : ∀ (A R : Type) [CommRing A] [CommRing R] [IsIntegralPerfectoid p.val A]
      [Algebra A R] [IsLocalization.Away (p.val : A) R] [IsIntegrallyClosedIn A R],
      (p.val : A) ∈ A⁰ → (∀ n : ℕ, 0 < n → IsUnit (n : R)) →
      ∀ ℓ ρ : A, ℓ ^ (4 * p.val + 2) = p.val → ρ ^ p.val = ℓ ^ (2 * p.val + 1) →
        ConstantRankApproximation p.val R ℓ) :
    StepPerfectoid hX p.val ∧ StepExact c hX u := by
  apply steps_of_permanence c u hX
  intro A R _ _ _ _ _ _ hA units ℓ ρ hℓ hρ
  refine ConstantRankApproximation.isIntegralPerfectoid (ℓ := ℓ) ?_ hA units hℓ hρ
  exact approx A R hA units ℓ ρ hℓ hρ

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10 and BMS Lemma 5.6.
The tower argument leaves the finite affinoid stage test (including Laurent
covers) and the initial covers of admissible objects as separate inputs. -/
theorem obligation_of_constantRankApproximation (hX : X.IsLocallyNoetherianAnalytic)
    (approx : ∀ (A R : Type) [CommRing A] [CommRing R] [IsIntegralPerfectoid p.val A]
      [Algebra A R] [IsLocalization.Away (p.val : A) R] [IsIntegrallyClosedIn A R],
      (p.val : A) ∈ A⁰ → (∀ n : ℕ, 0 < n → IsUnit (n : R)) →
      ∀ ℓ ρ : A, ℓ ^ (4 * p.val + 2) = p.val → ρ ^ p.val = ℓ ^ (2 * p.val + 1) →
        ConstantRankApproximation p.val R ℓ)
    (finite : AffinoidStageTest c hX u (perfectoidCharts hX p.val))
    (first : ∀ Y, AdmissibleAffinoidPerfectoid hX p.val Y →
      Y ∈ perfectoidCharts hX p.val ∨ ∃ E : CartanCover (ProEtale.analyticTopology X hX)
        (perfectoidCharts hX p.val) Y, E ∈ exactCovers c hX u (perfectoidCharts hX p.val) Y) :
    PerfectoidCechObligation c hX u := by
  obtain ⟨preserve, step⟩ := steps_of_constantRankApproximation c u hX approx
  exact obligation_of_steps c hX u preserve step finite first

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
