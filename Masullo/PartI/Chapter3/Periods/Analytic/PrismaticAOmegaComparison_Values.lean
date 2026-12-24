module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Affine
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Gaussian
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg

/-!
# Degree-zero tests for the Gaussian comparison

The unital ring maps occur on the small envelope and on the Witt sheaf.
The derived objects carry module structures. The evaluation hypotheses
below record how their degree-zero classes are read on the cover.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.Gaussian

open TauCeti TauCeti.Huber
open CategoryTheory Opposite ProEtale GlobalComparison InvertMu IntegralQPeriod
open EtaleKummerTower EnlargedKummer AnalyticSite Masullo.Foundations.ChartSite
open Masullo.Complete.BettiLattices ProperBetaBMS57 EtaleComparison
open scoped TensorProduct Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "A" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "z" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local instance gaussianPrime : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

/-- The two Gaussian tests arise from the constant series at 1 and z. -/
def constantClass (x : A) : Q₀ :=
  toQY gaussian.hom gs 0 (gaussianSections.symm (PowerSeries.C x))

private theorem constantClass_one : constantClass 1 = gaussianQOne := by
  rw [constantClass, map_one]
  rfl

section

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (s : Set.Ici (frame.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c frame)
    (periodUnits c (E := algebra) frame s))]

local notation "X" => affineGeneric c algebra
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c algebra
local notation "S" => ProEtale.analyticData X hn
local instance gaussianLimits : CategoryTheory.Limits.HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn
local notation "Z" => periodFibrePowers c (E := algebra) frame s 0
local notation "WSh" => wittSheaf (p : ℕ) (tiltedSheaf S (analyticPlus X) (p : ℕ))
local notation "L" => invertMu (periodMu c)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat (Localization.Away (periodMu c)) : Type 2) 0
local notation "LH" => (L) ⋙ (H)
local notation "Qb" => QBase.period c
local notation "P₀" => framePolynomial (QBase.period c) (R := algebra) frame

/-- Read the zero-simplex of the small envelope in the Witt sheaf. -/
def envelopeValue (D : SmallEnvelope Qb algebra P₀ ⦋0⦌) :
    D.test.obj.U.right.obj →+* (WSh).obj.obj (op (Z).Z) :=
  (cochainEvaluation c (E := algebra) frame s 0).comp
    (continuousEvaluation c (E := algebra) frame s D)

/-- Direct cochain evaluation followed by the Čech comparison on degree zero. -/
@[expose] def cechValue (h : PeriodCech.Normalization c) :
    (LH).obj ((qSections Qb).obj algebra) ⟶
      (LH).obj (formalProEtaleSections c (smoothModel c algebra)) :=
  (LH).map (directContinuous c (E := algebra) frame s) ≫
    (LH).map (periodCechToModelOfIntegral c h (E := algebra) frame s)

/-- Representatives of the constant Gaussian classes at degree zero.
The last equality tests the derived Čech map on the direct images of
those classes using the actual unital cochain evaluation. -/
structure DegreeZeroTest (h : PeriodCech.Normalization c) (T : Type*) [CommRing T] where
  envelope : SmallEnvelope Qb algebra P₀ ⦋0⦌
  lift : A →+* envelope.test.obj.U.right.obj
  read : (WSh).obj.obj (op (Z).Z) →+* T
  input : A → (LH).obj ((qSections Qb).obj algebra)
  output : (LH).obj (formalProEtaleSections c (smoothModel c algebra)) → T
  compute : ∀ x : A, output (cechValue c s h (input x)) =
    read (envelopeValue c s envelope (lift x))

variable {c s}

/-- The degree-zero evaluation of the comparison is unital and multiplicative
on constant Gaussian classes when computed on the given representatives. -/
theorem degreeZero_ring {h : PeriodCech.Normalization c}
    (a : PrismaticAOmegaComparisonDataOfIntegral c h) {T : Type*} [CommRing T]
    (u : DegreeZeroTest c s h T) :
    ∃ e : A →+* T, ∀ x : A,
      u.output (((H).map (formalToProEtaleLocalized c algebra).hom)
        (((LH).map (a.iso algebra).hom) (u.input x))) = e x := by
  refine ⟨u.read.comp ((envelopeValue c s u.envelope).comp u.lift), fun x => ?_⟩
  exact (congrArg u.output (a.localized_zero (E := algebra) frame s (u.input x))).trans (u.compute x)

end

section

variable (d : PeriodData 2 three) (R : Realization d) (e : Embeddings three)
local instance valuesW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local instance valuesAlgebra : Algebra L₂ T₃ := d.toTp.toAlgebra
local notation "βQ(" q ")" => qToFormal d gaussian.hom gs q gp 0
local notation "ev" => gaussianPeriodValues d R e

/-- Paper: Complete I.3.5.3.2, p. 104. A unital evaluation on the
constant Gaussian classes gives the two equations needed for the obstruction. -/
theorem no_descent_of_ring (q : LocalizedQ d) (v : A →+* T₃ × T₃)
    (hv : ∀ x : A, ev (βQ(q) (1 ⊗ₜ[L₂] constantClass x)) = v x)
    (a : Q₀ ≃ₗ[L₂] V₀)
    (ha : ∀ x : Q₀, gaussianImage d R e (a x) = βQ(q) (1 ⊗ₜ[L₂] x)) : False := by
  apply gaussian_no_descent_from_values d R e q _ _ a ha
  · rw [← constantClass_one, hv, map_one]
  · have hz : z * z = -1 := by
      have hr := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 + 1 : Polynomial B₂))
      rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at hr
      rw [← pow_two]
      exact eq_neg_of_add_eq_zero_left hr
    rw [show gaussianZ = constantClass z from rfl, hv, ← map_mul, hz, map_neg, map_one]

end

end Masullo.Foundations.PrismaticSite.AOmega.Gaussian
