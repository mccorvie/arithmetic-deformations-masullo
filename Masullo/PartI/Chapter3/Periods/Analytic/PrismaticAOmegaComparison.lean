module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Coordinates
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Pullback
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Values

/-!
# Prismatic comparison on smooth affine models

Paper: Complete I.3.5.3.1–2, pp. 102–104 and BS Theorem 17.2, p. 117.
The affine comparison is parameterized by the integral coordinate
calculation on the enlarged tower. Its localization can be tested on
constant classes of the Gaussian model. The Betti compatibility below
specifies the normalization of the additive realization.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.Gaussian

open CategoryTheory GlobalComparison InvertMu
open Masullo.Complete.BettiLattices ProperBetaBMS57 EtaleComparison
open scoped TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "A" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance primeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three) [PeriodPair (cyclo d)] (R : Realization d) (e : Embeddings three)
local instance comparisonW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local instance comparisonAlgebra : Algebra L₂ T₃ := d.toTp.toAlgebra
local notation "c" => cyclo d
local notation "L" => invertMu (periodMu c)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat (Localization.Away (periodMu c)) : Type 2) 0
local notation "βQ(" q ")" => qToFormal d gaussian.hom gs q gp 0

/-- Paper: Complete I.3.5.3.2, p. 104. The degree-zero calculation
gives the obstruction once evaluation on the affine model agrees with
the two Betti coordinates of the proper comparison on constant series. -/
theorem no_descent_of_degreeZero {h : PeriodCech.Normalization c}
    (a : PrismaticAOmegaComparisonDataOfIntegral c h) (q : LocalizedQ d)
    (s : Set.Ici (frame.completedUnits (.period c))) :
    letI := nonunit c rfl s
    ∀ (u : DegreeZeroTest c s h (T₃ × T₃)),
      (∀ x : A, gaussianPeriodValues d R e (βQ(q) (1 ⊗ₜ[L₂] constantClass x)) =
        u.output (((H).map (formalToProEtaleLocalized c algebra).hom)
          (((L) ⋙ (H)).map (a.iso algebra).hom (u.input x)))) →
      ∀ b : Q₀ ≃ₗ[L₂] V₀,
        (∀ x : Q₀, gaussianImage d R e (b x) = βQ(q) (1 ⊗ₜ[L₂] x)) → False := by
  let := nonunit c rfl s
  intro u hu b hb
  obtain ⟨v,hv⟩ := degreeZero_ring a u
  exact no_descent_of_ring d R e q v (fun x => (hu x).trans (hv x)) b hb

end Masullo.Foundations.PrismaticSite.AOmega.Gaussian
