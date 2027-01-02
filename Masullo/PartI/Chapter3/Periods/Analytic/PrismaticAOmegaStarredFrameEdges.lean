module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrameValue
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredEdges
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Tower

/-!
# The Jackson comparison on the full set of frame labels

Paper: Complete, I.3.5.3.1, p. 102, via BS Theorem 17.2.
On pure wedges the evaluation after the framed comparison is the
original Jackson map followed by extension of the Witt coefficients.
Every wedge containing an auxiliary label has zero coefficient.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame

open CategoryTheory Masullo.ADII Masullo.ADII.Affine MvPolynomial
open scoped TensorProduct

local notation "S" => Polynomial ℤ
open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "d" => VerySmallFrame.d F
local notation "m" => Finset.card (VerySmallFrame.units F)
local notation "R" => S ⊗[ℤ] E.obj

local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" => Stage(l, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "j₀" => functions l (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "b" => coeff c F

open JacksonLog Masullo.ADI.Primewise
local notation "V" => units c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b V
local notation "B" => Completed c b U
local notation "W" => WittVector l (PreTilt T l)
local notation "W₀" => WittVector l (PreTilt O l)
local notation "W₁" => WittVector l (PreTilt B l)
local notation "θ" => WittVector.fontaineTheta T l
local notation "θ₀" => WittVector.fontaineTheta B l
local notation "H" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "Ap" => AdicCompletion (phIdeal p S) S

open TopRep PeriodChart Masullo.ADII.ToricPresentation
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid
local notation "μ" => WittVector.teichmuller l (Cyclo.ε c) - 1
local notation "D" => point c F
local notation "ι₀" => Fin.castLEOrderEmb (Nat.le_add_right (VerySmallFrame.d F) (Finset.card F.units))

theorem liftWitt_jackson (n : ℕ) (x : (Fin n ↪o Fin d) → H) (I : Fin n ↪o Fin d) :
    liftWitt c F ((jacksonToTower c F).f n (includeCoeff p (periodScalars c) (periodIdeal c) x) I) =
      towerScalars c b V (μ) ^ n * (∏ j, towerTeich c b V ((I.trans ι₀) j)) *
        specialize c F (x I) := by
  rw [jacksonToTower_apply]
  change liftWitt c F (towerScalars c b U ((μ) ^ n) * hPoint c F _) = _
  rw [map_mul, liftWitt_scalar, map_pow, ← RingHom.comp_apply, ← specialize_eq,
    map_mul, map_prod, ← mul_assoc]
  simp only [specialize_coord]
  rfl

theorem framed_coord (n : ℕ) (x : (framed F).L.X n) (I : Fin n ↪o Fin d) :
    ((framed F).comparison ≫ (presentation F).eta ≫ (D).total).f n x (I.trans ι₀) =
      liftWitt c F ((jacksonToTower c F).f n
        (includeCoeff p (periodScalars c) (periodIdeal c) x) I) := by
  refine ((D).jackson_edge n ((framed F).comparison.f n x) (I.trans ι₀)).trans ?_
  refine Eq.trans ?_ (liftWitt_jackson c F n x I).symm
  rw [(framed F).comparison_coord]
  exact congrArg (_ * ·) (specialize_section c F (x I)).symm

theorem framed_aux (n : ℕ) (x : (framed F).L.X n) (J : Fin n ↪o Fin (d+m))
    (aux : ∃ i, d ≤ (J i).val) :
    ((framed F).comparison ≫ (presentation F).eta ≫ (D).total).f n x J = 0 := by
  refine ((D).jackson_edge n ((framed F).comparison.f n x) J).trans ?_
  rw [(framed F).comparison_aux n x J aux]
  erw [map_zero (D).coordinates.vertex, mul_zero]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
