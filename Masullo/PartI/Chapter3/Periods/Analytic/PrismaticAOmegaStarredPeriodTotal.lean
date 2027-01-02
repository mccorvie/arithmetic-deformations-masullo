module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Scalars

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodChange
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCochainValues

/-!
# Integral scalar extension of the starred total map

Paper: Complete, I.3.5.3.1, p. 102. The map from the two-directional
total complex into the Koszul complex of the labelled tower extends over
the completed polynomial base and then over the period ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine
open Masullo.ADII.Scholze.ToricNerve Hab.PeriodNormalization Hab.TaylorBaseChange
open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open JacksonLog Masullo.ADI.Primewise PeriodChart ToricPresentation PeriodChange
open IntegralSource
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic blockValuationNonunit blockValuationComplete
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid

local notation "S" => Polynomial ℤ
local notation "d" => VerySmallFrame.d F
local notation "m" => Finset.card (VerySmallFrame.units F)
local notation "b" => coeff c F
local notation "U" => presentation F
local notation "V" => units c F
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "W₀" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "a₀" => towerBase c b V
local notation "K" => towerKoszul c b V
local notation "D₀" => Frame.point c F
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "H" => Functor.mapHomologicalComplex hCompletion (ComplexShape.up ℕ)
local notation "L" => Functor.mapHomologicalComplex (ModuleCat.extendScalars PB) (ComplexShape.up ℕ)

theorem periodScalarEq :
    (PB).comp (algebraMap S Sh) = Starred.scalar c :=
  (scalarAgreement c).trans <| RingHom.ext fun s => scalar_period c s

private theorem separated_witt (y : W)
    (hy : ∀ n : ℕ, ∃ z : W, y = wittScalar c a₀ (h ^ n) * z) : y = 0 := by
  have := complete_joint c a₀
  apply IsHausdorff.haus' (I := joint c a₀)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨z, hz⟩ := hy n
  rw [hz, map_pow]
  exact Ideal.mul_mem_right z _ (Ideal.pow_mem_pow (joint_h c a₀ _ (wittScalar_X c a₀)) n)

theorem separated_koszul (n : ℕ) : Separated (Starred.scalar c) ((K).X n) := by
  intro y hy
  change (show (Fin n ↪o Fin (d + m)) → W from y) = 0
  funext j
  apply separated_witt c F
  intro r
  obtain ⟨z,hz⟩ := hy r
  refine ⟨z j, ?_⟩
  refine (congrFun hz j).trans ?_
  rw [wittScalar_apply, ← towerScalars_eq]
  rfl

/-- Comparison on the scalar extension of the total complex. -/
def periodTotal : (L).obj ((H).obj (U).affineTotal) ⟶ K :=
  PeriodChange.change PB (Starred.scalar c) (periodScalarEq c) (separated_koszul c F)
    ((U).termwise_h_complete _ (Or.inr (Or.inl rfl))) (D₀).towerTotal

theorem periodTotal_element (n : ℕ) (x : (U).affineTotal.X n) :
    ((periodTotal c F).f n).hom (element PB ((U).affineTotal.X n) x) =
      (show (K).X n from ((D₀).towerTotal.f n).hom x) :=
  change_element PB (Starred.scalar c) (periodScalarEq c) (separated_koszul c F)
    ((U).termwise_h_complete _ (Or.inr (Or.inl rfl))) (D₀).towerTotal n x

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
