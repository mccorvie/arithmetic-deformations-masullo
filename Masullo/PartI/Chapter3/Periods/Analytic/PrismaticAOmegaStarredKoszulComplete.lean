module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredRegular
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredTower
public import Masullo.PartI.Chapter3.Absolute.Frobenius.FramedCompletion
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Derived completeness of the target of the period comparison

Paper: Complete, I.3.5.3.1, p. 102. The ordinary Koszul complex of the
labelled tower is complete for the actual pair of scalars on the period ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open TauCeti TauCeti.Perfectoid KummerTorus EnlargedKummer Masullo.ADII MvPolynomial
open scoped nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {A : Type} [CommRing A] [IsAdicComplete (Ideal.span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {r : ℕ} (V : Fin r → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b V)]
  [IsIntegralPerfectoid p.val (Completed c b V)]

open TauCeti.Huber CategoryTheory Masullo.ADII.Scholze DerivedCompletion
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "W₀" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local instance koszulValuationNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance koszulValuationComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
local notation "a₀" => towerBase c b V
local notation "K" => towerKoszul c b V
local notation "I" => Ideal.span {(p.val : W₀), c.ξ}

private theorem complete_tower :
    letI := (towerScalars c b V).toAlgebra
    IsAdicComplete I W := by
  letI := (towerScalars c b V).toAlgebra
  apply (IsAdicComplete.map_algebraMap_iff (S := W) I W).mp
  change IsAdicComplete (Ideal.map (towerScalars c b V) I) W
  erw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, towerScalars_eq]
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero (Starred.kernel c a₀)
  exact WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero
    (ϖ := (EtaleKummerTower.periodMap p.val a₀ c.ξ).coeff 0)
    (by rw [WittVector.coeff_p_zero]; exact dvd_zero _) (dvd_refl _)

theorem towerKoszul_complete :
    IsDerivedComplete I (DerivedCategory.Q.obj ((K).extend ComplexShape.embeddingUpNat)) := by
  apply FramedCompletion.derived_of_terms
  intro n
  letI := (towerScalars c b V).toAlgebra
  have : IsAdicComplete I W := complete_tower c b V
  change IsAdicComplete I ((Fin n ↪o Fin r) → W)
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
