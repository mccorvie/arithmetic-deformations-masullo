module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Stage

/-!
# Étale and Betti descriptions of the source of the localized canonical arrow

All coefficient comparisons in this file take place before the BMS
isomorphism to the formal endpoint.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => (Masullo.ADII.Scholze.valuationRing ℂ_[p.val])
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
local instance padicSource : Algebra ℤ_[p.val] Tₚ := (ProperBeta.padicScalars d).toAlgebra
local instance laurentSource : Algebra L(N) Tₚ := d.toTp.toAlgebra
local notation "TpE(" g "," n ")" => Tₚ ⊗[ℤ_[p.val]] etaleCohomology p g n
local notation "TpV(" g "," n ")" => Tₚ ⊗[L(N)] VY g n
local notation "TpQ(" g "," s "," n ")" => Tₚ ⊗[L(N)] QY g s n

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)


open IntegralEtale EtaleComparison
attribute [local instance] HasExt.standard

/-- The cohomology of the localized source on the chosen model. -/
@[expose] def localizedH (i : ℤ) : ModuleCat.{1} Tₚ :=
  (H₁(Tₚ,i)).obj (localizedSourceLarge d (model d g s))

/-- Its pullback is the one from the actual tower, extended and localized. -/
def localizedPull (hY : IsProper Y.hom) (f : X ⟶ Y) (i : ℤ) :
    localizedH d Y.hom v i →ₗ[Tₚ] localizedH d X.hom u i :=
  have := properStructure d Y.hom hY
  ((H₁(Tₚ,i)).map (sourcePullback d (model d X.hom u) (model d Y.hom v)
    (modelMap d f) (modelMap_over d f))).hom

open CategoryTheory.Limits in
theorem localized_negative (i : ℤ) (hi : i < 0) : IsZero (localizedH d g s i) := by
  apply IsZero.of_iso _ (sourceIso d (model d g s) i).symm
  have := ModuleCat.subsingleton_of_isZero (analyticH_negative d (model d g s) i hi)
  exact ModuleCat.isZero_of_subsingleton _

variable (C : FiniteComparison d) (e : Embeddings p)

/-- Paper: Complete I.3.5.3.2, p. 103. The étale description via Sch1
on the finite stages, the derived inverse limit and flat base change. -/
def etaleToSource (h : IsProper g) (n : ℕ) : TpE(g,n) ≃ₗ[Tₚ] localizedH d g s n :=
  (etaleToIntegral d g s (realization d C) h n).baseChange ℤ_[p.val] Tₚ _ _ ≪≫ₗ
    (sourceIso d (model d g s) n).toLinearEquiv

theorem etaleToSource_natural (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (n : ℕ) (x : TpE(Y.hom,n)) :
    etaleToSource d X.hom u C hX n ((IntegralEtale.etalePullback p n f).baseChange Tₚ x) =
      localizedPull d u v hY f n (etaleToSource d Y.hom v C hY n x) := by
  have := properStructure d Y.hom hY
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    change (sourceIso d (model d X.hom u) n).hom
      (a ⊗ₜ[ℤ_[p.val]] etaleToIntegral d X.hom u (realization d C) hX n
        (IntegralEtale.etalePullback p n f x)) = _
    rw [etaleToIntegral_natural d u v (realization d C) hX hY]
    exact ConcreteCategory.congr_hom (sourceIso_natural d (model d X.hom u)
      (model d Y.hom v) (modelMap d f) (modelMap_over d f) n)
      (a ⊗ₜ[ℤ_[p.val]] etaleToIntegral d Y.hom v (realization d C) hY n x)

/-- Betti description of the same localized source. -/
def bettiToSource (h : IsProper g) (n : ℕ) : TpV(g,n) ≃ₗ[Tₚ] localizedH d g s n :=
  (etaleToBetti d g s e h n).symm.trans (etaleToSource d g s C h n)

theorem bettiToSource_natural (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (n : ℕ) (x : TpV(Y.hom,n)) :
    bettiToSource d X.hom u C e hX n ((fBStar n f).baseChange Tₚ x) =
      localizedPull d u v hY f n (bettiToSource d Y.hom v C e hY n x) := by
  obtain ⟨y,rfl⟩ := (etaleToBetti d Y.hom v e hY n).surjective x
  rw [← etaleToBetti_natural d u v e hX hY f]
  simp only [bettiToSource, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact etaleToSource_natural d u v C hX hY f n y

end Masullo.Complete.BettiLattices.ProperBetaBMS57
