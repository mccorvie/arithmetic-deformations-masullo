module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Realization
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_GenericIso
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PointWitt
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmegaLiterature
import Masullo.PartI.Chapter3.Periods.EtaleComparison.IntegralEtaleBettiUnconditional

/-!
# The arithmetic integral models and their étale comparison

Paper: Complete I.3.5.3.2, pp. 103–104. Apply the Witt cone estimate
proved for the arithmetic models and for an arbitrary atlas of the
valuation point. This uses the coherent finite-cover and Artin
comparisons common to the q-crystalline and Betti legs.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open IntegralEtale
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

/-- Paper: Complete I.3.5.3.2, p. 103, BMS Theorem 5.7, p. 47.
Witt annihilation on the arithmetic model. -/
theorem arithmeticWitt {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g) :
    WittAnnihilation (cyclo d) (model d g s) :=
  wittAnnihilation_on_model d g s h (modelGeneric_isIso d g s h)
    (EtaleComparison.artinFiniteComparison p)
    (primitive_on_model_of_coherent d g
      (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.coherent s h)

/-- Paper: Complete I.3.5.3.2, p. 104, BMS Theorem 5.7, p. 47.
Witt annihilation on the actual split point, for any chosen atlas. -/
theorem valuationPointWitt
    (D : ModelCover (K := ℂ_[p.val]) (𝟙 (Spec (CommRingCat.of 𝒪[ℂ_[p.val]])))) :
    WittAnnihilation (cyclo d) D :=
  wittAnnihilation_on_point d D (modelGeneric_isIso d (𝟙 Base(N)) inferInstance inferInstance)
    (EtaleComparison.artinFiniteComparison p)
    (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.coherent

section Model

attribute [local instance] padicT

/-- Paper: Complete I.3.5.3.2, p. 103. The comparison specialized to the
model over the valuation ring given by the specified period data. -/
def modelIso {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (Tₚ ⊗[ℤ_[p.val]] integralH d g s i) ≃ₗ[Tₚ] formalH d g s h i :=
  have := smoothStructure d g s
  have := properStructure d g h
  (analyticToFormalOf d (model d g s) (arithmeticWitt d g s h) i).toLinearEquiv

theorem modelIso_natural {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y)
    (i : ℤ) (x : Tₚ ⊗[ℤ_[p.val]] integralH d Y.hom v i) :
    modelIso d X.hom u hX i ((integralPull d u v hY f i).baseChange Tₚ x) =
      formalPull d u v hX hY f i (modelIso d Y.hom v hY i x) := by
  have := properStructure d X.hom hX
  have := properStructure d Y.hom hY
  have := smoothStructure d X.hom u
  have := smoothStructure d Y.hom v
  exact ConcreteCategory.congr_hom (analyticToFormalOf_natural d (model d X.hom u)
    (model d Y.hom v) (arithmeticWitt d X.hom u hX) (arithmeticWitt d Y.hom v hY)
    (modelMap d f) (modelMap_over d f) i) x

/-- The comparison uses the Witt estimate on this arithmetic model. -/
theorem modelIso_apply_arithmetic {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (h : IsProper g) (i : ℤ) (x : Tₚ ⊗[ℤ_[p.val]] integralH d g s i) :
    have := smoothStructure d g s
    have := properStructure d g h
    modelIso d g s h i x =
      (analyticToFormalOf d (model d g s) (arithmeticWitt d g s h) i).hom x := by
  rfl

/-- `modelIso` is the BMS comparison `analyticToFormal` on the model. -/
theorem modelIso_apply {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (h : IsProper g) (i : ℤ) (x : Tₚ ⊗[ℤ_[p.val]] integralH d g s i) :
    have := smoothStructure d g s
    have := properStructure d g h
    modelIso d g s h i x = (analyticToFormal d (model d g s) i).hom x :=
  by
    intro _ _
    rw [analyticToFormal_eq_of d (model d g s) (arithmeticWitt d g s h)]
    rfl

end Model

attribute [local instance] padicRealization
local notation "TpE(" g "," n ")" => Tₚ ⊗[ℤ_[p.val]] etaleCohomology p g n

/-- Paper: Complete I.3.5.3.2, p. 103. The right side of the comparison
through the localized canonical arrow and the formal generic fibre. -/
def etaleToFormalLocalized {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (R : Realization d) (h : IsProper g) (n : ℕ) :
    TpE(g,n) ≃ₗ[Tₚ] formalH d g s h n :=
  (etaleToIntegral d g s R h n).baseChange ℤ_[p.val] Tₚ _ _ ≪≫ₗ modelIso d g s h n

theorem etaleToFormalLocalized_natural {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)
    (R : Realization d) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (n : ℕ) (x : TpE(Y.hom,n)) :
    etaleToFormalLocalized d X.hom u R hX n ((IntegralEtale.etalePullback p n f).baseChange Tₚ x) =
      formalPull d u v hX hY f n (etaleToFormalLocalized d Y.hom v R hY n x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    change modelIso d X.hom u hX n (a ⊗ₜ[ℤ_[p.val]] etaleToIntegral d X.hom u R hX n
      (IntegralEtale.etalePullback p n f x)) = _
    rw [etaleToIntegral_natural d u v R hX hY]
    exact modelIso_natural d u v hX hY f n (a ⊗ₜ[ℤ_[p.val]] etaleToIntegral d Y.hom v R hY n x)

/-- The localized étale side is `modelIso` after scalar extension of `etaleToIntegral`. -/
theorem etaleToFormalLocalized_apply {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (R : Realization d) (h : IsProper g) (n : ℕ) (x : TpE(g,n)) :
    etaleToFormalLocalized d g s R h n x =
      modelIso d g s h n ((etaleToIntegral d g s R h n).baseChange ℤ_[p.val] Tₚ _ _ x) :=
  by rfl

end Masullo.Complete.BettiLattices.ProperBetaBMS57
