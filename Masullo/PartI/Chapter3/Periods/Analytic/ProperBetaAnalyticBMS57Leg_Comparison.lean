module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Ends
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Realization

/-!
# Composition of localized comparisons

The comparison for completed q-cohomology is only used after inverting μ.
The other input concerns the two constructions of integral analytic cohomology.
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
local instance padicComparison : Algebra ℤ_[p.val] Tₚ := (ProperBeta.padicScalars d).toAlgebra
local instance laurentComparison : Algebra L(N) Tₚ := d.toTp.toAlgebra
local notation "TpE(" g "," n ")" => Tₚ ⊗[ℤ_[p.val]] etaleCohomology p g n
local notation "TpV(" g "," n ")" => Tₚ ⊗[L(N)] VY g n
local notation "TpQ(" g "," s "," n ")" => Tₚ ⊗[L(N)] QY g s n

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)


open IntegralEtale EtaleComparison
open Masullo.ADI.Scholze
attribute [local instance] HasExt.standard

variable (R : Realization d) (q : LocalizedQ d) (e : Embeddings p)

section Milnor

/-- On algebraic continuous cohomology we use the derived limit with its given projections. -/
def fromAlgebraicLimit (h : IsProper g) (n : ℕ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (ProperBeta.etaleMilnor p g).obj ≃+ integralH d g s n :=
  (ProperBeta.derivedLimitEquiv p g n (artinFiniteComparison p) s h).trans
    (etaleToIntegral d g s R h n).toAddEquiv

theorem fromAlgebraicLimit_natural (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (n : ℕ) (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (ProperBeta.etaleMilnor p Y.hom).obj) :
    fromAlgebraicLimit d X.hom u R hX n
      (ProperBeta.derivedLimitPullback p n (artinFiniteComparison p) u hX f x) =
    integralPull d u v hY f n (fromAlgebraicLimit d Y.hom v R hY n x) := by
  exact (congrArg (etaleToIntegral d X.hom u R hX n)
    (ProperBeta.derivedLimitEquiv_natural p n (artinFiniteComparison p) u v hX hY f x)).trans
      (etaleToIntegral_natural d u v R hX hY f n _)

end Milnor

/-- The Betti leg using the same embeddings for every model. -/
def bettiToFormal (h : IsProper g) (n : ℕ) : TpV(g,n) ≃ₗ[Tₚ] formalH d g s h n :=
  (etaleToBetti d g s e h n).symm.trans (etaleToFormalLocalized d g s R h n)

theorem bettiToFormal_natural (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (n : ℕ) (x : TpV(Y.hom,n)) :
    bettiToFormal d X.hom u R e hX n ((fBStar n f).baseChange Tₚ x) =
      formalPull d u v hX hY f n (bettiToFormal d Y.hom v R e hY n x) := by
  obtain ⟨y,rfl⟩ := (etaleToBetti d Y.hom v e hY n).surjective x
  rw [← etaleToBetti_natural d u v e hX hY f]
  simp only [bettiToFormal, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact etaleToFormalLocalized_natural d u v R hX hY f n y

/-- The Betti leg is the inverse Artin comparison followed by the localized étale side. -/
theorem bettiToFormal_apply (h : IsProper g) (n : ℕ) (x : TpV(g,n)) :
    bettiToFormal d g s R e h n x =
      etaleToFormalLocalized d g s R h n ((etaleToBetti d g s e h n).symm x) :=
  by rfl

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The localized q-side
and the inverse of the localized étale side form the square (I.3.5.3.6). -/
def comparison : ProperBeta.Comparison d where
  beta g s h n := (qToFormal d g s q h n).trans (etaleToFormalLocalized d g s R h n).symm
  natural u v hX hY n f := by
    apply LinearMap.ext
    intro x
    apply (etaleToFormalLocalized d _ u R hX n).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    rw [etaleToFormalLocalized_natural d u v R hX hY f, LinearEquiv.apply_symm_apply,
      qToFormal_natural d u v q hX hY f]

include R q

/-- Paper: Complete I.3.5.3.2, p. 103. The period predicate at the specified prime. -/
theorem crystalline_etale_periods (h : IsProper g) (n : ℕ) :
    HasEtalePeriods g n (QY g s n) p d.hpN :=
  ProperBeta.crystalline_etale_periods d (comparison d R q) g s h n

local notation "D(" N ")" => PowerSeries B(N)

/-- Paper: Complete I.3.5.3.2, p. 104. The cokernel comparison in the
coordinates of the chosen projections, including their change by α. -/
theorem crystalline_etale_cokernel (n : ℕ) (f : X ⟶ Y)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) :
    letI : Algebra D(N) Tₚ := ((algebraMap d.W Tₚ).comp d.dw).toAlgebra
    Nonempty ((Tₚ ⊗[D(N)] (cohomologyD X.hom u n ⧸ (qPullback u v n f).range)) ≃ₗ[Tₚ]
      (Tₚ ⊗[ℤ_[p.val]] (etaleCohomology p X.hom n ⧸ (ProperBeta.chosenPullback p n f).range))) :=
  ProperBeta.crystalline_etale_cokernel d (comparison d R q) u v n f hX hY

end Masullo.Complete.BettiLattices.ProperBetaBMS57
