module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Normalization
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Product
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.IntegralEtaleBettiUnconditional
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Imports

/-!
# Conditional assembly of the proper comparison

Paper: Complete Theorems I.3.5.3.2 and I.3.5.3.3, pp. 103–105. Specialize the
pasting to proper analytification and integral Artin comparison. The input
`NaturalMaps` still requires the two maps and their naturality squares.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IntegralEtale EtaleComparison
open scoped TensorProduct

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

/-- The input period data exist for every allowed prime, by the same
root-system construction as in Complete Theorem I.3.5.3.1, p. 102. -/
theorem periodData_exists (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime] (hpN : ¬ p.val ∣ N.val) :
    Nonempty (PeriodData N p) := by
  obtain ⟨h, ha, ε, hε, _⟩ := Masullo.ADII.Scholze.periodRing_witness p.val
  exact ⟨{ hpN := hpN, nonunit := h, adic := ha, ε := ε, hε := hε }⟩

/-- Paper: Sch1 Theorem 9.3, p. 75. The proper algebraic-to-analytic map
on the chosen scheme cover is invertible in each finite coordinate. -/
def properPresentation (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime] : AnalyticData N p where
  cover g _h := ProperBeta.schemeCover (pullback.snd g (padicSpec p N))
  finite g _h n k := ProperBeta.scholze1_9_3_proper_etale_comparison
    (pullback.snd g (padicSpec p N)) _ k n

section

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p}
  (m : NaturalMaps d (properPresentation N p))
  {Z : Scheme.{0}} (g : Z ⟶ Base(N)) {X Y : Over Base(N)}

local notation "T" => Localization.Away (PeriodData.μ d)
local instance assemblyLaurent : Algebra L(N) T := d.toTp.toAlgebra
local instance assemblyPadic : Algebra ℤ_[p.val] T := (ProperBeta.padicScalars d).toAlgebra

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Retain the natural
family with its integral étale endpoint. -/
def comparison (hq : m.QIso) (hb : m.BMSIso) : ProperBeta.Comparison d :=
  m.assemble hq hb

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The objectwise period consequence. -/
theorem crystalline_etale_periods (hq : m.QIso) (hb : m.BMSIso)
    (s : Smooth g) (h : IsProper g) (n : ℕ) :
    HasEtalePeriods g n (QY g s n) p d.hpN :=
  ProperBeta.crystalline_etale_periods d (comparison m hq hb) g s h n

/-- Form of the period consequence with the prime-to-N hypothesis and
without a preselected root system. -/
theorem crystalline_etale_periods_away (s : Smooth g) (h : IsProper g) (n : ℕ)
    (p : Nat.Primes) [Fact p.val.Prime] (hpN : ¬ p.val ∣ N.val)
    (u : ∀ d : PeriodData N p, NaturalMaps d (properPresentation N p))
    (hq : ∀ d, (u d).QIso) (hb : ∀ d, (u d).BMSIso) :
    HasEtalePeriods g n (QY g s n) p hpN := by
  obtain ⟨d⟩ := periodData_exists N p hpN
  exact crystalline_etale_periods (u d) g (hq d) (hb d) s h n

/-- Paper: Complete Theorems I.3.5.3.2–3, pp. 104–105. The cokernel consequence
in the coordinates of the chosen integral projections. -/
theorem crystalline_etale_cokernel (hq : m.QIso) (hb : m.BMSIso)
    (s : Smooth X.hom) (t : Smooth Y.hom) (n : ℕ) (f : X ⟶ Y)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) :
    letI : Algebra D(N) T := ((algebraMap d.W T).comp d.dw).toAlgebra
    Nonempty ((T ⊗[D(N)] (cohomologyD X.hom s n ⧸ (qPullback s t n f).range)) ≃ₗ[T]
      (T ⊗[ℤ_[p.val]] (etaleCohomology p X.hom n ⧸ (ProperBeta.chosenPullback p n f).range))) :=
  ProperBeta.crystalline_etale_cokernel d (comparison m hq hb) s t n f hX hY

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Use the same embeddings and
integral Artin family in every degree. -/
def properBeta (hq : m.QIso) (hb : m.BMSIso) (e : Embeddings p)
    (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (T ⊗[L(N)] QY g s i) ≃ₗ[T] (T ⊗[L(N)] VY g i) :=
  beta d g (comparison m hq hb) e (artinFiniteComparison p) s h i

/-- Paper: Complete Theorem I.3.5.3.2, p. 104, equation (I.3.5.3.6). -/
theorem properBeta_natural (hq : m.QIso) (hb : m.BMSIso) (e : Embeddings p)
    (s : Smooth X.hom) (t : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (i : ℤ) (f : X ⟶ Y) :
    (properBeta m X.hom hq hb e s hX i).toLinearMap ∘ₗ (fQStar s t i f).baseChange T =
      (fBStar i f).baseChange T ∘ₗ (properBeta m Y.hom hq hb e t hY i).toLinearMap :=
  beta_natural d (comparison m hq hb) e (artinFiniteComparison p) s t hX hY i f

/-- The integral leg is the specified unconditional comparison through
the two proper restrictions, as seen on all finite projections. -/
theorem properBeta_nat (hq : m.QIso) (hb : m.BMSIso) (e : Embeddings p)
    (s : Smooth g) (h : IsProper g) (n : ℕ) :
    properBeta m g hq hb e s h n = (comparison m hq hb).beta g s h n ≪≫ₗ
      extendIntegral d g n (etaleBetti_unconditional e s h n) := by
  have he : etaleBetti e (artinFiniteComparison p) s h n = etaleBetti_unconditional e s h n := by
    have he' : (etaleBetti e (artinFiniteComparison p) s h n).symm.toLinearMap =
        (etaleBetti_unconditional e s h n).symm.toLinearMap := by
      apply TensorProduct.AlgebraTensorModule.curry_injective
      apply LinearMap.ext_ring
      apply LinearMap.ext
      intro x
      apply actualPi_ext p g n
      intro k
      exact (actualPi_etaleBetti_symm_of_properRestriction e (artinFiniteComparison p)
        properRestriction s h k n x).trans (actualPi_etaleBetti_symm_unconditional e s h k n x).symm
    exact congrArg LinearEquiv.symm (LinearEquiv.toLinearMap_injective he')
  exact (beta_nat d g (comparison m hq hb) e (artinFiniteComparison p) s h n).trans
    (congrArg (LinearEquiv.trans ((comparison m hq hb).beta g s h n))
      ((bettiLeg_eq d g e (artinFiniteComparison p) s h n).trans (congrArg (extendIntegral d g n) he)))

end

section

local notation "p₃" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "L₂" => L(2)
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0

variable {d : PeriodData 2 p₃} (m : NaturalMaps d (properPresentation 2 p₃))
  (e : Embeddings p₃)

local instance assemblyW : CommRing d.W := PeriodData.instCommRingW d
local notation "T" => Localization.Away (PeriodData.μ d)
local instance assemblyGaussian : Algebra L₂ T := d.toTp.toAlgebra

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Product compatibility follows
from two comparisons of classes in the generic fibre of the Gaussian model. -/
theorem properBeta_product (hq : m.QIso) (hb : m.BMSIso)
    (h₁ : agree (m.app gaussian.hom gs gp) e (artinFiniteComparison p₃) 0
      gaussianQOne ((values d).symm 1))
    (hz : agree (m.app gaussian.hom gs gp) e (artinFiniteComparison p₃) 0
      gaussianZ ((values d).symm (rootValue d e))) (x y : Q₀) :
    let b := properBeta m gaussian.hom hq hb e gs gp 0
    values d (b (1 ⊗ₜ[L₂] gaussianQMul x y)) =
      values d (b (1 ⊗ₜ[L₂] x)) * values d (b (1 ⊗ₜ[L₂] y)) := by
  refine gaussian_product d e (properBeta m gaussian.hom hq hb e gs gp 0) ?_ ?_ x y
  · exact (congrArg (values d) (beta_of_agree m hq hb e _ gs gp 0 _ _ h₁)).trans
      ((values d).apply_symm_apply _)
  · exact (congrArg (values d) (beta_of_agree m hq hb e _ gs gp 0 _ _ hz)).trans
      ((values d).apply_symm_apply _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. If the unit and lifted
root agree in the generic fibre, even the component at 3 cannot descend. -/
theorem gaussian_obstruction (hq : m.QIso) (hb : m.BMSIso)
    (h₁ : agree (m.app gaussian.hom gs gp) e (artinFiniteComparison p₃) 0
      gaussianQOne ((values d).symm 1))
    (hz : agree (m.app gaussian.hom gs gp) e (artinFiniteComparison p₃) 0
      gaussianZ ((values d).symm (rootValue d e))) (f : Q₀ ≃ₗ[L₂] V₀) :
    f.baseChange L₂ T _ _ ≠ properBeta m gaussian.hom hq hb e gs gp 0 :=
  gaussian_no_descent d _ (properBeta_product m e hq hb h₁ hz) f

end

end Masullo.Complete.BettiLattices.ProperBetaMaster
