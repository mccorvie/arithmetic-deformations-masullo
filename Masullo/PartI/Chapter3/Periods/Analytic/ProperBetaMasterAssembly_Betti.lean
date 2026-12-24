module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Reduction
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.IntegralEtaleBetti

/-!
# The Betti end of the proper comparison

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Extend the integral comparison
with its fixed embeddings to the specified period ring. Use the vanishing of
the two original cohomology groups in negative degrees.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory AlgebraicGeometry IntegralEtale EtaleComparison
open Masullo.ADI.Scholze Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

section
open TensorProduct.AlgebraTensorModule

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R T] [Algebra S T]
  {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℤ U] [Module ℤ V]

private def changeBase (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R T] [Algebra S T] (U : Type) [AddCommGroup U] [Module ℤ U] :
    (T ⊗[R] (R ⊗[ℤ] U)) ≃ₗ[T] (T ⊗[S] (S ⊗[ℤ] U)) :=
  cancelBaseChange ℤ R T T U ≪≫ₗ (cancelBaseChange ℤ S T T U).symm

private theorem changeBase_natural (a : U →ₗ[ℤ] V) (b : (S ⊗[ℤ] U) →ₗ[S] (S ⊗[ℤ] V))
    (hb : ∀ s x, b (s ⊗ₜ[ℤ] x) = s ⊗ₜ[ℤ] a x) :
    (changeBase R S T V).toLinearMap ∘ₗ (a.baseChange R).baseChange T =
      b.baseChange T ∘ₗ (changeBase R S T U).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun t u => ?_
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, changeBase,
      LinearEquiv.trans_apply, LinearMap.baseChange_tmul, cancelBaseChange_tmul,
      cancelBaseChange_symm_tmul, hb]
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

end

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Base(N)) {X Y : Over Base(N)}

local notation "T" => Localization.Away (PeriodData.μ d)
local instance bettiLaurent : Algebra L(N) T := d.toTp.toAlgebra
local instance bettiPadic : Algebra ℤ_[p.val] T := (ProperBeta.padicScalars d).toAlgebra

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Pass through the two scalar
extensions of integral singular cohomology in the prescribed order. -/
def bettiLeg (e : Embeddings p) (A : ArtinFiniteComparison p)
    (s : Smooth g) (h : IsProper g) (n : ℕ) :
    (T ⊗[ℤ_[p.val]] etaleCohomology p g n) ≃ₗ[T] (T ⊗[L(N)] VY g n) :=
  (etaleBetti e A s h n).baseChange ℤ_[p.val] T _ _ ≪≫ₗ
    changeBase ℤ_[p.val] L(N) T (bettiCoh g n)

/-- The naturality square for the last two comparisons of (I.3.5.3.6). -/
theorem bettiLeg_natural (e : Embeddings p) (A : ArtinFiniteComparison p)
    (s : Smooth X.hom) (t : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (n : ℕ) (f : X ⟶ Y) :
    (bettiLeg d X.hom e A s hX n).toLinearMap ∘ₗ (etalePullback p n f).baseChange T =
      (fBStar n f).baseChange T ∘ₗ (bettiLeg d Y.hom e A t hY n).toLinearMap := by
  have h := congrArg (LinearMap.baseChange T) (etaleBetti_naturality e A s t hX hY f n)
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
  have h' := changeBase_natural (R := ℤ_[p.val]) (S := L(N)) («T» := T)
    (bettiPullback n f) (fBStar n f) (fBStar_tmul n f)
  apply LinearMap.ext
  intro x
  exact (congrArg (changeBase ℤ_[p.val] L(N) T (bettiCoh X.hom n)) (LinearMap.congr_fun h x)).trans
    (LinearMap.congr_fun h' ((etaleBetti e A t hY n).baseChange ℤ_[p.val] T _ _ x))

open Masullo.Foundations in
private theorem negativeQ (s : Smooth g) (n : ℕ) : Subsingleton (QY g s (.negSucc n)) := by
  let Z₀ := smoothScheme g s
  have hz : Limits.IsZero (cohomologyHabiro g s (.negSucc n)) :=
    (ChartSite.globalSections Habiro (topology Z₀)).isZero_rightDerivedPlus_of_neg
      (completedSheaf Z₀) (.negSucc n) (Int.negSucc_lt_zero n)
  have : Subsingleton (cohomologyD g s (.negSucc n)) := ModuleCat.subsingleton_of_isZero hz
  exact inferInstanceAs (Subsingleton (L(N) ⊗[D(N)] cohomologyD g s (.negSucc n)))

private theorem negativeV (n : ℕ) : Subsingleton (VY g (.negSucc n)) :=
  inferInstanceAs (Subsingleton (L(N) ⊗[ℤ] PUnit))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Attach the integral étale–Betti
comparison for fixed embeddings and extend to all integer degrees. -/
def beta (c : ProperBeta.Comparison d) (e : Embeddings p) (A : ArtinFiniteComparison p)
    (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (T ⊗[L(N)] QY g s i) ≃ₗ[T] (T ⊗[L(N)] VY g i) :=
  match i with
  | .ofNat n => c.beta g s h n ≪≫ₗ bettiLeg d g e A s h n
  | .negSucc n =>
    have := negativeQ g s n
    have := negativeV g n
    LinearEquiv.ofSubsingleton _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 104, equation (I.3.5.3.6).
Pasting the two squares uses the actual integral étale pullback. -/
theorem beta_natural (c : ProperBeta.Comparison d) (e : Embeddings p) (A : ArtinFiniteComparison p)
    (s : Smooth X.hom) (t : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (i : ℤ) (f : X ⟶ Y) :
    (beta d X.hom c e A s hX i).toLinearMap ∘ₗ (fQStar s t i f).baseChange T =
      (fBStar i f).baseChange T ∘ₗ (beta d Y.hom c e A t hY i).toLinearMap := by
  cases i with
  | negSucc n =>
    have := negativeV X.hom n
    exact Subsingleton.elim _ _
  | ofNat n =>
    have h := c.natural s t hX hY n f
    have h' := bettiLeg_natural d e A s t hX hY n f
    apply LinearMap.ext
    intro x
    exact (congrArg (bettiLeg d X.hom e A s hX n) (LinearMap.congr_fun h x)).trans
      (LinearMap.congr_fun h' (c.beta Y.hom t hY n x))

/-- The nonnegative component uses the same integral map as the naturality proof. -/
theorem beta_nat (c : ProperBeta.Comparison d) (e : Embeddings p) (A : ArtinFiniteComparison p)
    (s : Smooth g) (h : IsProper g) (n : ℕ) :
    beta d g c e A s h n = c.beta g s h n ≪≫ₗ bettiLeg d g e A s h n := by rfl

/-- Extend any specified integral comparison and change scalar coefficients. -/
def extendIntegral (n : ℕ)
    (i : etaleCohomology p g n ≃ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] bettiCoh g n)) :
    (T ⊗[ℤ_[p.val]] etaleCohomology p g n) ≃ₗ[T] (T ⊗[L(N)] VY g n) :=
  i.baseChange ℤ_[p.val] T _ _ ≪≫ₗ changeBase ℤ_[p.val] L(N) T (bettiCoh g n)

theorem bettiLeg_eq (e : Embeddings p) (A : ArtinFiniteComparison p)
    (s : Smooth g) (h : IsProper g) (n : ℕ) :
    bettiLeg d g e A s h n = extendIntegral d g n (etaleBetti e A s h n) := by rfl

end Masullo.Complete.BettiLattices.ProperBetaMaster
