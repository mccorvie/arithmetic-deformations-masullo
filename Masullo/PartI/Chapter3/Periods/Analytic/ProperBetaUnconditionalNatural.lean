module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoverTaylorQData
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperObjectwiseComparison
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaUnconditionalNatural_Imports

/-!
# Naturality of the specified comparison for smooth proper schemes

Paper: Complete, Theorem I.3.5.3.2, pp. 103–104, equation (I.3.5.3.6).
We identify the comparison on each proper scheme with the composite through
formal cohomology and use naturality on the two sides of that composite.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory AlgebraicGeometry
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic objectwiseLaurent objectwisePadic

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "Tₚ" => Localization.Away d.μ

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The localized crystalline leg,
using cover descent and compatibility with pullback on proper models. -/
def unconditionalLocalizedQ : LocalizedQ d :=
  localizedQOfCover d (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.coherent
    (coverTaylorQData (cyclo d)) (formalCoverPullbackCompatibility (cyclo d))
    (properPullbackCompatibility_direct d)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The natural crystalline-to-étale
comparison before the change of algebraically closed field. -/
def unconditionalComparison : ProperBeta.Comparison d :=
  comparison d (unconditionalRealization d) (unconditionalLocalizedQ d)

private theorem objectwise_apply {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (h : IsProper g) (n : ℕ) (x : Tₚ ⊗[L(N)] QY g s n) :
    properQToFormalObjectwise d g s h n x =
      (unconditionalLocalizedQ d).compare g s h n ((qIso d g s h n).hom x) := by
  rw [properQToFormalObjectwise_eq, unconditionalLocalizedQ,
    localizedQOfCover_compare d g _ _ (formalCoverPullbackCompatibility (cyclo d))
      (properPullbackCompatibility_direct d)]
  rfl

variable {X Y : Over Base(N)}

private theorem objectwise_natural (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (n : ℕ) (x : Tₚ ⊗[L(N)] QY Y.hom t n) :
    properQToFormalObjectwise d X.hom s hX n ((fQStar s t n f).baseChange Tₚ x) =
      formalPull d s t hX hY f n (properQToFormalObjectwise d Y.hom t hY n x) := by
  rw [objectwise_apply, objectwise_apply]
  exact (congrArg ((unconditionalLocalizedQ d).compare X.hom s hX n)
    (ConcreteCategory.congr_hom (qIso_natural d s t hX hY f n) x)).trans
      ((unconditionalLocalizedQ d).natural s t hX hY f n _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The specified period comparison
commutes with pullback along any morphism of smooth proper schemes, in every
integer degree, as in (I.3.5.3.6). -/
theorem properBetaObjectwise_natural (e : EtaleComparison.Embeddings p)
    (s : Smooth X.hom) (t : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (i : ℤ) (f : X ⟶ Y) :
    (properBetaObjectwise d e X.hom s hX i).toLinearMap ∘ₗ (fQStar s t i f).baseChange Tₚ =
      (fBStar i f).baseChange Tₚ ∘ₗ (properBetaObjectwise d e Y.hom t hY i).toLinearMap := by
  cases i with
  | negSucc n =>
    have : Subsingleton (VY X.hom (.negSucc n)) :=
      inferInstanceAs (Subsingleton (L(N) ⊗[ℤ] PUnit))
    exact Subsingleton.elim _ _
  | ofNat n =>
    erw [properBetaObjectwise_ofNat d e X.hom s hX n,
      properBetaObjectwise_ofNat d e Y.hom t hY n]
    apply LinearMap.ext
    intro x
    apply (unconditionalBettiToFormal d X.hom s e hX n).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    erw [unconditionalBettiToFormal_natural d s t e hX hY f n, LinearEquiv.apply_symm_apply,
      objectwise_natural d s t hX hY f]

end Masullo.Complete.BettiLattices.ProperBetaBMS57
