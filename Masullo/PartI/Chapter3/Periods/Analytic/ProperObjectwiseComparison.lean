module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Ready
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison
public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Objectwise
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmegaLiterature

/-!
# Unconditional objectwise proper period comparison

Paper: Complete, Theorems I.3.5.3.2 and I.3.5.3.3, pp. 103–105.

Composes the three objectwise finite-cover comparison arrows:
1. `periodCover_iso_rlim_periodDiagramCoherent` (Roos derived limit commutation),
2. `coherentHabiroToTaylorIso_taylorDiagram` (coherent Habiro-to-Taylor diagram isomorphism),
3. `taylorToQDiagramIso` (idempotent descent from Taylor to the q-crystalline diagram),

with the single canonical Bhatt–Scholze Theorem 17.2 leaf
`bs_17_2_combined_prismatic_aomega_comparison` and the unconditional BMS Theorem 5.7 /
Scholze Theorem 9.3 / Artin right-hand leg (`ProperBetaFiniteComparison`).

This yields:
* `coverTaylorQObjectwiseIso`: the objectwise cover-level Taylor comparison isomorphism;
* `properEtaleComparisonObjectwise`: the objectwise crystalline-to-étale period isomorphism
  over `T_p = A_inf(𝒪_{ℂ_p})[1/μ]`;
* `properBetaObjectwise`: the specified objectwise period comparison
  `β_{Y,p} : T_p ⊗_L Q_Y^i ≃ T_p ⊗_L V_Y^i` in all integer degrees `i : ℤ`;
* `crystalline_etale_periods_unconditional`: the unconditional `HasEtalePeriods` witness
  discharging the period input to `BettiLatticesExact.exists_comparison` and Proposition I.3.5.3.3.

No literature theorem is asserted in this module.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory
open Masullo.Complete.BettiLattices

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16.
Objectwise cover-level comparison identifying finite descent `periodCover c Y U` with the
unbounded derived limit of the coherent q-crystalline diagram `qDiagram (.period c) Y U`. -/
def coverTaylorQObjectwiseIso {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) :
    periodCover c Y U ≅
      (coverDerivedLimit U.intersections (Ainf c)).obj (qDiagram (.period c) Y U) :=
  periodCover_iso_rlim_periodDiagramCoherent c Y U ≪≫
    (coverDerivedLimit U.intersections (Ainf c)).mapIso
      (coherentHabiroToTaylorIso_taylorDiagram c Y U ≪≫ taylorToQDiagramIso c Y U)

/-- Defining formula of `coverTaylorQObjectwiseIso`. -/
theorem coverTaylorQObjectwiseIso_hom {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) :
    (coverTaylorQObjectwiseIso c Y U).hom =
      (periodCover_iso_rlim_periodDiagramCoherent c Y U).hom ≫
        (coverDerivedLimit U.intersections (Ainf c)).map
          ((coherentHabiroToTaylorIso_taylorDiagram c Y U).hom ≫
            (taylorToQDiagramIso c Y U).hom) := by
  rfl

end Masullo.Foundations.PrismaticSite.AOmega

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory AlgebraicGeometry
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

section Objectwise

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local instance objectwiseLaurent : Algebra L(N) Tₚ := d.toTp.toAlgebra
local instance objectwisePadic : Algebra ℤ_[p.val] Tₚ := (ProperBeta.padicScalars d).toAlgebra

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Unconditional objectwise localized comparison
between `T_p ⊗_L Q_Y^n` and the formal `AΩ` cohomology `formalH d g s h n` via finite-cover
descent, coherent Habiro→Taylor→q-site comparison, and BS Theorem 17.2. -/
def properQToFormalObjectwise {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (h : IsProper g) (n : ℕ) :
    (Tₚ ⊗[L(N)] QY g s n) ≃ₗ[Tₚ] formalH d g s h n :=
  (qIso d g s h n).toLinearEquiv ≪≫ₗ
    (ULift.moduleEquiv (R := Tₚ) (M := localizedQH d g s n)).symm ≪≫ₗ
    (properLocalizedIsoOfIso d g
      (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.coherent
      (coverTaylorQObjectwiseIso (cyclo d)) s h n).toLinearEquiv

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Unconditional objectwise comparison between
localized crystalline cohomology and integral `p`-adic étale cohomology after extending scalars
to `T_p = A_inf(𝒪_{ℂ_p})[1/μ]`. -/
def properEtaleComparisonObjectwise {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (h : IsProper g) (n : ℕ) :
    (Tₚ ⊗[L(N)] QY g s n) ≃ₗ[Tₚ] (Tₚ ⊗[ℤ_[p.val]] etaleCohomology p g n) :=
  properQToFormalObjectwise d g s h n ≪≫ₗ (unconditionalEtaleToFormal d g s h n).symm

open Masullo.Foundations Masullo.ADII.Hab in
private theorem negativeQObjectwise {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (n : ℕ) :
    Subsingleton (QY g s (.negSucc n)) := by
  let Z₀ := smoothScheme g s
  have hz : Limits.IsZero (cohomologyHabiro g s (.negSucc n)) :=
    (ChartSite.globalSections Habiro
      (Masullo.Complete.CrystallineSite.topology Z₀)).isZero_rightDerivedPlus_of_neg
        (Masullo.Complete.CrystallineSite.completedSheaf Z₀) (.negSucc n) (Int.negSucc_lt_zero n)
  have : Subsingleton (cohomologyD g s (.negSucc n)) := ModuleCat.subsingleton_of_isZero hz
  exact inferInstanceAs (Subsingleton (L(N) ⊗[D(N)] cohomologyD g s (.negSucc n)))

private theorem negativeVObjectwise {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (n : ℕ) :
    Subsingleton (VY g (.negSucc n)) :=
  inferInstanceAs (Subsingleton (L(N) ⊗[ℤ] PUnit))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. For every smooth proper scheme `Y` over
`B = ℤ[1/N]`, prime `p ∤ N`, root-system data `d : PeriodData N p`, embeddings
`e : EtaleComparison.Embeddings p`, and integer degree `i : ℤ`, the specified period
comparison `β_{Y,p} : T_p ⊗_L Q_Y^i ≃ T_p ⊗_L V_Y^i` over `T_p = A_inf(𝒪_{ℂ_p})[1/μ]`. -/
def properBetaObjectwise (e : EtaleComparison.Embeddings p)
    {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (Tₚ ⊗[L(N)] QY g s i) ≃ₗ[Tₚ] (Tₚ ⊗[L(N)] VY g i) :=
  match i with
  | .ofNat n =>
    properQToFormalObjectwise d g s h n ≪≫ₗ (unconditionalBettiToFormal d g s e h n).symm
  | .negSucc n =>
    have := negativeQObjectwise g s n
    have := negativeVObjectwise g n
    LinearEquiv.ofSubsingleton _ _

/-- In nonnegative degrees, `properBetaObjectwise` factors as the crystalline-to-étale
comparison followed by the unconditional Artin comparison `etaleToBetti`. -/
theorem properBetaObjectwise_nat (e : EtaleComparison.Embeddings p)
    {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g) (n : ℕ) :
    properBetaObjectwise d e g s h (n : ℕ) =
      properEtaleComparisonObjectwise d g s h n ≪≫ₗ etaleToBetti d g s e h n := by
  ext x
  apply (unconditionalBettiToFormal d g s e h n).injective
  change (unconditionalBettiToFormal d g s e h n)
      ((unconditionalBettiToFormal d g s e h n).symm (properQToFormalObjectwise d g s h n x)) =
    bettiToFormal d g s (unconditionalRealization d) e h n
      (etaleToBetti d g s e h n ((unconditionalEtaleToFormal d g s h n).symm
        (properQToFormalObjectwise d g s h n x)))
  rw [LinearEquiv.apply_symm_apply, bettiToFormal_apply, LinearEquiv.symm_apply_apply]
  exact (LinearEquiv.apply_symm_apply (unconditionalEtaleToFormal d g s h n) _).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The objectwise crystalline-to-étale period
predicate at a specified prime `p ∤ N` with root-system data `d : PeriodData N p`. -/
theorem crystalline_etale_periods_of_data {Z : Scheme.{0}} (g : Z ⟶ Base(N))
    (s : Smooth g) (h : IsProper g) (n : ℕ) :
    HasEtalePeriods g n (QY g s n) p d.hpN :=
  ⟨d.nonunit, d.adic, d.ε, d.hε, ⟨properEtaleComparisonObjectwise d g s h n⟩⟩

/-- Defining formula of `properQToFormalObjectwise` (additive, task 2498). -/
theorem properQToFormalObjectwise_eq {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (h : IsProper g) (n : ℕ) :
    properQToFormalObjectwise d g s h n =
      (qIso d g s h n).toLinearEquiv ≪≫ₗ
        (ULift.moduleEquiv (R := Tₚ) (M := localizedQH d g s n)).symm ≪≫ₗ
        (properLocalizedIsoOfIso d g
          (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.coherent
          (coverTaylorQObjectwiseIso (cyclo d)) s h n).toLinearEquiv := by
  rfl

/-- The nonnegative branch of the specified comparison through formal cohomology. -/
theorem properBetaObjectwise_ofNat (e : EtaleComparison.Embeddings p)
    {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g) (n : ℕ) :
    properBetaObjectwise d e g s h (n : ℤ) =
      properQToFormalObjectwise d g s h n ≪≫ₗ (unconditionalBettiToFormal d g s e h n).symm := by
  rfl

end Objectwise

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Unconditional objectwise crystalline-to-étale
period comparison for every smooth proper scheme `Y` over `B = ℤ[1/N]`, degree `n : ℕ`,
and prime `p ∤ N`. -/
theorem crystalline_etale_periods_unconditional {N : ℕ+} {Z : Scheme.{0}}
    (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g) (n : ℕ)
    (p : Nat.Primes) [Fact p.val.Prime] (hpN : ¬ p.val ∣ N.val) :
    HasEtalePeriods g n (QY g s n) p hpN := by
  obtain ⟨hnu, ha, ε, hε, _⟩ := Masullo.ADII.Scholze.periodRing_witness p.val
  exact crystalline_etale_periods_of_data
    { hpN := hpN, nonunit := hnu, adic := ha, ε := ε, hε := hε } g s h n

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. For every prime `p ∤ N`, root-system data
`d : PeriodData N p` and embeddings `e : EtaleComparison.Embeddings p` exist independently of
`Y` and `i`, supplying the specified comparison `β_{Y,p}` simultaneously for all smooth proper
schemes `Y` over `B = ℤ[1/N]` and all integer degrees `i : ℤ`. -/
theorem properBetaObjectwise_exists (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime]
    (hpN : ¬ p.val ∣ N.val) :
    Nonempty (PeriodData N p × EtaleComparison.Embeddings p) := by
  obtain ⟨hnu, ha, ε, hε, _⟩ := Masullo.ADII.Scholze.periodRing_witness p.val
  obtain ⟨e⟩ := EtaleComparison.Embeddings.nonempty p
  exact ⟨⟨{ hpN := hpN, nonunit := hnu, adic := ha, ε := ε, hε := hε }, e⟩⟩

end Masullo.Complete.BettiLattices.ProperBetaBMS57
