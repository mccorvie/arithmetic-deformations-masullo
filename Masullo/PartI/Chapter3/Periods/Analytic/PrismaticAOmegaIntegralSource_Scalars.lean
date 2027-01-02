module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Change
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Regular
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Period
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.ComparisonDerived
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Nerve
import TauCeti.RingTheory.Regular.Pair
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Smooth.Flat
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Envelope

/-!
# The two scalar extensions of the framed complex

Both extensions send q to the Teichmüller representative of ε. The
natural comparison of the termwise completions is the identity on the
original coefficients in this sense.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze Masullo.ADI.Primewise
open Masullo.ADII.Scholze.PrimeAction Masullo.ADII.Scholze.ToricNerve JacksonLog PeriodChart
open Hab.PeriodNormalization Hab.TaylorBaseChange RingTheory.Sequence
open CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped NormedField Valued TensorProduct Pointwise

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local instance sourceValuationNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance sourceValuationComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "W" => WittVector p.val (PreTilt 𝒪[Cyclo.C c] p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "I" => JacksonLog.periodIdeal c
local notation "Ap" => AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ)


local notation "π₀" => RingHom.comp (periodScalars c) (algebraMap S Ap)
local notation "HC" => ToricPresentation.hCompletion
local notation "E" => ModuleCat.extendScalars PB
local notation "G" => completedExtension p (periodScalars c) I

private theorem eq_of_h {B : Type} [CommRing B] (f g : S →+* B) (w : f h = g h) : f = g := by
  apply Polynomial.ringHom_ext
  · intro n
    rw [show Polynomial.C n = (n : S) by simp, map_intCast, map_intCast]
  · rw [show h = (Polynomial.X : S) - 1 from rfl, map_sub, map_sub, map_one, map_one] at w
    exact sub_left_inj.mp w

/-- The scalar maps agree on the original polynomial ring, including q. -/
theorem scalarAgreement : (PB).comp (algebraMap S Sh) = π₀ := by
  exact eq_of_h _ _ ((periodBase_h p.val c.C c.ε c.roots).trans (periodScalars_h c).symm)

/-- The factorization through the h-adic completion. -/
@[expose] def taylorExtension : Extension (π₀) I where
  J := Ih
  fg := Submodule.fg_span_singleton _
  β := PB
  comp := scalarAgreement c
  le := by
    apply le_trans _ (periodScalars_le c)
    exact Ideal.map_mono (Ideal.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert_of_mem _ rfl)))

/-- The factorization through the joint completion. -/
@[expose] def jacksonExtension : Extension (π₀) I where
  J := phIdeal p S
  fg := Ideal.fg_of_isNoetherianRing _
  β := periodScalars c
  comp := rfl
  le := periodScalars_le c

/-- The termwise change to the scalar model of the period Jackson complex. -/
def scalarComparison : HC ⋙ E ⋙ complete I ≅ G :=
  (taylorExtension c).comparison (jacksonExtension c) (periodIdeal_fg c)

theorem scalarComparison_hom_image (M : ModuleCat.{0} S) (x : M) :
    (scalarComparison c).hom.app M ((taylorExtension c).image M x) =
      includeCoeff p (periodScalars c) I x :=
  (taylorExtension c).comparison_hom_image (jacksonExtension c) (periodIdeal_fg c) M x

private theorem regular_of_dvd {B : Type} [CommRing B] {t a b : B}
    (hreg : IsWeaklyRegular B [t,b]) (hd : a ∣ b) : IsWeaklyRegular B [t,a] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hreg ⊢
  refine ⟨hreg.1, ?_⟩
  obtain ⟨z, rfl⟩ := hd
  intro x y e
  apply hreg.2
  dsimp only at e ⊢
  rw [mul_comm, mul_smul, mul_smul, e]

/-- The weakly regular sequence (p,μ) gives (p,ξ) by divisibility. -/
theorem periodRegular : IsWeaklyRegular W [(p.val : W), c.ξ] := by
  rw [period_xi_eq c]
  exact regular_of_dvd (period_mu_regular p.val c.C c.ε c.roots).toIsWeaklyRegular
    ⟨_, (xi_spec p.val c.C c.ε c.roots).symm⟩

private theorem flat_extension {R B : Type} [CommRing R] [CommRing B] (f : R →+* B)
    (M : ModuleCat.{0} R) (h : Module.Flat R M) :
    Module.Flat B ((ModuleCat.extendScalars f).obj M) := by
  let := f.toAlgebra
  exact Module.Flat.baseChange R B M

/-- Flat extension on the intermediate Taylor complex. -/
theorem frameFlat {d : ℕ} {A : Type} [CommRing A] [Algebra S A] (T : EtaleFrame d A)
    (n : ℕ) : Module.Flat Sh ((HC).obj (T.L.X n)) := by
  classical
  have : Algebra.Smooth S A := Affine.smooth_of_frame T
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing S A
  let R := AdicCompletion (Ideal.span {algebraMap S A h}) A
  have : Module.Flat S R := Module.Flat.trans S A _
  have : Module.Flat S ((Fin n ↪o Fin d) → R) := Module.Flat.trans S R _
  exact completed_flat (M := (Fin n ↪o Fin d) → R) Ih

/-- The regularity tests for derived completion hold on every degree of
the framed complex, including after classical termwise completion. -/
theorem frameRegular {d : ℕ} {A : Type} [CommRing A] [Algebra S A] (T : EtaleFrame d A)
    (n : ℕ) :
    PairRegular (p.val : W) c.ξ ((E).obj ((HC).obj (T.L.X n))) ∧
      PairRegular (p.val : W) c.ξ ((complete I).obj ((E).obj ((HC).obj (T.L.X n)))) := by
  have hit := flat_extension PB _ (frameFlat T n)
  exact @complete_flat_pair _ _ _ _ _ hit (periodRegular c)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource
