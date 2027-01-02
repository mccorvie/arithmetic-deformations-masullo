module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Functions
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Charts
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Split
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Differential forms on the charts of the projective line

Complete, §II.3.8.1, p. 206.

The one-forms on the charts `X₀ ≠ 0` and `X₁ ≠ 0` are free on `dT` and `dS`, and those on the
overlap are free on `dT`. Since `S = T⁻¹`, the form `f(S) dS` restricts to `-f(T⁻¹) T⁻² dT`, and
`dS / S = -dT / T`. We deduce contractions of the difference `ω₁ - ω₀` of restrictions to the
overlap for functions and for one-forms. Forms of higher degree vanish.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct LaurentPolynomial

universe u

variable (k : Type u) [CommRing k]

section OneForms

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The form `f dt` for elements `f` and `t` of an algebra. -/
@[expose] def oneForm (t : R) : R →ₗ[R] ⋀[R]^1 (KaehlerDifferential k R) :=
  LinearMap.toSpanSingleton R _
    (exteriorPower.ιMulti R 1 fun _ => KaehlerDifferential.D k R t)

variable {k R}

theorem oneForm_apply (t f : R) :
    oneForm k R t f = f • exteriorPower.ιMulti R 1 fun _ => KaehlerDifferential.D k R t := by rfl

private theorem oneEquiv_oneForm (t f : R) :
    exteriorPower.oneEquiv R _ (oneForm k R t f) = f • KaehlerDifferential.D k R t := by
  rw [oneForm_apply, map_smul, exteriorPower.oneEquiv_ιMulti]

theorem pullForms_oneForm {T : Type u} [CommRing T] [Algebra k T] (φ : R →ₐ[k] T) (t f : R) :
    pullForms φ 1 (oneForm k R t f) = oneForm k T (φ t) (φ f) := by
  rw [oneForm_apply, pullForms_smul, pullForms_apply]
  rfl

/-- A trivialization of the differentials gives one of the one-forms. -/
private def oneFormEquiv (e : R ≃ₗ[R] KaehlerDifferential k R) :
    R ≃ₗ[R] ⋀[R]^1 (KaehlerDifferential k R) :=
  e.trans (exteriorPower.oneEquiv R _).symm

private theorem oneFormEquiv_apply (t : R) (e : R ≃ₗ[R] KaehlerDifferential k R)
    (h : e 1 = KaehlerDifferential.D k R t) (f : R) :
    oneFormEquiv e f = oneForm k R t f := by
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  rw [oneEquiv_oneForm, ← h, ← map_smul, smul_eq_mul, mul_one]
  rfl

private theorem higher_forms (e : R ≃ₗ[R] KaehlerDifferential k R) (j : ℕ) :
    Subsingleton (⋀[R]^(j + 2) (KaehlerDifferential k R)) := by
  refine exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := R)
    (fun _ : Unit => e 1) ?_ (j + 2) ?_
  · rw [Set.range_const, eq_top_iff]
    intro x _
    obtain ⟨f, rfl⟩ := e.surjective x
    exact Submodule.mem_span_singleton.mpr ⟨f, by rw [← map_smul, smul_eq_mul, mul_one]⟩
  · rw [Nat.card_unique]; omega

end OneForms

open LaurentPolynomial Polynomial

private def polyEquiv : k[X] ≃ₗ[k[X]] KaehlerDifferential k k[X] :=
  (KaehlerDifferential.polynomialEquiv k).symm

private theorem polyEquiv_one : polyEquiv k 1 = KaehlerDifferential.D k k[X] X := by
  rw [polyEquiv, KaehlerDifferential.polynomialEquiv_symm, one_smul]

private theorem laurentTower : IsScalarTower k k[X] k[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq fun c => (Polynomial.toLaurent_C c).symm

private theorem laurentEtale : Algebra.FormallyEtale k[X] k[T;T⁻¹] :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X : k[X]))

private def laurentEquiv : k[T;T⁻¹] ≃ₗ[k[T;T⁻¹]] KaehlerDifferential k k[T;T⁻¹] :=
  have := laurentTower k
  have := laurentEtale k
  ((TensorProduct.AlgebraTensorModule.rid k[X] k[T;T⁻¹] k[T;T⁻¹]).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) (polyEquiv k))).trans
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] k[T;T⁻¹])

private theorem laurentEquiv_one :
    laurentEquiv k 1 = KaehlerDifferential.D k k[T;T⁻¹] (T 1) := by
  have := laurentTower k
  have := laurentEtale k
  have e : KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] k[T;T⁻¹]
      (1 ⊗ₜ KaehlerDifferential.D k k[X] X) = KaehlerDifferential.D k k[T;T⁻¹] (T 1) := by
    rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearEquiv.apply_symm_apply, algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
  rw [← polyEquiv_one] at e
  exact e

private def polyForms : k[X] ≃ₗ[k] ⋀[k[X]]^1 (KaehlerDifferential k k[X]) :=
  (oneFormEquiv (polyEquiv k)).restrictScalars k

private theorem polyForms_apply (f : k[X]) : polyForms k f = oneForm k k[X] X f :=
  oneFormEquiv_apply X (polyEquiv k) (polyEquiv_one k) f

private def laurentForms : k[T;T⁻¹] ≃ₗ[k] ⋀[k[T;T⁻¹]]^1 (KaehlerDifferential k k[T;T⁻¹]) :=
  (oneFormEquiv (laurentEquiv k)).restrictScalars k

private theorem laurentForms_apply (f : k[T;T⁻¹]) :
    laurentForms k f = oneForm k k[T;T⁻¹] (T 1) f :=
  oneFormEquiv_apply (T 1) (laurentEquiv k) (laurentEquiv_one k) f

/-- On the overlap `dS = -T⁻² dT`. -/
theorem oneForm_inverse (f : k[T;T⁻¹]) :
    oneForm k k[T;T⁻¹] (T (-1)) f = oneForm k k[T;T⁻¹] (T 1) (-(f * T (-2))) := by
  apply (exteriorPower.oneEquiv _ _).injective
  rw [oneEquiv_oneForm, oneEquiv_oneForm]
  have h : KaehlerDifferential.D k k[T;T⁻¹] (T 1 * T (-1)) = 0 := by
    rw [← T_add]
    exact (KaehlerDifferential.D k k[T;T⁻¹]).map_one_eq_zero
  rw [Derivation.leibniz] at h
  have h' := congrArg ((T (-1) : k[T;T⁻¹]) • ·) h
  simp only [smul_add, smul_smul, ← T_add, smul_zero] at h'
  rw [neg_add_cancel, T_zero, one_smul] at h'
  rw [eq_neg_of_add_eq_zero_left h', smul_neg, neg_smul, smul_smul]
  rfl

/-- The constant forms of degree zero. -/
@[expose] def constantForm (R : Type u) [CommRing R] [Algebra k R] :
    k →ₗ[k] ⋀[R]^0 (KaehlerDifferential k R) :=
  ((zeroForm k R).restrictScalars k).toLinearMap ∘ₗ Algebra.linearMap k R

/-- Paper: Complete §II.3.8.1, p. 206. Functions on the charts of the projective line. The
difference of restrictions to the overlap is surjective and its kernel consists of the constants. -/
def zeroFormsSplit : SplitKernel (pullForms (restrictZero k) 0) (pullForms (restrictOne k) 0)
    (constantForm k k[X]) (constantForm k k[X]) :=
  (functionsSplit k).congr ((zeroForm k k[X]).restrictScalars k)
    ((zeroForm k k[X]).restrictScalars k) ((zeroForm k k[T;T⁻¹]).restrictScalars k)
    (LinearEquiv.refl k k) (fun f => pullForms_zeroForm (restrictZero k) f)
    (fun f => pullForms_zeroForm (restrictOne k) f) (fun _ => rfl) (fun _ => rfl)

/-- The form `dT / T` on the overlap of the two charts. -/
@[expose] def logForm : ⋀[k[T;T⁻¹]]^1 (KaehlerDifferential k k[T;T⁻¹]) :=
  oneForm k k[T;T⁻¹] (T 1) (T (-1))

/-- Exchanging the charts changes the sign: `dS / S = -dT / T`. -/
theorem logForm_inverse : oneForm k k[T;T⁻¹] (T (-1)) (T 1) = -logForm k := by
  rw [oneForm_inverse, ← T_add, map_neg]
  rfl

/-- Paper: Complete §II.3.8.1, p. 206. One-forms on the charts of the projective line. The
difference `ω₁ - ω₀` of restrictions to the overlap is injective and its cokernel is free on the
class of `dT / T`. -/
def oneFormsSplit : SplitCokernel (pullForms (restrictZero k) 1) (pullForms (restrictOne k) 1)
    (LinearMap.toSpanSingleton k _ (logForm k)) :=
  (differentialsSplit k).congr (polyForms k) (polyForms k) (laurentForms k)
    (LinearEquiv.refl k k)
    (fun f => by
      rw [polyForms_apply, pullForms_oneForm, restrictZero_X, laurentForms_apply]
      rfl)
    (fun f => by
      rw [polyForms_apply, pullForms_oneForm, restrictOne_X, laurentForms_apply, oneForm_inverse]
      rfl)
    (fun c => by
      have e : laurentForms k (T (-1)) = logForm k := laurentForms_apply k _
      refine Eq.trans ?_ ((laurentForms k).map_smul c (T (-1))).symm
      rw [e]
      rfl)

theorem polynomial_higher_forms (j : ℕ) :
    Subsingleton (⋀[k[X]]^(j + 2) (KaehlerDifferential k k[X])) :=
  higher_forms (polyEquiv k) j

theorem laurent_higher_forms (j : ℕ) :
    Subsingleton (⋀[k[T;T⁻¹]]^(j + 2) (KaehlerDifferential k k[T;T⁻¹])) :=
  higher_forms (laurentEquiv k) j

end Masullo.ADIV.PrimeComparison.LineCohomology
