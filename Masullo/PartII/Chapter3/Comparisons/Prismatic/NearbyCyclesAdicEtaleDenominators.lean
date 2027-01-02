module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# Clearing denominators in a standard étale equation

Auxiliary algebra for Complete, Theorem II.3.8.4.1, p. 211. A change of variable
by a power of p makes the monic equation integral. The polynomial defining the
open subset uses the same change of variable and a separate scalar factor.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open Polynomial

variable {A R : Type*} [CommRing A] [CommRing R]

section Scaling

private theorem scale_comp (f : R[X]) (p n : ℕ) :
    (f.scaleRoots ((p : R) ^ n)).comp (C ((p : R) ^ n) * X) =
      C ((p : R) ^ (n * f.natDegree)) * f := by
  rw [comp, scaleRoots_eval₂_mul, eval₂_C_X, pow_mul, ← map_pow]

private theorem scaled_derivative {f H : R[X]} {p n : ℕ} (hp : IsUnit (p : R))
    (h : H.comp (C ((p : R) ^ n) * X) = C ((p : R) ^ (n * f.natDegree)) * f) :
    (derivative H).comp (C ((p : R) ^ n) * X) =
      C ((p : R) ^ (n * (f.natDegree - 1))) * derivative f := by
  apply ((hp.pow n).map (C : R →+* R[X])).mul_left_cancel
  have e := congrArg derivative h
  rw [derivative_comp, derivative_C_mul, derivative_X, mul_one, derivative_C_mul] at e
  rw [e]
  by_cases hd : f.natDegree = 0
  · simp only [derivative_of_natDegree_zero hd, mul_zero]
  rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_comm, ← Nat.mul_succ,
    Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]

variable [Algebra A R] (p : ℕ) [IsLocalization.Away (p : A) R]

private theorem monic_scale_lift (f : R[X]) (hf : f.Monic) :
    ∃ (n : ℕ) (F : A[X]), F.Monic ∧ F.natDegree = f.natDegree ∧
      F.map (algebraMap A R) = f.scaleRoots ((p : R) ^ n) := by
  have h := IsLocalization.scaleRoots_commonDenom_mem_lifts (.powers (p : A)) f
    (by rw [hf.leadingCoeff]; exact one_mem _)
  obtain ⟨n, hn⟩ := (IsLocalization.commonDenom (.powers (p : A)) f.support f.coeff).property
  rw [← hn, map_pow, map_natCast] at h
  obtain ⟨F, hF, hd, hm⟩ := lifts_and_natDegree_eq_and_monic h ((monic_scaleRoots_iff _).mpr hf)
  exact ⟨n, F, hm, hd.trans (natDegree_scaleRoots _ _), hF⟩

private theorem open_scale_lift (g : R[X]) (n : ℕ) :
    ∃ (k : ℕ) (G : A[X]), (G.map (algebraMap A R)).comp (C ((p : R) ^ n) * X) =
      C ((p : R) ^ k) * g := by
  obtain ⟨_, ⟨m, rfl⟩, h⟩ := IsLocalization.integerNormalization_spec (.powers (p : A))
    (g.scaleRoots ((p : R) ^ n))
  refine ⟨m + n * g.natDegree, IsLocalization.integerNormalization (.powers (p : A))
    (g.scaleRoots ((p : R) ^ n)), ?_⟩
  rw [h, ← IsScalarTower.algebraMap_smul R, smul_eq_C_mul, map_pow, map_natCast,
    C_mul_comp, scale_comp, ← mul_assoc, ← map_mul, ← pow_add]

end Scaling

variable [Algebra A R]

/-- Clear denominators in a monic equation and an arbitrary open condition
over a localization away from p. The lift preserves the degree of the equation,
and the last identity gives the derivative after the change of variable. -/
theorem etale_clear_denominators (p : ℕ) [IsLocalization.Away (p : A) R]
    (f g : R[X]) (hf : f.Monic) :
    ∃ (n k : ℕ) (F G : A[X]), F.Monic ∧ F.natDegree = f.natDegree ∧
      (F.map (algebraMap A R)).comp (C ((p : R) ^ n) * X) =
        C ((p : R) ^ (n * f.natDegree)) * f ∧
      (G.map (algebraMap A R)).comp (C ((p : R) ^ n) * X) =
        C ((p : R) ^ k) * g ∧
      ((derivative F).map (algebraMap A R)).comp (C ((p : R) ^ n) * X) =
        C ((p : R) ^ (n * (f.natDegree - 1))) * derivative f := by
  obtain ⟨n, F, hm, hd, hF⟩ := monic_scale_lift (A := A) p f hf
  obtain ⟨k, G, hG⟩ := open_scale_lift (A := A) p g n
  have he := (congrArg (fun H : R[X] ↦ H.comp (C ((p : R) ^ n) * X)) hF).trans
    (scale_comp f p n)
  refine ⟨n, k, F, G, hm, hd, he, hG, ?_⟩
  have hu := IsLocalization.Away.algebraMap_isUnit (S := R) (p : A)
  rw [map_natCast] at hu
  rw [← derivative_map]
  exact scaled_derivative hu he

section Evaluation

variable {B : Type*} [CommRing B] {p n k : ℕ} {f : R[X]} {F : A[X]}

private theorem eval_scaled
    (h : (F.map (algebraMap A R)).comp (C ((p : R) ^ n) * X) = C ((p : R) ^ k) * f)
    {a : A →+* B} {b : R →+* B} (hb : b.comp (algebraMap A R) = a) (z : B) :
    F.eval₂ a ((p : B) ^ n * z) = (p : B) ^ k * f.eval₂ b z := by
  have e := congrArg (eval₂ b z) h
  rwa [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, eval₂_map, hb, eval₂_mul, eval₂_C,
    map_pow, map_pow, map_natCast] at e

private theorem map_eval {D : Type*} [CommRing D] (a : A →+* D) (i : D →+* B)
    (v : D) (H : A[X]) :
    i (H.eval₂ a v) = H.eval₂ (i.comp a) (i v) := by
  rw [← eval₂_map, eval₂_at_apply, eval_map]

end Evaluation

section Roots

variable {p n k : ℕ} {f g : R[X]} {F G : A[X]}
variable {W : Type*} [CommRing W] [IsDomain W]

/-- A root in the fraction field becomes integral after scaling, even when
no simplicity or open condition is imposed on the root. -/
theorem etale_scaled_root [IsIntegrallyClosed W] (a : A →+* W)
    (b : R →+* FractionRing W)
    (hb : b.comp (algebraMap A R) = (algebraMap W (FractionRing W)).comp a)
    (hm : F.Monic)
    (hF : (F.map (algebraMap A R)).comp (C ((p : R) ^ n) * X) = C ((p : R) ^ k) * f)
    (z : FractionRing W) (hz : f.eval₂ b z = 0) :
    ∃ t : W, algebraMap W (FractionRing W) t = (p : FractionRing W) ^ n * z ∧
      F.eval₂ a t = 0 := by
  have he := eval_scaled hF hb z
  rw [hz, mul_zero] at he
  have hi : IsIntegral W ((p : FractionRing W) ^ n * z) := by
    refine ⟨F.map a, hm.map a, ?_⟩
    rwa [eval₂_map]
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨t, ht, IsFractionRing.injective W (FractionRing W) ?_⟩
  rwa [map_eval, ht, map_zero]

/-- Nonvanishing at a fraction-field point persists at its integral multiple.
Apply this separately to the derivative and to the polynomial cutting out the open. -/
theorem etale_scaled_nonzero (a : A →+* W) (b : R →+* FractionRing W)
    (hb : b.comp (algebraMap A R) = (algebraMap W (FractionRing W)).comp a)
    (hp : (p : W) ≠ 0)
    (hF : (F.map (algebraMap A R)).comp (C ((p : R) ^ n) * X) = C ((p : R) ^ k) * f)
    {z : FractionRing W} {t : W}
    (ht : algebraMap W (FractionRing W) t = (p : FractionRing W) ^ n * z)
    (hz : f.eval₂ b z ≠ 0) : F.eval₂ a t ≠ 0 := by
  have h : (p : FractionRing W) ≠ 0 := by
    rw [← map_natCast (algebraMap W (FractionRing W))]
    exact (map_ne_zero_iff _ (IsFractionRing.injective W _)).mpr hp
  intro he
  have e := map_eval a (algebraMap W (FractionRing W)) t F
  rw [ht, eval_scaled hF hb, he, map_zero] at e
  exact mul_ne_zero (pow_ne_zero k h) hz e.symm

/-- Divide a solution by the chosen power of p in any localization of D
away from p. Only the image of the open condition has to be a unit. -/
theorem etale_unscale_solution {D E : Type*} [CommRing D] [CommRing E] [Algebra D E]
    [IsLocalization.Away (p : D) E] (a : A →+* D) (b : R →+* E)
    (hb : b.comp (algebraMap A R) = (algebraMap D E).comp a)
    {m : ℕ}
    (hF : (F.map (algebraMap A R)).comp (C ((p : R) ^ n) * X) = C ((p : R) ^ m) * f)
    (hG : (G.map (algebraMap A R)).comp (C ((p : R) ^ n) * X) = C ((p : R) ^ k) * g)
    (v : D) (hv : F.eval₂ a v = 0) (hg : IsUnit (algebraMap D E (G.eval₂ a v))) :
    let y := IsLocalization.Away.invSelf (S := E) (p : D) ^ n * algebraMap D E v
    f.eval₂ b y = 0 ∧ IsUnit (g.eval₂ b y) := by
  intro y
  have hy : (p : E) ^ n * y = algebraMap D E v := by
    dsimp only [y]
    rw [← mul_assoc, ← mul_pow, ← map_natCast (algebraMap D E),
      IsLocalization.Away.mul_invSelf, one_pow, one_mul]
  have hu := IsLocalization.Away.algebraMap_isUnit (S := E) (p : D)
  rw [map_natCast] at hu
  constructor
  · apply (hu.pow m).mul_left_cancel
    rw [← eval_scaled hF hb, hy, ← map_eval, hv, map_zero, mul_zero]
  · rw [map_eval, ← hy, eval_scaled hG hb] at hg
    exact isUnit_of_mul_isUnit_right hg

end Roots

universe u

/-- A pointed standard étale equation over A[1/p] yields a monic equation
over A with a root in W. The derivative and the polynomial defining the open
are nonzero there. Every integral solution lying in the open after inverting p
gives a solution of the original equation.
The maps out of the localization are explicit so this applies to any choice
of the induced maps on punctured spectra. -/
theorem etale_scaled_equation (p : ℕ) [IsLocalization.Away (p : A) R]
    {W : Type*} [CommRing W] [IsDomain W] [IsIntegrallyClosed W]
    (a : A →+* W) (hp : (p : W) ≠ 0) (b : R →+* FractionRing W)
    (hb : b.comp (algebraMap A R) = (algebraMap W (FractionRing W)).comp a)
    (f g : R[X]) (z : FractionRing W) (hf : f.Monic) (hz : f.eval₂ b z = 0)
    (hd : (derivative f).eval₂ b z ≠ 0) (hg : g.eval₂ b z ≠ 0) :
    ∃ (F G : A[X]) (t : W) (n : ℕ), F.Monic ∧ F.natDegree = f.natDegree ∧
      algebraMap W (FractionRing W) t = (p : FractionRing W) ^ n * z ∧
      F.eval₂ a t = 0 ∧ (derivative F).eval₂ a t ≠ 0 ∧ G.eval₂ a t ≠ 0 ∧
      ∀ {D : Type u} [CommRing D] (c : A →+* D) (d : R →+* Localization.Away (p : D)),
        d.comp (algebraMap A R) = (algebraMap D (Localization.Away (p : D))).comp c →
        ∀ v : D, F.eval₂ c v = 0 →
          IsUnit (algebraMap D (Localization.Away (p : D)) (G.eval₂ c v)) →
          ∃ y : Localization.Away (p : D), f.eval₂ d y = 0 ∧ IsUnit (g.eval₂ d y) := by
  obtain ⟨n, k, F, G, hm, hdeg, hF, hG, hder⟩ := etale_clear_denominators (A := A) p f g hf
  obtain ⟨t, ht, hroot⟩ := etale_scaled_root a b hb hm hF z hz
  refine ⟨F, G, t, n, hm, hdeg, ht, hroot, etale_scaled_nonzero a b hb hp hder ht hd,
    etale_scaled_nonzero a b hb hp hG ht hg, ?_⟩
  intro D _ c d hcomp v hv hu
  exact ⟨_, etale_unscale_solution c d hcomp hF hG v hv hu⟩

end Masullo.Foundations.PrismaticSite.AdicConstants
