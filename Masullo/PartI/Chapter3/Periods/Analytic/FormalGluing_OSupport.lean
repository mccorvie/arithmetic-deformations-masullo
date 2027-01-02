module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCompletion
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeUnder
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Henselization
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Algebra.Polynomial.Laurent
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Imports

/-!
# Cohomology with support is invariant under completion

Paper: Complete Theorem I.3.5.3.2, p. 103. For every ring `R`, every natural number `p` and every
nonzero `m`, the map from `R` to its `p`-adic completion induces an isomorphism on étale
cohomology with coefficients `ℤ/m` and support in the special fibre. No noetherian or torsion
hypothesis is needed. The proof does not use descent for arc covers. It uses

* descent for finitely presented valuation covers, from the comparison of étale and h cohomology;
* continuity of étale cohomology, which extends descent to all valuation covers;
* the detection of comparisons on absolutely integrally closed valuation rings, where étale
  excision and henselization give the result.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport LiftConstants
universe u

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The map from a ring to its `p`-adic completion is
an isomorphism modulo every power of `p`. -/
public theorem unit_iso_mod (p : ℕ) (R : CommRingCat.{u}) :
    IsoModPowers p ((unit p).app R) := by
  let I : Ideal R := Ideal.span {(p : R)}
  have hs (y : AdicCompletion I R) :
      ∃ x : R, (p : AdicCompletion I R) ∣ y - algebraMap R (AdicCompletion I R) x := by
    obtain ⟨z, hz⟩ := (bijective p R).surjective (Ideal.Quotient.mk _ y)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x, Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hz.symm)⟩
  constructor
  · intro n
    change ∀ x : R, (p : AdicCompletion I R)^n ∣ algebraMap R (AdicCompletion I R) x →
      (p : R)^n ∣ x
    intro x hx
    obtain ⟨y, hy⟩ := hx
    have h := congrArg (AdicCompletion.evalₐ I n) hy
    have h0 : AdicCompletion.evalₐ I n (algebraMap R (AdicCompletion I R) x) =
        Ideal.Quotient.mk _ x := (AdicCompletion.evalₐ I n).commutes x
    have h1 : Ideal.Quotient.mk (I ^ n) ((p : R)^n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
    rw [map_pow, map_natCast] at h1
    have h2 : Ideal.Quotient.mk (I ^ n) x = 0 := by
      refine h0.symm.trans (h.trans ?_)
      refine (map_mul (AdicCompletion.evalₐ I n) _ _).trans ?_
      rw [map_pow, map_natCast, h1, zero_mul]
    have h3 := Ideal.Quotient.eq_zero_iff_mem.mp h2
    rw [Ideal.span_singleton_pow] at h3
    exact Ideal.mem_span_singleton.mp h3
  · intro n
    change ∀ y : AdicCompletion I R, ∃ x : R,
      (p : AdicCompletion I R)^n ∣ y - algebraMap R (AdicCompletion I R) x
    induction n with
    | zero => exact fun y ↦ ⟨0, by rw [pow_zero]; exact one_dvd _⟩
    | succ n ih =>
      intro y
      obtain ⟨x, z, hz⟩ := ih y
      obtain ⟨t, w, hw⟩ := hs z
      refine ⟨x + (p : R)^n * t, w, ?_⟩
      rw [map_add, map_mul, map_pow, map_natCast, ← sub_sub, hz, ← mul_sub, hw, pow_succ, mul_assoc]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Étale cochains with coefficients `ℤ/m`, for `m`
nonzero, satisfy Čech descent for all valuation covers of rings. -/
public theorem etale_descentAll (m : ℕ) [NeZero m] :
    ValuativeUnder.DescentAll (etale.{u} m) :=
  descentAll_of_presented m fun a hv hf ↦ descends_finitePresentation m a hv hf

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every map of rings which is an isomorphism modulo
all powers of `p` induces an isomorphism on étale cohomology with support in the special fibre. -/
public theorem support_iso_mod (p m : ℕ) [NeZero m] {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : IsoModPowers p f) : QuasiIso ((supported p (etale.{u} m)).map f) :=
  iso_mod_quasi p m (etale_descentAll m) f hf

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Étale cohomology with coefficients `ℤ/m`, for `m`
nonzero, and support in the special fibre does not change when a ring is replaced by its `p`-adic
completion. -/
public theorem support_completion (p m : ℕ) [NeZero m] (R : CommRingCat.{u}) :
    QuasiIso ((supported p (etale.{u} m)).map ((unit p).app R)) :=
  support_iso_mod p m _ (unit_iso_mod p R)

section Examples
variable (p : ℕ) [Fact p.Prime] (k : ℕ)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The case of the affine line over the ring of
integers of `ℂ_p`, with coefficients `ℤ/pᵏ`. -/
public theorem support_completion_line :
    QuasiIso ((supported p (etale.{0} (p ^ k))).map
      ((unit p).app (CommRingCat.of (Polynomial (PadicComplexInt p))))) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  exact support_completion p (p ^ k) _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The case of the punctured line over the ring of
integers of `ℂ_p`, with coefficients `ℤ/pᵏ`. -/
public theorem support_completion_overlap :
    QuasiIso ((supported p (etale.{0} (p ^ k))).map
      ((unit p).app (CommRingCat.of (LaurentPolynomial (PadicComplexInt p))))) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  exact support_completion p (p ^ k) _

end Examples

end Masullo.Complete.BettiLattices.FormalGluing.Support
