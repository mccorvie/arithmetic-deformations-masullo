module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFraction
import Masullo.PartI.Chapter3.PrimeComparison.CompletedPrimeComplex.Envelopes

/-!
# Evaluating a toric coefficient algebra

Paper: Complete, I.3.3.2.1, p. 90 and I.3.5.3.1, p. 102.
The chosen lifts are fixed by Frobenius up to p-th power. A relation
need only vanish modulo the principal kernel before Frobenius.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII TauCeti TauCeti.DeltaRing MvPolynomial

local notation "S" => Polynomial ℤ
variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)
  (p : Nat.Primes) [Fact p.val.Prime] {M : Type} [CommRing M] [DeltaRing p.val M]

local notation "P" => MvPolynomial (Fin r) S
local notation "φ" => DeltaRing.frobenius p.val M

private theorem polynomial_delta (f : P →+* M) (hp : IsRegular (p.val : M))
    (hq : φ (f (C Polynomial.X)) = f (C Polynomial.X) ^ p.val)
    (hx : ∀ j, φ (f (X j)) = f (X j) ^ p.val) :
    letI := U.toAmbient.deltaRing p
    IsDeltaMap p.val f := by
  let := U.toAmbient.deltaRing p
  rw [isDeltaMap_iff_comp_frobenius hp]
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    have he : DeltaRing.frobenius p.val P (C Polynomial.X) = (C Polynomial.X) ^ p.val :=
      (U.toAmbient.frobenius_deltaRing p _).trans (U.adams_q _ p.property.ne_zero)
    simp only [RingHom.comp_apply, he, map_pow, hq]
  · intro i
    have he : DeltaRing.frobenius p.val P (X i) = X i ^ p.val :=
      (U.toAmbient.frobenius_deltaRing p _).trans (U.toric p i)
    simp only [RingHom.comp_apply, he, map_pow, hx]

variable (I : Ideal M) [IsAdicComplete I M]

/-- Extension criterion from a polynomial point and its reduction. -/
theorem polynomial_evaluation {T : Type} [CommRing T] (θ : M →+* T) (ξ : M)
    (hθ : RingHom.ker θ = Ideal.span {ξ}) (f : P →+* M)
    (hp : IsRegular (p.val : M)) (hpi : (p.val : M) ∈ I) (hh : f (C h) ∈ I)
    (hq : φ (f (C Polynomial.X)) = f (C Polynomial.X) ^ p.val)
    (hx : ∀ j, φ (f (X j)) = f (X j) ^ p.val)
    (hd : φ ξ = f (C (qInt p.val))) (hr : IsRegular (φ ξ))
    (a : R →+* T) (ha : θ.comp f = a.comp U.ε.toRingHom) :
    ∃ g : U.coeff →+* M, ∀ b, g (U.polynomial b) = f b := by
  have hy (x : U.J) : f (C (qInt p.val)) ∣ φ (f x) := by
    rw [← hd]
    apply map_dvd
    rw [← Ideal.mem_span_singleton, ← hθ, RingHom.mem_ker]
    exact (RingHom.congr_fun ha x).trans ((congrArg a
      (show U.ε.toRingHom x = 0 from x.property)).trans (map_zero a))
  obtain ⟨l, hl⟩ := U.exists_primeFactorEvaluation p f (polynomial_delta U p f hp hq hx) I hh
    inferInstance (hd ▸ hr) hy
  have hmem : l (algebraMap P (U.primeFactor p) (C h)) ∈ I := (hl _).symm ▸ hh
  obtain ⟨g, hg⟩ := extend_polynomial U p I l hpi hmem
  exact ⟨g, fun b => (hg b).trans (hl b)⟩

/-- Evaluate all the coefficients with prescribed scalars and lifts of the variables. -/
theorem toric_evaluation {T : Type} [CommRing T] (θ : M →+* T) (ξ : M)
    (hθ : RingHom.ker θ = Ideal.span {ξ}) (sc : S →+* M) (u : Fin r → M)
    (hp : IsRegular (p.val : M)) (hpi : (p.val : M) ∈ I) (hh : sc h ∈ I)
    (hq : φ (sc Polynomial.X) = sc Polynomial.X ^ p.val)
    (hx : ∀ j, φ (u j) = u j ^ p.val)
    (hd : φ ξ = sc (qInt p.val)) (hr : IsRegular (φ ξ))
    (a : R →+* T) (ha : ∀ s, θ (sc s) = a (algebraMap S R s))
    (hb : ∀ i, θ (u i) = a (U.ε (X i))) :
    ∃ g : U.coeff →+* M, (∀ s, g (U.polynomial (C s)) = sc s) ∧
      ∀ i, g (U.polynomial (X i)) = u i := by
  let f := eval₂Hom sc u
  have hC (s : S) : f (C s) = sc s := eval₂Hom_C _ _ _
  have hX (i : Fin r) : f (X i) = u i := eval₂Hom_X' _ _ _
  have ht : θ.comp f = a.comp U.ε.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro s
      change θ (f (C s)) = a (U.ε (C s))
      rw [hC, ha]
      exact congrArg a (U.ε.commutes s).symm
    · intro i
      change θ (f (X i)) = a (U.ε (X i))
      rw [hX, hb]
  obtain ⟨g, hg⟩ := polynomial_evaluation U p I θ ξ hθ f hp hpi (by rw [hC]; exact hh)
    (by rw [hC]; exact hq) (fun j => by rw [hX]; exact hx j)
    (hd.trans (hC _).symm) hr a ht
  exact ⟨g, fun s => (hg _).trans (hC s), fun i => (hg _).trans (hX i)⟩

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
