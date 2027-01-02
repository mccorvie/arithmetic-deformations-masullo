module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredRegular
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredEvaluation
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# The unique toric evaluation in a perfectoid Witt test

Paper: Complete, I.3.5.3.1, p. 102.
Use a toric polynomial presentation and any chosen Teichmüller lifts
of its coordinates with the specified reduction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open TauCeti TauCeti.Perfectoid TauCeti.QCrys EtaleKummerTower Masullo.ADII MvPolynomial
open scoped nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "S" => Polynomial ℤ
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {T : Type} [CommRing T] [Fact ¬IsUnit (p.val : T)] [IsIntegralPerfectoid p.val T]
  (a : 𝒪[Cyclo.C c] →+* T)

local notation "l" => p.val
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "θ" => WittVector.fontaineTheta T p.val
local notation "φ" => DeltaRing.frobenius p.val (WittVector p.val (PreTilt T p.val))
local notation "B" => QBase.period c

/-- Scalar on the polynomial base of Taylor coefficients. -/
def scalar : S →+* WittVector l (PreTilt 𝒪[c.C] l) :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (B).q

theorem scalar_X : scalar c Polynomial.X = (B).q := Polynomial.eval₂_X _ _

/-- The reduction to the perfectoid ring is q = 1. -/
def wittScalar : S →+* W := (periodMap l a).comp (scalar c)

theorem wittScalar_apply (s : S) :
    wittScalar c a s = periodMap l a (scalar c s) := by rfl

theorem wittScalar_X : wittScalar c a Polynomial.X = periodMap l a (B).q :=
  congrArg (periodMap l a) (scalar_X c)

theorem frobenius_scalar :
    φ (wittScalar c a Polynomial.X) = wittScalar c a Polynomial.X ^ l := by
  rw [wittScalar_X]
  have he := (isDeltaMap_wittVector (periodMap p.val a)).map_frobenius
    (WittVector.teichmuller l c.ε)
  rw [frobenius_wittVector, WittVector.frobenius_teichmuller, map_pow] at he
  exact he.symm

theorem frobenius_parameter :
    φ (periodMap l a c.ξ) = wittScalar c a (qInt l) := by
  have he : wittScalar c a (qInt l) = qInteger (wittScalar c a Polynomial.X) l := by
    rw [qInteger_eq_sum, qInt_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ _
  rw [he, wittScalar_X, ← (isDeltaMap_wittVector _).map_frobenius, frobenius_wittVector,
    Cyclo.ξ, ← WittVector.frobeniusEquiv_apply, RingEquiv.apply_symm_apply, map_qInteger]
  rfl

theorem frobenius_regular : IsRegular (φ (periodMap l a c.ξ)) := by
  rw [frobenius_wittVector, ← WittVector.frobeniusEquiv_apply, isRegular_iff_mem_nonZeroDivisors]
  rw [← MulEquivClass.map_nonZeroDivisors (WittVector.frobeniusEquiv l (PreTilt T l))]
  exact ⟨_, IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span
    (kernel c a), rfl⟩

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

/-- Existence and uniqueness on the completed Taylor algebra. -/
theorem witt_evaluation (hp : (l : T) ∈ T⁰) (b : R →+* T)
    (hb : ∀ s : S, b (algebraMap S R s) = a (s.eval 1 : ℤ)) (u : Fin r → W)
    (hu : ∀ i, φ (u i) = u i ^ l) (he : ∀ i, θ (u i) = b (U.ε (X i))) :
    ∃! f : U.coeff →+* W, (∀ s, f (U.polynomial (C s)) = wittScalar c a s) ∧
      ∀ i, f (U.polynomial (X i)) = u i := by
  have := complete_joint c a
  have hq := wittScalar_X c a
  have hm := joint_h c a _ hq
  have hr : IsRegular (l : W) := by
    rw [isRegular_iff_mem_nonZeroDivisors]
    exact WittVector.p_mem_nonZeroDivisors
  obtain ⟨f, hf, hX⟩ := toric_evaluation U p (joint c a) θ (periodMap l a c.ξ)
    (kernel c a) (wittScalar c a) u hr (joint_prime c a) hm (frobenius_scalar c a)
    hu (frobenius_parameter c a) (frobenius_regular c a) b
    (fun s => (reduce_scalar c a _ hq s).trans (hb s).symm) he
  refine ⟨f, ⟨hf, hX⟩, fun g hg => ?_⟩
  apply coefficient_ext U p (joint c a) _ _ (joint_prime c a)
  · erw [hg.1]
    exact hm
  · intro s hs
    erw [hg.1]
    exact regular c a _ hq hp s hs
  · exact fun s => (hg.1 s).trans (hf s).symm
  · exact fun i => (hg.2 i).trans (hX i).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
