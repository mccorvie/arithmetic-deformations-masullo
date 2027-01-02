module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ExactBezout
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PerturbMonic
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ApproximateBezout
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_MonicApproximation

/-!
# A monogenic model with the same Bézout bound over the native ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial AdjoinRoot

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V] (p : ℕ)

/-- A monic presentation over V with a derivative bound p^k descends
to A. The presentation over A admits an exact Bézout identity with
the same constant. After extension to V the monic algebras are already
isomorphic before inverting p, with the indicated congruence on roots. -/
theorem descend_monic [IsAdicComplete (Ideal.span {(p : V)}) V]
    (hA : HenselianPair A (Ideal.span {(p : A)}))
    (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a)
    {k : ℕ} {P : V[X]} (hP : P.Monic)
    (hb : aeval (root P) P.derivative ∣ (p : AdjoinRoot P)^k) :
    ∃ Q : A[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧
      C ((p : V)^(2*k+1)) ∣ Q.map (algebraMap A V) - P ∧
      (∃ L M : A[X], L * Q + M * Q.derivative = C ((p : A)^k)) ∧
      ∃ e : AdjoinRoot (Q.map (algebraMap A V)) ≃ₐ[V] AdjoinRoot P,
        (p : AdjoinRoot P) ∣ e (root _) - root P := by
  obtain ⟨Q, hQ, hn, he, hc⟩ := monic_approximation _ (hd (2*k+1)) hP
  refine ⟨Q, hQ, hn, hc, ?_, perturb_monic p hP (hQ.map _) he hb hc⟩
  obtain ⟨L, M, hm⟩ := bezout_of_derivative_bound p hb
  have ht : C ((p : V)^(k+1)) ∣ Q.map (algebraMap A V) - P :=
    (_root_.map_dvd C (pow_dvd_pow (p : V) (by omega : k+1 ≤ 2*k+1))).trans hc
  obtain ⟨L', M', h⟩ := approximate_bezout p (hd _) (hr _) hm ht
  exact exact_bezout p hA hQ h

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
