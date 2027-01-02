module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceSteps
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreApproximation
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreIntegralApprox
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreOverlapDescent
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreOverlapWeights
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndrePermanenceCover
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreSolution
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreSplitting
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreSplitPartition
import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

/-!
# Integral perfectoidness under finite étale extension of the generic fibre

Paper: Complete I.3.5.3.1, pp. 102–103. In the auxiliary argument for SchPS
Theorem 7.9(iii), a single linear system accounts for every row of every
local splitting. Descending its solution gives the scaled approximation.
The criterion removes the restriction on stalk ranks before passing to
the two single-step tests of Sch1 Lemma 4.10.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega

open TauCeti TauCeti.Perfectoid
open scoped nonZeroDivisors TensorProduct Valued

namespace Andre

section Approximation

variable {p : ℕ} [Fact p.Prime] {A R : Type} [CommRing A] [CommRing R]
  [IsIntegralPerfectoid p A] [Algebra A R] [IsLocalization.Away (p : A) R]
  [IsIntegrallyClosedIn A R]

section Rows

variable {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
  [Module.Finite R B] [Algebra.Etale R B] {m r : ℕ}

private def HasPartition (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra A R]
    [Algebra R B] (ℓ : A) (r : ℕ) (b : Fin m → B) (k₀ : Fin m) : Prop :=
  ∃ (T : Type) (_ : CommRing T) (f : A →+* T), Cover p f ∧
    ∃ (ι : Type) (_ : Fintype ι) (h α : ι → T) (ν : ι → Fin r → Fin m → T)
      (u : ι → Fin r → T),
      (∀ i, ∃ N : ℕ, (p : T) ∣ h i ^ N) ∧
      (∀ i (U : Type) [CommRing U] [Algebra R U] (g : T →+* U),
        g.comp f = (algebraMap R U).comp (algebraMap A R) → IsUnit (g (h i)) →
        ∃ s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U),
          ∀ a k, s (1 ⊗ₜ[R] b k) a = g (ν i a k)) ∧
      (∀ i a, u i a ^ p = ν i a k₀) ∧
      ∑ i, α i * h i ^ (p + 1) = f ℓ

omit [IsIntegrallyClosedIn A R] in
private theorem scaled_of_partitions {π ℓ : A} (hA : (p : A) ∈ A⁰)
    (hπ : π ^ p = p) (hℓ : ℓ ^ (4 * p + 2) = p) (hr : 0 < r)
    (split : ∀ {n : ℕ} (b : Fin n → B), (∀ k, IsIntegral A (b k)) →
      Submodule.span R (Set.range b) = ⊤ → (∃ k, b k = 0) →
      ∀ k₀, HasPartition p R ℓ r b k₀) : ScaledApproximation p ℓ B := by
  intro x hx
  obtain ⟨n, b, k₀, hb, hspan, hzero, hk⟩ := exists_integral_spanning_family R p hx
  obtain ⟨T, _, f, hf, ι, _, h, α, ν, u, hh, hs, hu, hpart⟩ := split b hb hspan hzero k₀
  obtain ⟨M, t, ht⟩ := exists_overlap_weights R p hA f hf π ℓ hπ hℓ b hspan k₀
    h α ν u hh hs hu hpart
  let V (j : ι × Fin r) (k : Fin n) := h j.1 * ν j.1 j.2 k
  let rhs (j : ι × Fin r) := (p : T) ^ M * h j.1 * f ℓ * u j.1 j.2
  obtain ⟨z, hz⟩ := descend_overlap_mod_pow_mul_root hf hπ M V rhs t (fun j => ht j.1 j.2)
  have := hf.perfectoid
  have : IsReduced T := isReduced hf.regular (π := f π) (by rw [← map_pow, hπ, map_natCast])
  rw [← hk]
  refine exists_scaled_approximation_of_rows p f π ℓ hπ hℓ hr b hb hspan k₀
    h α ν u hh hs hu hpart hA hf.regular hf.reductionMap_faithfullyFlat M z ?_
  intro i c
  simpa only [V, rhs, Finset.mul_sum, mul_assoc] using hz (i, c)

end Rows

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Given compatible roots of `p`,
the splitting cover and its partition give the constant rank approximation
for every choice of the indicated scalar roots. -/
theorem constantRankApproximation_of_tilt [Fact ¬IsUnit (p : A)]
    {t : PreTilt A p} {π ℓ : A} (hA : (p : A) ∈ A⁰)
    (hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R)) (ht : t.untilt = (p : A))
    (hπ : π ^ p = p) (hℓ : ℓ ^ (4 * p + 2) = p) :
    ConstantRankApproximation p R ℓ := by
  intro _ _ B _ _ _ _ _ _ _ r hrpos hr
  exact scaled_of_partitions hA hπ hℓ hrpos
    (fun b hb hs hz k => exists_split_partition p hA ht hπ hℓ hrpos hr hunit b hb hs hz k)

section WithoutGround

-- Choose the monic equations over A before passing to the cover with roots.
-- Only the original generic fibre needs the integral closedness hypothesis.
private theorem partition_via_cover [Fact ¬IsUnit (p : A)]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Module.Finite R B] [Algebra.Etale R B] {m r : ℕ} {π ℓ : A}
    (hA : (p : A) ∈ A⁰) (hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (hπ : π ^ p = p) (hℓ : ℓ ^ (4 * p + 2) = p) (hr : Module.rankAtStalk (R := R) B = r)
    (b : Fin m → B) (hb : ∀ k, IsIntegral A (b k))
    (hs : Submodule.span R (Set.range b) = ⊤) (hz : ∃ k, b k = 0) (k₀ : Fin m) :
    HasPartition p R ℓ r b k₀ := by
  obtain ⟨J, _, Q, hQ, split⟩ := Splitting.exists_monic_splitting_cover p hr hunit b hb hs hz
  obtain ⟨D, _, e, he, t, ht⟩ := exists_tilt_cover hA
  have := he.perfectoid
  have : Nontrivial D := he.nontrivial
  have : Fact ¬IsUnit (p : D) := ⟨he.not_isUnit⟩
  obtain ⟨S, _, j, hj, a, ha⟩ := splitFamily (@andreSolution p _) he.regular ht
    (fun i => (Q i).map e) (fun i => (hQ i).1.map e)
  let f := j.comp e
  obtain ⟨ι, _, d, ν, hd, ⟨K, hK⟩, hsplit⟩ := split S f (fun i => by
    rw [← (hQ i).2, ← (hQ i).1.natDegree_map e, ← Polynomial.map_map]
    exact ⟨a i, ha i⟩)
  have := hj.perfectoid
  have : Fact ¬IsUnit (p : S) := ⟨hj.not_isUnit⟩
  obtain ⟨n, partition⟩ := exists_partition_depth p ((4 * p + 2) * K) (p + 1)
  -- Extract roots of the denominators and the distinguished coordinates together.
  let v : ι ⊕ (ι × Fin r) → S := Sum.elim d (fun c => ν c.1 c.2 k₀)
  obtain ⟨T, _, q, hq, w, hw⟩ :=
    adjoinRoots (@andreSolution p _) hj.regular (hj.map_tilt ht) v (n + 1)
  have := hq.perfectoid
  let g := q.comp f
  have hmem : (g ℓ) ^ ((4 * p + 2) * K) ∈ Ideal.span (Set.range (q ∘ d)) := by
    rw [pow_mul, ← map_pow, hℓ, map_natCast, ← map_natCast q, ← map_pow, Set.range_comp,
      ← Ideal.map_span]
    exact Ideal.mem_map_of_mem q hK
  obtain ⟨h, α, _, hh, hsum⟩ := partition (π := g π) (s := fun i => w (.inl i)) hq.regular
    (by rw [← map_pow, hπ, map_natCast]) (by rw [← map_pow, hℓ, map_natCast])
    hmem (Nat.le_succ n) (fun i => hw (.inl i))
  simp only [Nat.succ_sub_one, Function.comp_apply] at hh
  refine ⟨T, _, g, hq.comp (hj.comp he), ι, _, h, α, fun i c k => q (ν i c k),
    fun i c => w (.inr (i, c)) ^ (p ^ n), ?_, ?_, ?_, hsum.symm⟩
  · intro i
    refine ⟨p ^ n, ?_⟩
    rw [hh]
    simpa only [map_natCast] using map_dvd q (hd i)
  · intro i U _ _ l hl hi
    apply hsplit i U (l.comp q) hl
    rw [RingHom.comp_apply, ← hh, map_pow]
    exact hi.pow (p ^ n)
  · intro i c
    rw [← pow_mul, ← pow_succ]
    exact hw (.inr (i, c))

end WithoutGround

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Constant rank approximation over
a perfectoid base with the indicated two roots. Compatible roots of the prime
are needed only on an auxiliary cover. -/
theorem constantRankApproximation {π ℓ : A} (hA : (p : A) ∈ A⁰)
    (hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (hπ : π ^ p = p) (hℓ : ℓ ^ (4 * p + 2) = p) :
    ConstantRankApproximation p R ℓ := by
  intro _ _ B _ _ _ _ _ _ _ r hrpos hr
  have : Fact ¬IsUnit (p : A) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  exact scaled_of_partitions hA hπ hℓ hrpos (partition_via_cover hA hunit hπ hℓ hr)

end Approximation

section Ground

open scoped NormedField
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] (R : Type) [CommRing R]
  [IsIntegralPerfectoid p.val A] [Algebra A R] [IsLocalization.Away (p.val : A) R]
  [IsIntegrallyClosedIn A R]

omit [IsIntegralPerfectoid p.val A] [IsIntegrallyClosedIn A R] in
private theorem units_of_ground (i : 𝒪[c.C] →+* A) (n : ℕ) (hn : 0 < n) :
    IsUnit (n : R) := by
  have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] c.C).injective
  have : IsLocalization.Away (p.val : 𝒪[c.C]) c.C :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing
      (Nat.cast_ne_zero.mpr hp.out.ne_zero) c.C
  have h : IsUnit (n : c.C) := (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)).isUnit
  simpa only [map_natCast] using h.map (KummerTorus.localMap p.val c.C R i)

private theorem ground_approximation (i : 𝒪[c.C] →+* A) (hA : (p.val : A) ∈ A⁰) :
    ∃ ℓ ρ : A, ℓ ^ (4 * p.val + 2) = p.val ∧ ρ ^ p.val = ℓ ^ (2 * p.val + 1) ∧
      ConstantRankApproximation p.val R ℓ := by
  have : TauCeti.IsAbsolutelyIntegrallyClosed 𝒪[c.C] :=
    .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨π, hπ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p.val : 𝒪[c.C]) hp.out.pos
  obtain ⟨ℓ, hℓ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq
    (p.val : 𝒪[c.C]) (show 0 < 4 * p.val + 2 by omega)
  obtain ⟨ρ, hρ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (ℓ ^ (2 * p.val + 1)) hp.out.pos
  have hl : i ℓ ^ (4 * p.val + 2) = p.val := by rw [← map_pow, hℓ, map_natCast]
  refine ⟨i ℓ, i ρ, hl, by rw [← map_pow, hρ, map_pow], ?_⟩
  intro _ _
  have : Fact ¬IsUnit (p.val : A) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  obtain ⟨t, ht⟩ := existsTilt (p := p.val) i
  exact constantRankApproximation_of_tilt (π := i π) hA (units_of_ground c R i) ht
    (by rw [← map_pow, hπ, map_natCast]) hl

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Over the ground valuation ring,
first obtain an integral root modulo `p` at the chosen ground scale. Multiplying
this root by any `ℓ` gives the approximation at that scale. -/
theorem constantRankApproximation_of_ground (i : 𝒪[c.C] →+* A) (hA : (p.val : A) ∈ A⁰)
    (ℓ : A) : ConstantRankApproximation p.val R ℓ := by
  obtain ⟨a, ρ, ha, hρ, h⟩ := ground_approximation c R i hA
  intro _ _ B _ _ _ _ _ _ _ r hrpos hr x hx
  have hu : IsUnit (p.val : B) := by
    simpa only [map_natCast] using (units_of_ground c R i p.val hp.out.pos).map (algebraMap R B)
  obtain ⟨y, z, _, hz, he⟩ := (h B r hrpos hr).exists_root_mod_p ha hρ hu hx
  have hl : IsIntegral A (algebraMap A B ℓ) := isIntegral_algebraMap
  refine ⟨algebraMap A B ℓ * y, -(algebraMap A B ℓ ^ p.val * z), ?_,
    (hl.pow _).mul ((hl.pow _).mul hz).neg⟩
  rw [mul_pow, he, mul_add, sub_add_eq_sub_sub, sub_self, zero_sub, mul_neg,
    mul_left_comm (algebraMap A B ℓ ^ p.val)]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The complete, `p`-regular integral
closure in any finite étale generic algebra is integral perfectoid over the
specified ground ring. No rank or approximation hypothesis is needed. -/
theorem isIntegralPerfectoid_of_ground (i : 𝒪[c.C] →+* A) (hA : (p.val : A) ∈ A⁰)
    (B S : Type) [CommRing B] [CommRing S] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Module.Finite R B] [Algebra.Etale R B] [Algebra A S] [Algebra S B] [IsScalarTower A S B]
    [IsIntegralClosure S A B] [IsLocalization.Away (p.val : S) B]
    [IsAdicComplete (Ideal.span {(p.val : S)}) S] (hS : (p.val : S) ∈ S⁰) :
    IsIntegralPerfectoid p.val S := by
  obtain ⟨ℓ, ρ, hℓ, hρ, h⟩ := ground_approximation c R i hA
  exact h.isIntegralPerfectoid hA (units_of_ground c R i) hℓ hρ B S hS

end Ground

end Andre

namespace AlmostCech.TowerTrace

open Andre TowerGeometry CategoryTheory ProEtale ProEtaleAcyclicity
open AnalyticSite Analytification Stacks.CechSite

section Roots

-- The roots in the tower criterion give the required p-th root by squaring ρ.
private theorem approximation (p : ℕ) [Fact p.Prime]
    (A R : Type) [CommRing A] [CommRing R] [IsIntegralPerfectoid p A]
    [Algebra A R] [IsLocalization.Away (p : A) R] [IsIntegrallyClosedIn A R]
    (hA : (p : A) ∈ A⁰) (units : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (ℓ ρ : A) (hℓ : ℓ ^ (4 * p + 2) = p) (hρ : ρ ^ p = ℓ ^ (2 * p + 1)) :
    ConstantRankApproximation p R ℓ := by
  refine constantRankApproximation (π := ρ ^ 2) hA units ?_ hℓ
  rw [pow_right_comm, hρ, ← pow_mul, show (2 * p + 1) * 2 = 4 * p + 2 by omega, hℓ]

end Roots

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The integral closure permanence
test holds over arbitrary bases satisfying the tower criterion. -/
theorem integralClosurePermanence (p : ℕ) [Fact p.Prime] : IntegralClosurePermanence p := by
  intro A R _ _ _ _ _ _ hA units ℓ ρ hℓ hρ
  exact ConstantRankApproximation.isIntegralPerfectoid
    (approximation p A R hA units ℓ ρ hℓ hρ) hA units hℓ hρ

section Analytic

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {X : AdicSpace.{0}}
  (u : X ⟶ (Analytification.ground c.C).space)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Both single-step tests hold
over the specified ground field, for the completed plus ring and the
uncompleted residue complex respectively. -/
theorem stepPerfectoid_and_stepExact (hX : X.IsLocallyNoetherianAnalytic) :
    StepPerfectoid hX p.val ∧ StepExact c hX u :=
  steps_of_constantRankApproximation c u hX (approximation p.val)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The tower contributes no further
inputs to the Čech criterion. The finite affinoid stage test and the initial
cover condition remain explicit. -/
theorem obligation_of_affinoidStageTest (hX : X.IsLocallyNoetherianAnalytic)
    (finite : AffinoidStageTest c hX u (perfectoidCharts hX p.val))
    (first : ∀ Y, AdmissibleAffinoidPerfectoid hX p.val Y →
      Y ∈ perfectoidCharts hX p.val ∨ ∃ E : CartanCover (ProEtale.analyticTopology X hX)
        (perfectoidCharts hX p.val) Y, E ∈ exactCovers c hX u (perfectoidCharts hX p.val) Y) :
    PerfectoidCechObligation c hX u :=
  obligation_of_constantRankApproximation c u hX (approximation p.val) finite first

end Analytic

end AlmostCech.TowerTrace

end Masullo.Foundations.PrismaticSite.AOmega
