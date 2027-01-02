module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Analytic
public import Mathlib.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Completing integral models for rational bounds

For the charts of Complete, Theorem II.3.8.4.1, p. 211, integral closure
after completion can be tested at finite precision. We only use the
projection to a quotient of the original ring, so that ring need not be
separated.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open Polynomial

section Equations

variable {R A : Type*} [CommRing R] [CommRing A] {d : ℕ}

/-- The numerator of a monic relation evaluated at the fraction b/t. -/
private def cleared (b t : R) (a : Fin d → R) : R :=
  b ^ d + ∑ i, a i * b ^ i.val * t ^ (d - i.val)

private theorem map_cleared (f : R →+* A) (b t : R) (a : Fin d → R) :
    f (cleared b t a) = cleared (f b) (f t) (fun i ↦ f (a i)) := by
  simp only [cleared, map_add, map_pow, map_sum, map_mul]

private theorem cleared_eq [Algebra R A] (b t : R) (a : Fin d → R)
    (x : A) (hx : x * algebraMap R A t = algebraMap R A b) :
    algebraMap R A (cleared b t a) =
      (x ^ d + ∑ i, algebraMap R A (a i) * x ^ i.val) * algebraMap R A t ^ d := by
  rw [map_cleared, ← hx, cleared, mul_pow, add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← mul_assoc, mul_assoc _ (_ ^ i.val) (_ ^ (d - i.val)),
    ← pow_add, Nat.add_sub_of_le i.isLt.le]

private theorem integral_of_relation [Algebra R A] (x : A) (hd : 0 < d)
    (a : Fin d → R) (c : R)
    (h : x ^ d + ∑ i, algebraMap R A (a i) * x ^ i.val = algebraMap R A c) :
    IsIntegral R x := by
  refine ⟨X ^ d + ((∑ i, C (a i) * X ^ i.val) - C c), monic_X_pow_add ?_, ?_⟩
  · refine (degree_sub_le _ _).trans_lt (max_lt (degree_sum_fin_lt a) ?_)
    exact degree_C_le.trans_lt (by exact_mod_cast hd)
  · simp only [← aeval_def, map_add, map_pow, aeval_X, map_sub, map_sum, map_mul, aeval_C,
      ← add_sub_assoc, h, sub_self]

/-- If the cleared value is divisible by the full denominator, the
uncleared value is a scalar. Subtract it from the constant coefficient
and use integral closure in the original localization. -/
private theorem dvd_of_cleared {p : R}
    (hc : IsIntegrallyClosedIn R (Localization.Away p))
    {b : R} {n : ℕ} (hd : 0 < d) (a : Fin d → R)
    (h : (p ^ n) ^ d ∣ cleared b (p ^ n) a) : p ^ n ∣ b := by
  let L := Localization.Away p
  let f := algebraMap R L
  have hu : IsUnit (f (p ^ n)) := by
    rw [map_pow]
    exact IsLocalization.Away.algebraMap_pow_isUnit p n
  obtain ⟨x, hx⟩ := (show f (p ^ n) ∣ f b from hu.dvd)
  have hxmul : x * f (p ^ n) = f b := (mul_comm _ _).trans hx.symm
  obtain ⟨c, he⟩ := h
  have hi : IsIntegral R x := by
    apply integral_of_relation x hd a c
    apply (hu.pow d).mul_left_inj.mp
    rw [← cleared_eq b (p ^ n) a x hxmul, he, map_mul, map_pow, mul_comm]
  obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.mp hc).2 hi
  refine ⟨y, (isIntegrallyClosedIn_iff.mp hc).1 ?_⟩
  rw [map_mul, hy, mul_comm]
  exact hxmul.symm

private theorem exists_cleared [Algebra R A] (inj : Function.Injective (algebraMap R A))
    {x : A} (hi : IsIntegral R x) {b t : R}
    (hx : x * algebraMap R A t = algebraMap R A b) :
    ∃ d : ℕ, ∃ a : Fin d → R, cleared b t a = 0 := by
  obtain ⟨q, hq, he⟩ := hi
  refine ⟨q.natDegree, fun i ↦ q.coeff i.val, inj ?_⟩
  rw [cleared_eq b t _ x hx, map_zero]
  rw [hq.as_sum, ← Fin.sum_univ_eq_sum_range] at he
  simp only [← aeval_def, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at he
  rw [he, zero_mul]

end Equations

section Reduction

variable {S : Type*} [CommRing S] {p n d : ℕ}

/-- Reduce the relation modulo a power of p, then lift its numerator and
coefficients independently. Only the lifted numerator needs to be divisible. -/
private theorem dvd_in_quotient (hc : IsIntegrallyClosedIn S (Localization.Away (p : S)))
    (hd : 0 < d) {N : ℕ} (hN : n * d ≤ N)
    {b : S ⧸ (Ideal.span {(p : S)}) ^ N}
    (a : Fin d → S ⧸ (Ideal.span {(p : S)}) ^ N)
    (h : cleared b (p ^ n) a = 0) : (p : S ⧸ (Ideal.span {(p : S)}) ^ N) ^ n ∣ b := by
  let f := Ideal.Quotient.mk ((Ideal.span {(p : S)}) ^ N)
  obtain ⟨b₀, hb⟩ := Ideal.Quotient.mk_surjective b
  choose a₀ ha using fun i ↦ Ideal.Quotient.mk_surjective (a i)
  have hm : cleared b₀ ((p : S) ^ n) a₀ ∈ (Ideal.span {(p : S)}) ^ N := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_cleared, hb, map_pow, map_natCast,
      funext ha]
    exact h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  have hdvd : ((p : S) ^ n) ^ d ∣ cleared b₀ (p ^ n) a₀ := by
    rw [← pow_mul]
    exact (pow_dvd_pow _ hN).trans hm
  have hmapped := map_dvd f (dvd_of_cleared hc hd a₀ hdvd)
  rw [map_pow, map_natCast] at hmapped
  exact hb ▸ hmapped

/-- Divisibility modulo p^N suffices since the kernel of evaluation on
the completion is generated by p^N. -/
private theorem dvd_of_eval {N : ℕ} (hn : n ≤ N)
    {b : AdicCompletion (Ideal.span {(p : S)}) S}
    (h : (p : S ⧸ (Ideal.span {(p : S)}) ^ N) ^ n ∣
      AdicCompletion.evalₐ (Ideal.span {(p : S)}) N b) : (p : AdicCompletion _ S) ^ n ∣ b := by
  let I := Ideal.span {(p : S)}
  let A := AdicCompletion I S
  let π := (AdicCompletion.evalₐ I N).toRingHom
  obtain ⟨c, hc⟩ := h
  obtain ⟨y, hy⟩ := AdicCompletion.surjective_evalₐ I N c
  have hk : b - (p : A) ^ n * y ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast, sub_eq_zero]
    exact hc.trans (congrArg (_ * ·) hy.symm)
  have hker : RingHom.ker π = (I ^ N).map (algebraMap S A) :=
    AdicCompletion.ker_evalₐ_eq_map_powTC (I := I) (Submodule.fg_span_singleton _) N
  rw [hker,
    Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
    Ideal.mem_span_singleton] at hk
  exact (dvd_sub_left (dvd_mul_right _ _)).mp ((pow_dvd_pow _ hn).trans hk)

private theorem dvd_in_completion
    (hc : IsIntegrallyClosedIn S (Localization.Away (p : S)))
    {b : AdicCompletion (Ideal.span {(p : S)}) S}
    (a : Fin d → AdicCompletion (Ideal.span {(p : S)}) S)
    (h : cleared b (p ^ n) a = 0) : (p : AdicCompletion _ S) ^ n ∣ b := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [cleared, pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    exact ⟨0, by rw [mul_zero, ← one_mul b, h, zero_mul]⟩
  let N := n * d + n + 1
  let π := (AdicCompletion.evalₐ (Ideal.span {(p : S)}) N).toRingHom
  have he := congrArg π h
  rw [map_cleared, map_pow, map_natCast, map_zero] at he
  exact dvd_of_eval (N := N) (by unfold N; omega)
    (dvd_in_quotient hc hd (by unfold N; omega) _ he)

end Reduction

section IntegralClosure

variable {A : Type*} [CommRing A] {p : ℕ}

private theorem closed_of_dvd (hp : IsRegular (p : A))
    (h : ∀ {n d : ℕ} {b : A} (a : Fin d → A), cleared b (p ^ n) a = 0 → (p : A) ^ n ∣ b) :
    IsIntegrallyClosedIn A (Localization.Away (p : A)) := by
  let L := Localization.Away (p : A)
  have hinj : Function.Injective (algebraMap A L) := by
    intro a b he
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (p : A) he
    exact (hp.pow n).left hn
  refine isIntegrallyClosedIn_iff.mpr ⟨hinj, ?_⟩
  intro x hx
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : A) x
  rw [← map_pow] at hb
  obtain ⟨d, a, ha⟩ := exists_cleared hinj hx hb
  obtain ⟨y, hy⟩ := h a ha
  refine ⟨y, ?_⟩
  have hu : IsUnit (algebraMap A L ((p : A) ^ n)) := by
    rw [map_pow]
    exact IsLocalization.Away.algebraMap_pow_isUnit _ _
  apply hu.mul_left_inj.mp
  rw [hb, hy, map_mul, mul_comm]

end IntegralClosure

variable {S T : Type*} [CommRing S] [CommRing T] {p : ℕ}

/-- The p-adic completion of a p-regular ring integrally closed in its
localization at p is a plus ring, with no separatedness hypothesis on S. -/
theorem plusRing_adicCompletion (hp : IsRegular (p : S))
    (hc : IsIntegrallyClosedIn S (Localization.Away (p : S))) :
    PlusRing p (AdicCompletion (Ideal.span {(p : S)}) S) := by
  let I := Ideal.span {(p : S)}
  let A := AdicCompletion I S
  have hr : IsRegular (p : A) := by simpa only [map_natCast] using hp.adicCompletion
  refine ⟨?_, hr, closed_of_dvd hr (fun a ↦ dvd_in_completion hc a)⟩
  have h : IsAdicComplete (I.map (algebraMap S A)) A :=
    (IsAdicComplete.map_algebraMap_iff I A).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

/-- Every ring map into a plus ring extends uniquely from S to its
p-adic completion. Ring maps automatically carry p into the target ideal. -/
theorem existsUnique_adicCompletion_lift (hT : PlusRing p T) (f : S →+* T) :
    ∃! g : AdicCompletion (Ideal.span {(p : S)}) S →+* T,
      g.comp (algebraMap S _) = f := by
  let I := Ideal.span {(p : S)}
  let J := Ideal.span {(p : T)}
  have : IsAdicComplete J T := hT.1
  have hf : I.map f ≤ J := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨AdicCompletion.liftOfComplete f hf,
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap f hf), fun g hg ↦ ?_⟩
  apply AdicCompletion.liftOfComplete_unique (Submodule.fg_span_singleton _) f hf _ hg
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hg]
  exact hf

/-- Maps from the completion to a plus ring agree if they agree on the
dense image of the original ring. -/
theorem adicCompletion_ext (hT : PlusRing p T)
    {g h : AdicCompletion (Ideal.span {(p : S)}) S →+* T}
    (he : g.comp (algebraMap S _) = h.comp (algebraMap S _)) : g = h :=
  (existsUnique_adicCompletion_lift hT (h.comp (algebraMap S _))).unique he rfl

end Masullo.Foundations.PrismaticSite.AdicConstants
