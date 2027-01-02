module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Basic

import TauCeti.RingTheory.Perfectoid.Integral.Map
import TauCeti.RingTheory.Perfectoid.Integral.Untilt
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Perfectoid factorization modulo powers of p

Paper: Complete I.3.5.3.1, pp. 102–103. This file provides an algebraic
step for the trace argument. For a nonzero quotient `C`, we form the Witt
vectors of its pretilt and divide by the image of a distinguished generator
from the base. Only `C` needs to be p-adically complete.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open Ideal WittVector TauCeti.Perfectoid Algebra.TensorProduct
open scoped TensorProduct

universe u v w

section Untilt

variable {p : ℕ} [Fact p.Prime] {C : Type u} [CommRing C]
  [Fact ¬IsUnit (p : C)] [IsAdicComplete (span {(p : C)}) C]

/-- Quotient the Witt ring by a distinguished element killed by θ. -/
private theorem factorTheta {η : WittVector p (PreTilt C p)}
    (hd : η.IsDistinguished) (hz : fontaineTheta C p η = 0) :
    ∃ (P : Type u) (_ : CommRing P) (_ : IsIntegralPerfectoid p P)
      (q : WittVector p (PreTilt C p) →+* P) (g : P →+* C),
      q η = 0 ∧ g.comp q = fontaineTheta C p := by
  have h₀ : PreTilt.coeff 0 (η.coeff 0) = 0 := by
    rw [← mk_fontaineTheta, hz, map_zero]
  have : IsAdicComplete (span {η.coeff 0}) (PreTilt C p) :=
    Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero h₀
  have hker : span {η} ≤ RingHom.ker (fontaineTheta C p) :=
    (span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hz)
  refine ⟨_, _, hd.isIntegralPerfectoid_quotient, Ideal.Quotient.mk (span {η}),
    Ideal.Quotient.lift _ (fontaineTheta C p) (fun _ h ↦ RingHom.mem_ker.mp (hker h)),
    Ideal.Quotient.mk_singleton_self η, ?_⟩
  ext w
  rw [RingHom.comp_apply, Ideal.Quotient.lift_mk]

variable {R S P : Type*} [CommRing R] [CommRing S] [CommRing P]
  [IsIntegralPerfectoid p R] [IsIntegralPerfectoid p S] [Fact ¬IsUnit (p : R)]

/-- Descend the Witt map through θ on one factor. Its restriction to the base
on θ-images depends only on the composite to the target. -/
private theorem liftFactor [Nontrivial C] (a : R →+* S) (s : S →+* C) (b : R →+* C)
    (hb : s.comp a = b) {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ})
    (q : WittVector p (PreTilt C p) →+* P) (g : P →+* C)
    (hq : q (WittVector.map (PreTilt.map p b) ξ) = 0)
    (hg : g.comp q = fontaineTheta C p) :
    ∃ f : S →+* P, g.comp f = s ∧ ∀ w, f (a (fontaineTheta R p w)) =
      q (WittVector.map (PreTilt.map p b) w) := by
  have : Nontrivial S := s.domain_nontrivial
  have : Fact ¬IsUnit (p : S) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  let k := q.comp (WittVector.map (PreTilt.map p s))
  have hm : k.comp (WittVector.map (PreTilt.map p a)) =
      q.comp (WittVector.map (PreTilt.map p b)) := by
    rw [← hb, PreTilt.map_comp, WittVector.map_comp, ← RingHom.comp_assoc]
  have hk : RingHom.ker (fontaineTheta S p) ≤ RingHom.ker k := by
    rw [ker_fontaineTheta_eq_span_map a hξ, span_singleton_le_iff_mem, RingHom.mem_ker,
      ← RingHom.comp_apply, hm]
    exact hq
  obtain ⟨f, hf⟩ : ∃ f : S →+* P, f.comp (fontaineTheta S p) = k :=
    ⟨_, RingHom.liftOfSurjective_comp _ IsIntegralPerfectoid.surjective_fontaineTheta ⟨k, hk⟩⟩
  refine ⟨f, RingHom.ext fun x ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) x
    rw [← RingHom.comp_apply, RingHom.comp_assoc, hf]
    unfold k
    rw [← RingHom.comp_assoc, hg, RingHom.comp_apply, theta_natural]
  · rw [← theta_natural, ← RingHom.comp_apply, hf, ← RingHom.comp_apply, hm,
      RingHom.comp_apply]

end Untilt

section Tensor

variable {p : ℕ} [Fact p.Prime] {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [IsIntegralPerfectoid p R] [IsIntegralPerfectoid p S] [IsIntegralPerfectoid p T]

/-- The two θ-descents agree over the base and therefore define a map
on the algebraic tensor product. -/
private theorem factorToComplete {C : Type (max v w)} [CommRing C] [Nontrivial C]
    [IsAdicComplete (span {(p : C)}) C] (π : S ⊗[R] T →+* C) :
    ∃ (P : Type (max v w)) (_ : CommRing P) (_ : IsIntegralPerfectoid p P)
      (f : S ⊗[R] T →+* P) (g : P →+* C), g.comp f = π := by
  let s := π.comp includeLeftRingHom
  let t := π.comp (includeRight : T →ₐ[R] S ⊗[R] T).toRingHom
  let b := s.comp (algebraMap R S)
  have ht : t.comp (algebraMap R T) = b := by
    unfold b s t
    rw [RingHom.comp_assoc, RingHom.comp_assoc, includeLeftRingHom_comp_algebraMap]
  have : Nontrivial R := b.domain_nontrivial
  have : Fact ¬IsUnit (p : R) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  have : Fact ¬IsUnit (p : C) :=
    ⟨IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self _)⟩
  obtain ⟨ξ, hd, hξ⟩ :=
    IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := R)
  have hz : fontaineTheta R p ξ = 0 := by
    rw [← RingHom.mem_ker, hξ]
    exact mem_span_singleton_self ξ
  obtain ⟨P, hP, hpP, q, g, hq, hg⟩ :=
    factorTheta (hd.map (PreTilt.map p b)) (by rw [theta_natural, hz, map_zero])
  obtain ⟨x, hx, hxR⟩ := liftFactor (algebraMap R S) s b rfl hξ q g hq hg
  obtain ⟨y, hy, hyR⟩ := liftFactor (algebraMap R T) t b ht hξ q g hq hg
  have hxy : x.comp (algebraMap R S) = y.comp (algebraMap R T) := by
    refine RingHom.ext fun r ↦ ?_
    obtain ⟨w, rfl⟩ := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) r
    exact (hxR w).trans (hyR w).symm
  refine ⟨P, hP, hpP, liftRingHom x y hxy, g, ringHom_ext ?_ ?_⟩
  · rw [RingHom.comp_assoc, liftRingHom_comp_includeLeftRingHom]
    exact hx
  · rw [RingHom.comp_assoc]
    exact (congrArg (fun z : T →+* P ↦ g.comp z)
      (liftRingHom_comp_includeRight x y hxy)).trans hy

end Tensor

/-- For integral perfectoid algebras over an integral perfectoid base,
reduction of their tensor product modulo a positive power of `p` factors
through an integral perfectoid ring. -/
theorem exists_perfectoid_factor (p : ℕ) [Fact p.Prime]
    (R : Type u) (S : Type v) (T : Type w) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [IsIntegralPerfectoid p R]
    [IsIntegralPerfectoid p S] [IsIntegralPerfectoid p T] {n : ℕ} (hn : 0 < n) :
    ∃ (P : Type (max v w)) (_ : CommRing P) (_ : IsIntegralPerfectoid p P)
      (f : S ⊗[R] T →+* P) (g : P →+* (S ⊗[R] T) ⧸ span {(p : S ⊗[R] T) ^ n}),
      g.comp f = Ideal.Quotient.mk _ := by
  let I := span {(p : S ⊗[R] T) ^ n}
  let C := (S ⊗[R] T) ⧸ I
  rcases subsingleton_or_nontrivial C with h | h
  · exact ⟨C, _, IsIntegralPerfectoid.of_subsingleton p C,
      Ideal.Quotient.mk I, RingHom.id C, rfl⟩
  have hz : (p : C) ^ n = 0 := by
    simpa only [map_pow, map_natCast] using
      Ideal.Quotient.mk_singleton_self ((p : S ⊗[R] T) ^ n)
  have : IsAdicComplete (span {(0 : C)}) C := by
    rw [span_singleton_eq_bot.mpr rfl]
    infer_instance
  have : IsAdicComplete (span {(p : C)}) C :=
    IsAdicComplete.of_span_singleton_pow_eq (a := (0 : C)) (Nat.ne_of_gt hn) (by rw [hz])
  exact factorToComplete (p := p) (Ideal.Quotient.mk I)

/-- A map through which reduction modulo `p ^ n` factors reflects
divisibility by that power. -/
theorem pow_dvd_of_factor {D P : Type*} [CommRing D] [CommRing P] {p n : ℕ}
    (f : D →+* P) (g : P →+* D ⧸ span {(p : D) ^ n})
    (hgf : g.comp f = Ideal.Quotient.mk _) {z : D} (h : (p : P) ^ n ∣ f z) :
    (p : D) ^ n ∣ z := by
  obtain ⟨a, ha⟩ := h
  rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hgf,
    RingHom.comp_apply, ha, map_mul, map_pow, map_natCast]
  have hz := Ideal.Quotient.mk_singleton_self ((p : D) ^ n)
  rw [map_pow, map_natCast] at hz
  rw [hz, zero_mul]

/-- To prove the trace divisibility in the algebraic tensor product,
it suffices to prove it after mapping to integral perfectoid rings. -/
theorem pow_dvd_mul_of_perfectoid {p : ℕ} [Fact p.Prime]
    {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [IsIntegralPerfectoid p R]
    [IsIntegralPerfectoid p S] [IsIntegralPerfectoid p T]
    {N : ℕ} (t y : S ⊗[R] T)
    (h : ∀ (P : Type (max v w)) [CommRing P] [IsIntegralPerfectoid p P]
      (f : S ⊗[R] T →+* P), (p : P) ^ (N + 1) ∣ f (p * t * y)) :
    (p : S ⊗[R] T) ^ (N + 1) ∣ p * t * y := by
  obtain ⟨P, hP, hpP, f, g, hgf⟩ := exists_perfectoid_factor p R S T (Nat.succ_pos N)
  exact pow_dvd_of_factor f g hgf (h P f)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
