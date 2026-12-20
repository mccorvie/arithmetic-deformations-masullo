module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Ideal
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Unscaled
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Envelope
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

/-! ADII v1 Lemma 9.5.1, p. 30, Complete Lemma I.3.5.7.1, pp. 112–113.
The ordinary diagonal is integral at jet order zero when m < p.
The proof takes place on the same completed triple used at bad primes.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct

-- Keep the ℤ-module on the inner tensor product induced by its tensor algebra.
attribute [local instance 2000] Algebra.TensorProduct.instAlgebra Algebra.toModule

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "P₃(" p "," R ")" => pc(p, (R ⊗[ℤ] R) ⊗[ℤ] R)
local notation "ph(" p "," A "," q ")" => Ideal.span {((p : ℕ) : A), q - 1}
local notation "D(" p "," P ")" =>
  AdicCompletion (ph(p, Polynomial P, Polynomial.X)) (Polynomial P)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}

namespace MixedTriple

open MixedTest (coeff formalQ)

section Density

variable {A B : Type} [CommRing A] [CommRing B]

private theorem completion_mem {I : Ideal A} (hI : I.FG)
    (f : AdicCompletion I A →+* B) {J : Ideal B}
    (hm : I.map (f.comp (algebraMap A (AdicCompletion I A))) ≤ J)
    (U : Subring B) (hc : ∀ x, (∀ n : ℕ, ∃ y ∈ U, x - y ∈ J ^ n) → x ∈ U)
    (h : ∀ a, f (algebraMap A (AdicCompletion I A) a) ∈ U)
    (x : AdicCompletion I A) : f x ∈ U := by
  apply hc
  intro n
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hI n x
  refine ⟨_, h a, ?_⟩
  have ht := Ideal.mem_map_of_mem f ha
  rw [map_sub, Ideal.map_map, Ideal.map_pow] at ht
  exact Ideal.pow_right_mono hm n ht

private theorem tensor_mem (f : (R ⊗[ℤ] R) ⊗[ℤ] R →+* B) (U : Subring B)
    (ha : ∀ x : R, f ((x ⊗ₜ[ℤ] (1 : R)) ⊗ₜ[ℤ] (1 : R)) ∈ U)
    (hb : ∀ x : R, f (((1 : R) ⊗ₜ[ℤ] x) ⊗ₜ[ℤ] (1 : R)) ∈ U)
    (hc : ∀ x : R, f ((1 : R ⊗[ℤ] R) ⊗ₜ[ℤ] x) ∈ U)
    (x : (R ⊗[ℤ] R) ⊗[ℤ] R) : f x ∈ U := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | tmul t z =>
    induction t using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [TensorProduct.add_tmul, map_add]; exact U.add_mem hx hy
    | tmul x y =>
      have h := U.mul_mem (U.mul_mem (ha x) (hb y)) (hc z)
      rwa [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, mul_one, mul_one, one_mul] at h

private theorem polynomial_mem (f : Polynomial A →+* B) (U : Subring B)
    (hc : ∀ x, f (Polynomial.C x) ∈ U) (hx : f Polynomial.X ∈ U)
    (x : Polynomial A) : f x ∈ U := by
  induction x using Polynomial.induction_on with
  | C x => exact hc x
  | add _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
  | monomial n z ih =>
    rw [pow_succ, ← mul_assoc, map_mul]
    exact U.mul_mem ih hx

private theorem ambient_mem (E : MixedTriple F G H p)
    (j : D(p, P₃(p, R)) →+* E.test.B) (hq : j (formalQ p P₃(p, R)) = E.test.q)
    (he : j.comp (coeff p P₃(p, R)) = onConstants E.test E.left E.middle E.right)
    (U : Subring E.test.B) (hc : ∀ x, (∀ n : ℕ, ∃ y ∈ U, x - y ∈ ph(p, E.test.B, E.test.q) ^ n) →
      x ∈ U) (ha : ∀ x, E.left x ∈ U) (hb : ∀ x, E.middle x ∈ U)
    (hr : ∀ x, E.right x ∈ U) (x : D(p, P₃(p, R))) : j x ∈ U := by
  let P := P₃(p, R)
  let w := onConstants E.test E.left E.middle E.right
  have h := onConstants_spec E.test E.left E.middle E.right
  have hq' : j (formalQ p P) ∈ U := by rw [hq, ← E.ab.first]; exact ha _
  refine completion_mem (Submodule.fg_span ((Set.finite_singleton _).insert _)) j ?_ U hc
    (polynomial_mem (j.comp (algebraMap (Polynomial P) D(p, P))) U ?_ hq') x
  · rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, map_sub, map_one,
      RingHom.comp_apply, show j (algebraMap (Polynomial P) D(p, P) Polynomial.X) = _ from hq]
  intro t
  change (j.comp (coeff p P)) t ∈ U
  rw [he]
  refine completion_mem (Submodule.fg_span_singleton _) w ?_ U hc
    (tensor_mem (w.comp (algebraMap ((R ⊗[ℤ] R) ⊗[ℤ] R) P)) U ?_ ?_ ?_) t
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · intro r
    change onConstants _ _ _ _ (first p R r) ∈ U
    rw [(h r).1]
    exact ha _
  · intro r
    change onConstants _ _ _ _ (second p R r) ∈ U
    rw [(h r).2.1]
    exact hb _
  · intro r
    change onConstants _ _ _ _ (third p R r) ∈ U
    rw [(h r).2.2]
    exact hr _

end Density

section Bounded

variable {L C A : Type} [CommRing L] [CommRing C] [CommRing A] [Algebra L C]

private theorem closed_range {q : A} {m N : ℕ} (g : A →+* C) (hn : (g q - 1) ^ m = 0)
    (hb : ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y)
    (x : A) (hx : ∀ n : ℕ, ∃ y : A, g y ∈ (algebraMap L C).range ∧ x - y ∈ ph(p, A, q) ^ n) :
    g x ∈ (algebraMap L C).range := by
  obtain ⟨y, hy, he⟩ := hx (0 + N + m)
  obtain ⟨b, h⟩ := MixedJets.continuous_mixed_of_bound g
    (show g (q - 1) ^ m = 0 by rw [map_sub, map_one, hn]) hb 0 _ he
  rw [map_sub] at h
  have h' : g x - g y ∈ (algebraMap L C).range := ⟨_, h.symm⟩
  simpa only [sub_add_cancel] using (algebraMap L C).range.add_mem h' hy

variable [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L]

private theorem closed_kernel {q : A} {N : ℕ} (g : A →+* C) (hq : g q = 1)
    (hb : ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y) :
    (⨅ n : ℕ, RingHom.ker g ⊔ ph(p, A, q) ^ n) ≤ RingHom.ker g := by
  intro x hx
  have h (n : ℕ) : ∃ b, g x = algebraMap L C ((p : L) ^ n * b) := by
    obtain ⟨a, ha, b, hb', rfl⟩ :=
      Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx (n + N + 1))
    rw [map_add, RingHom.mem_ker.mp ha, zero_add]
    exact MixedJets.continuous_mixed_of_bound g
      (show g (q - 1) ^ 1 = 0 by rw [map_sub, map_one, hq, sub_self, pow_one]) hb n b hb'
  let D := LinearMap.range (Algebra.linearMap L C)
  have hd : IsAdicComplete (pI(p, L)) D := IsAdicComplete.of_finite _ _
  obtain ⟨b, hb⟩ := h 0
  let z : D := ⟨g x, _, hb.symm⟩
  suffices z = 0 from RingHom.mem_ker.mpr (congrArg Subtype.val this)
  apply IsHausdorff.haus hd.toIsHausdorff
  intro n
  obtain ⟨a, ha⟩ := h n
  have he : z = (p : L) ^ n • (⟨algebraMap L C a, a, rfl⟩ : D) := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, Algebra.smul_def]
    exact ha.trans (map_mul _ _ _)
  rw [he]
  exact SModEq.zero.mpr (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) trivial)

/-- The entire test ideal vanishes to positive h-order on the
ordinary diagonal, before imposing a bound on m relative to p. -/
public theorem diagonal_ideal (E : MixedTriple F G H p) {m N : ℕ} (hp : IsUnit (p : C))
    (g : E.test.B →+* C) (hab : g.comp E.left = g.comp E.middle)
    (hbc : g.comp E.middle = g.comp E.right) (hn : (g E.test.q - 1) ^ m = 0)
    (hb : ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y)
    (x : E.test.B) (hx : x ∈ E.test.J) : g x ^ m = 0 := by
  let I := Ideal.span {g E.test.q - 1}
  let π := Ideal.Quotient.mk I
  have hu : IsUnit (p : C ⧸ I) := by rw [← map_natCast π]; exact hp.map π
  have hq : (π.comp g) E.test.q = 1 := by
    rw [RingHom.comp_apply, ← map_one π, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton_self _
  have hk (z : E.test.B) : ∃ y, (p : C ⧸ I) ^ N * (π.comp g) z = algebraMap L (C ⧸ I) y := by
    obtain ⟨y, hy⟩ := hb z
    refine ⟨y, ?_⟩
    rw [RingHom.comp_apply, ← map_natCast π, ← map_pow, ← map_mul, hy,
      IsScalarTower.algebraMap_apply L C (C ⧸ I)]
    rfl
  have he := E.ideal_le_ker hu.isRegular (π.comp g) hq
    (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hab])
    (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hbc]) (closed_kernel _ hq hk)
  have h : g x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp (he hx))
  obtain ⟨b, he⟩ := Ideal.mem_span_singleton.mp h
  rw [he, mul_pow, hn, zero_mul]

/-- Propagation of integrality from the three ordinary substitutions.
This also applies to another presentation of the target lattice. -/
public theorem integral_bounded (E : MixedTriple F G H p) {m N : ℕ} (hp : IsUnit (p : C))
    (g : E.test.B →+* C) (hab : g.comp E.left = g.comp E.middle)
    (hbc : g.comp E.middle = g.comp E.right) (hn : (g E.test.q - 1) ^ m = 0)
    (hb : ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y)
    (ha : ∀ x, g (E.left x) ∈ (algebraMap L C).range)
    (hm : m < p) (x : E.test.B) : ∃ y, g x = algebraMap L C y := by
  obtain ⟨δ, δ', j, _, _, _, _, _, hj, he, _⟩ := E.formal_envelope
  let U := (algebraMap L C).range
  have hc := closed_range g hn hb
  have hmid (z : Ah(R)) : g (E.middle z) ∈ U := by
    rw [← RingHom.comp_apply, ← hab]
    exact ha z
  have hr (z : Ah(R)) : g (E.right z) ∈ U := by
    rw [← RingHom.comp_apply, ← hbc]
    exact hmid z
  have hJ (z : E.test.B) (hz : z ∈ E.test.J) : g z ^ p = 0 :=
    pow_eq_zero_of_le hm.le (E.diagonal_ideal hp g hab hbc hn hb z hz)
  have hx := hj.integral_unscaled hp g U hn hm
    (ambient_mem E j hj.parameter he (U.comap g) hc ha hmid hr) hJ hc x
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy.symm⟩

end Bounded


local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))

/-- Paper: Complete Lemma I.3.5.7.1, p. 113 (ADII Lemma 9.5.1, p. 30).
The canonical evaluation on the completed triple has integral image
for m < p, in particular when p > m + 1 or m = 1. -/
public theorem diagonal_integral (E : MixedTriple F G H p) {m : ℕ} (hm : m < p)
    (x : E.test.B) : ∃ y, E.diagonal m x = algebraMap L(R, m, p) C(R, m, p) y := by
  have := MixedTest.noetherian F m p
  have := MixedTest.complete_p p Am(R, m)
  obtain ⟨ha, hb, hc, _, hbound⟩ := E.diagonal_spec m
  let g := E.diagonal m
  let i := algebraMap L(R, m, p) C(R, m, p)
  let u := (algebraMap Am(R, m) L(R, m, p)).comp (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
  have hp : IsUnit (p : C(R, m, p)) := by
    rw [← map_natCast i]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hn : (g E.test.q - 1) ^ m = 0 := by
    let t := algebraMap S Ah(R) h
    have he : E.left t = E.test.q - 1 := by
      change E.left (algebraMap S Ah(R) (Polynomial.X - 1)) = E.test.q - 1
      rw [map_sub, map_one, map_sub, map_one, E.ab.first]
    have hz : Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m) (t ^ m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)
    rw [← map_one g, ← map_sub, ← he, ← map_pow, ← map_pow, ← RingHom.comp_apply,
      show g.comp E.left = i.comp u from ha, RingHom.comp_apply, RingHom.comp_apply, hz,
      map_zero, map_zero]
  exact E.integral_bounded hp g (ha.trans hb.symm) (hb.trans hc.symm) hn hbound
    (fun z => ⟨u z, (RingHom.congr_fun ha z).symm⟩) hm x

end MixedTriple
end Masullo.ADII.Scholze
