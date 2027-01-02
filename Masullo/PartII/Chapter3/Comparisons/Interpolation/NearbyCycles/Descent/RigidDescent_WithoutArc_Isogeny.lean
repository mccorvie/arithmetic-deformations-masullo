module

public import Mathlib.RingTheory.RingHomProperties
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Puncture
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Maps of rings which are invertible up to a bounded power of `p`

Paper: Complete Theorem II.3.8.4.1, p. 211. A map of rings whose kernel and cokernel are killed
by a power of `p`, uniformly modulo all powers of `p`, induces an isomorphism on `p`-adic
completions after inverting `p`. The condition is stable under base change, which allows us to
apply it to every term of a Čech diagram.
-/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.WithoutArc
universe u

/-- A map of rings is a `p`-isogeny if multiples of `p` in the target come from the source, and
an element of the source divisible by `p ^ n` in the target is itself divisible by `p ^ n` after
multiplication by a power of `p` independent of `n`. -/
@[expose] public def Isogeny (p : ℕ) {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    Prop :=
  (∃ k : ℕ, ∀ (n : ℕ) (x : A), (p : B) ^ n ∣ f x → (p : A) ^ n ∣ (p : A) ^ k * x) ∧
    ∀ y : B, ∃ x : A, f x = p * y

section Algebra
variable (p : ℕ) {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

private theorem respects : RingHom.RespectsIso (Isogeny.{u} p) := by
  constructor
  · intro R S T _ _ _ f e hf
    obtain ⟨⟨k, hk⟩, hs⟩ := hf
    refine ⟨⟨k, fun n x h ↦ hk n x ?_⟩, fun y ↦ ?_⟩
    · obtain ⟨z, hz⟩ := h
      refine ⟨e.symm z, e.injective ?_⟩
      rw [map_mul, map_pow, map_natCast, e.apply_symm_apply]
      exact hz
    · obtain ⟨x, hx⟩ := hs (e.symm y)
      refine ⟨x, ?_⟩
      change e (f x) = _
      rw [hx, map_mul, map_natCast, e.apply_symm_apply]
  · intro R S T _ _ _ f e hf
    obtain ⟨⟨k, hk⟩, hs⟩ := hf
    refine ⟨⟨k, fun n x h ↦ ?_⟩, fun y ↦ ?_⟩
    · obtain ⟨z, hz⟩ := hk n (e x) h
      refine ⟨e.symm z, e.injective ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow, map_natCast, e.apply_symm_apply]
      exact hz
    · obtain ⟨x, hx⟩ := hs y
      exact ⟨e.symm x, (congrArg f (e.apply_symm_apply x)).trans hx⟩

open scoped TensorProduct

/-- The inverse up to a power of `p`, with values in a quotient of the new base. -/
private theorem partial_inverse [Algebra A B] [Algebra A C] {k : ℕ}
    (hk : ∀ (n : ℕ) (x : A), (p : B) ^ n ∣ algebraMap A B x → (p : A) ^ n ∣ (p : A) ^ k * x)
    (hs : ∀ y : B, ∃ x : A, algebraMap A B x = p * y) (n : ℕ) :
    ∃ g : B →ₗ[A] C ⧸ Ideal.span {(p : C) ^ n},
      g 1 = Ideal.Quotient.mk _ ((p : C) ^ (k + 1)) := by
  choose s hs using hs
  let q : A →+* C ⧸ Ideal.span {(p : C) ^ n} := algebraMap A _
  have key (x : A) (y : B) (h : algebraMap A B x = p * y) :
      q ((p : A) ^ k * s y) = q ((p : A) ^ k * x) := by
    have h0 : (p : B) ^ n ∣ algebraMap A B (s y - x) := by
      rw [map_sub, hs, h, sub_self]
      exact dvd_zero _
    obtain ⟨z, hz⟩ := hk n _ h0
    rw [← sub_eq_zero, ← map_sub, ← mul_sub, hz, map_mul]
    have h1 : q ((p : A) ^ n) = 0 := by
      rw [map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : C) ^ n})),
        ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [h1, zero_mul]
  refine ⟨{ toFun := fun y ↦ q ((p : A) ^ k * s y), map_add' := fun y z ↦ ?_,
            map_smul' := fun a y ↦ ?_ }, ?_⟩
  · refine (key (s y + s z) (y + z) ?_).trans ?_
    · rw [map_add, hs, hs, mul_add]
    · rw [mul_add, map_add]
  · refine (key (a * s y) (a • y) ?_).trans ?_
    · rw [map_mul, hs, Algebra.smul_def, mul_left_comm]
    · rw [mul_left_comm, map_mul, RingHom.id_apply, Algebra.smul_def]
  · change q ((p : A) ^ k * s 1) = _
    refine (key (p : A) 1 ?_).trans ?_
    · rw [map_natCast, mul_one]
    · rw [← pow_succ, map_pow, map_natCast, map_pow, map_natCast]

private theorem tensor [Algebra A B] [Algebra A C] (h : Isogeny p (algebraMap A B)) :
    Isogeny p (algebraMap C (C ⊗[A] B)) := by
  obtain ⟨⟨k, hk⟩, hs⟩ := h
  refine ⟨⟨k + 1, fun n c hc ↦ ?_⟩, fun y ↦ ?_⟩
  · obtain ⟨g, hg⟩ := partial_inverse (C := C) p hk hs n
    let G : C ⊗[A] B →ₗ[C] C ⧸ Ideal.span {(p : C) ^ n} := g.liftBaseChange C
    have h1 : G (algebraMap C (C ⊗[A] B) c) = Ideal.Quotient.mk _ (c * (p : C) ^ (k + 1)) := by
      change G (c ⊗ₜ[A] 1) = _
      rw [LinearMap.liftBaseChange_tmul, hg, map_mul]
      rfl
    obtain ⟨z, hz⟩ := hc
    have h2 : (p : C ⊗[A] B) ^ n * z = ((p : C) ^ n) • z := by
      rw [Algebra.smul_def, map_pow, map_natCast]
    rw [hz, h2, map_smul, Algebra.smul_def] at h1
    have h3 : algebraMap C (C ⧸ Ideal.span {(p : C) ^ n}) ((p : C) ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [h3, zero_mul] at h1
    rw [mul_comm]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1.symm)
  · induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, ha, hb, mul_add]⟩
    | tmul c b =>
      obtain ⟨x, hx⟩ := hs b
      refine ⟨x • c, ?_⟩
      change (x • c) ⊗ₜ[A] (1 : B) = _
      rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hx, ← nsmul_eq_mul,
        ← nsmul_eq_mul, TensorProduct.tmul_smul]

/-- Base change preserves `p`-isogenies. -/
public theorem isogeny_baseChange : RingHom.IsStableUnderBaseChange (Isogeny.{u} p) := by
  refine RingHom.IsStableUnderBaseChange.mk (respects p) ?_
  introv h
  exact tensor p h

end Algebra

section Complete
open Completed Complete.BettiLattices.FormalGluing.Support
variable (p : ℕ) {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
local notation "I(" A ")" => Ideal.span {(p : A)}
local notation "W(" A ")" => AdicCompletion I(A) A
local notation "ι(" A ")" => algebraMap A W(A)

private theorem mod_injective (n : ℕ) (x : A) (h : (p : W(A)) ^ n ∣ ι(A) x) :
    (p : A) ^ n ∣ x :=
  (unit_iso_mod p (CommRingCat.of A)).1 n x h

private theorem mod_surjective (n : ℕ) (y : W(A)) :
    ∃ x : A, (p : W(A)) ^ n ∣ y - ι(A) x :=
  (unit_iso_mod p (CommRingCat.of A)).2 n y

private theorem separated {x : W(A)} (h : ∀ n, (p : W(A)) ^ n ∣ x) : x = 0 := by
  have := LiftConstants.complete p A
  refine IsHausdorff.haus (I := I(W(A))) inferInstance x fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.mpr (h n)

private theorem complete_kernel {k : ℕ}
    (hk : ∀ (n : ℕ) (x : A), (p : B) ^ n ∣ f x → (p : A) ^ n ∣ (p : A) ^ k * x)
    (g : W(A) →+* W(B)) (hg : ∀ x, g (ι(A) x) = ι(B) (f x)) (a : W(A)) (ha : g a = 0) :
    (p : W(A)) ^ k * a = 0 := by
  refine separated p fun n ↦ ?_
  obtain ⟨x, z, hz⟩ := mod_surjective p n a
  have h1 : (p : W(B)) ^ n ∣ ι(B) (f x) := by
    refine ⟨-g z, ?_⟩
    have h := congrArg g hz
    rw [map_sub, ha, hg, map_mul, map_pow, map_natCast] at h
    rw [mul_neg, ← h, zero_sub, neg_neg]
  obtain ⟨w, hw⟩ := hk n x (mod_injective p n _ h1)
  refine ⟨ι(A) w + (p : W(A)) ^ k * z, ?_⟩
  have h2 := congrArg ι(A) hw
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast] at h2
  rw [mul_add, ← h2, mul_left_comm, ← hz, ← mul_add, add_sub_cancel]

private theorem complete_image (hs : ∀ y : B, ∃ x : A, f x = p * y)
    (g : W(A) →+* W(B)) (hg : ∀ x, g (ι(A) x) = ι(B) (f x)) (y : W(B)) :
    ∃ a : W(A), g a = p * y := by
  have step (y : W(B)) : ∃ (x : A) (z : W(B)), (p : W(B)) * y = ι(B) (f x) + p * (p * z) := by
    obtain ⟨b, z, hz⟩ := mod_surjective p 1 y
    obtain ⟨x, hx⟩ := hs b
    refine ⟨x, z, ?_⟩
    rw [hx, map_mul, map_natCast, ← mul_add, eq_comm]
    rw [pow_one] at hz
    rw [← hz, add_sub_cancel]
  choose x next hx using step
  let r : ℕ → W(B) := fun n ↦ next^[n] y
  let s : ℕ → W(A) := fun n ↦ ∑ i ∈ Finset.range n, (p : W(A)) ^ i * ι(A) (x (r i))
  have hr (n : ℕ) : (p : W(B)) * y = g (s n) + (p : W(B)) ^ n * (p * r n) := by
    induction n with
    | zero => simp only [s, r, Finset.range_zero, Finset.sum_empty, map_zero, zero_add, pow_zero,
        one_mul, Function.iterate_zero, id_eq]
    | succ n ih =>
      have h1 : r (n + 1) = next (r n) := Function.iterate_succ_apply' next n y
      have h2 : s (n + 1) = s n + (p : W(A)) ^ n * ι(A) (x (r n)) := Finset.sum_range_succ _ n
      rw [ih, hx (r n), h1, h2, map_add, map_mul, map_pow, map_natCast, hg]
      ring
  have := LiftConstants.complete p A
  have hc : ∀ {m n : ℕ}, m ≤ n →
      s m ≡ s n [SMOD (I(W(A)) ^ m • ⊤ : Submodule W(A) W(A))] := by
    intro m n hmn
    rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact Ideal.zero_mem _
    | succ n hn ih =>
      have h2 : s (n + 1) = s n + (p : W(A)) ^ n * ι(A) (x (r n)) := Finset.sum_range_succ _ n
      rw [h2, add_sub_right_comm]
      exact Ideal.add_mem _ ih (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hn)))
  obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := I(W(A))) inferInstance hc
  refine ⟨a, sub_eq_zero.mp (separated p fun n ↦ ?_)⟩
  have h := ha n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨-(g z) - p * r n, ?_⟩
  have h3 := congrArg g hz
  rw [map_sub, map_mul, map_pow, map_natCast] at h3
  rw [hr n, mul_sub, mul_neg, ← h3]
  ring

/-- A `p`-isogeny induces a bijection on the `p`-adic completions after inverting `p`. -/
public theorem isogeny_puncture (h : Isogeny p f) :
    Function.Bijective (punctureMap f (map_natCast f p)) := by
  obtain ⟨⟨k, hk⟩, hs⟩ := h
  let g := adicHom f (map_natCast f p)
  have hg (x : A) : g (ι(A) x) = ι(B) (f x) := adicHom_of f _ x
  let jA := algebraMap W(A) (Localization.Away (ι(A) (p : A)))
  let jB := algebraMap W(B) (Localization.Away (ι(B) (p : B)))
  let P := punctureMap f (map_natCast f p)
  have hP (x : W(A)) : P (jA x) = jB (g x) := punctureMap_apply f _ x
  have ua : IsUnit (jA (p : W(A))) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ι(A) (p : A)))
      (ι(A) (p : A))
    rwa [map_natCast ι(A)] at this
  have ub : IsUnit (jB (p : W(B))) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ι(B) (p : B)))
      (ι(B) (p : B))
    rwa [map_natCast ι(B)] at this
  constructor
  · refine (injective_iff_map_eq_zero P).mpr fun z hz ↦ ?_
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (ι(A) (p : A)) z
    have h1 : jB (g a) = 0 := by
      rw [← hP]
      refine (congrArg P ha.symm).trans ?_
      rw [map_mul, hz, zero_mul]
    obtain ⟨⟨c, m, hm⟩, hc⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (ι(B) (p : B))) _ _).mp h1
    have hm' : (p : W(B)) ^ m = c := by
      rw [← hm]
      exact congrArg (· ^ m) (map_natCast ι(B) p).symm
    have h2 : g ((p : W(A)) ^ m * a) = 0 := by
      rw [map_mul, map_pow, map_natCast, hm']
      exact hc
    have h3 := congrArg jA (complete_kernel p f hk g hg _ h2)
    rw [← mul_assoc, ← pow_add, map_mul, map_pow, map_zero] at h3
    have h4 : jA a = 0 := (ua.pow _).mul_right_eq_zero.mp h3
    have h5 : z * jA (p : W(A)) ^ n = 0 :=
      (congrArg (fun t ↦ z * jA t ^ n) (map_natCast ι(A) p).symm).trans (ha.trans h4)
    exact (ua.pow n).mul_left_eq_zero.mp h5
  · intro z
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (ι(B) (p : B)) z
    obtain ⟨a, ha⟩ := complete_image p f hs g hg b
    let v := (ua.pow (n + 1)).unit
    refine ⟨jA a * ↑v⁻¹, (ub.pow (n + 1)).mul_right_cancel ?_⟩
    have hv : P ↑v⁻¹ * jB (p : W(B)) ^ (n + 1) = 1 := by
      have e : P (jA (p : W(A))) = jB (p : W(B)) := by rw [hP, map_natCast g]
      rw [← e, ← map_pow, ← map_mul]
      exact (congrArg P v.inv_mul).trans (map_one P)
    change P (jA a * ↑v⁻¹) * _ = _
    rw [map_mul, mul_assoc, hv, mul_one, hP, ha, map_mul, pow_succ, ← mul_assoc]
    have hb' : z * jB (p : W(B)) ^ n = jB b :=
      (congrArg (fun t ↦ z * jB t ^ n) (map_natCast ι(B) p).symm).trans hb
    rw [hb', mul_comm]

end Complete

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.WithoutArc
