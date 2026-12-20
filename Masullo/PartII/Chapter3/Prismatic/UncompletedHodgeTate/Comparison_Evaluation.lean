module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Lift
public import Mathlib.Algebra.MvPolynomial.Eval
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Evaluation_Imports

/-! Integral evaluation on a chart defined by a family of divided equations.
The denominator clearing argument of Part I, NormalCone.Evaluation, works
with any regular parameter and an injective ambient scalar map. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison

section Clearing

variable {P R T : Type} [CommRing P] [CommRing R] [CommRing T]
  (i : P →+* R) (j : P →+* T) (a : P)

/-- Both coordinates have the same numerator after clearing a power of the denominator. -/
private def clears (x : R) (y : T) : Prop :=
  ∃ (n : ℕ) (p : P), i a ^ n * x = i p ∧ j a ^ n * y = j p

private theorem clears_base (p : P) : clears i j a (i p) (j p) :=
  ⟨0, p, by rw [pow_zero, one_mul], by rw [pow_zero, one_mul]⟩

private theorem clears_add {x x' : R} {y y' : T}
    (h : clears i j a x y) (h' : clears i j a x' y') :
    clears i j a (x + x') (y + y') := by
  obtain ⟨n, p, hp, hq⟩ := h
  obtain ⟨m, r, hr, hs⟩ := h'
  refine ⟨n + m, a ^ m * p + a ^ n * r, ?_, ?_⟩
  · rw [pow_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hr]
    ring
  · rw [pow_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hq, ← hs]
    ring

private theorem clears_mul {x x' : R} {y y' : T}
    (h : clears i j a x y) (h' : clears i j a x' y') :
    clears i j a (x * x') (y * y') := by
  obtain ⟨n, p, hp, hq⟩ := h
  obtain ⟨m, r, hr, hs⟩ := h'
  refine ⟨n + m, p * r, ?_, ?_⟩
  · rw [pow_add, map_mul, ← hp, ← hr, mul_mul_mul_comm]
  · rw [pow_add, map_mul, ← hq, ← hs, mul_mul_mul_comm]

private theorem clears_unique (hi : Function.Injective i) (ha : IsLeftRegular (j a))
    {x : R} {y y' : T} (h : clears i j a x y) (h' : clears i j a x y') : y = y' := by
  obtain ⟨n, p, hp, hq⟩ := h
  obtain ⟨m, r, hr, hs⟩ := h'
  have e : a ^ m * p = a ^ n * r := by
    apply hi
    rw [map_mul, map_mul, map_pow, map_pow, ← hp, ← hr, mul_left_comm]
  have H := congrArg j e
  rw [map_mul, map_mul, map_pow, map_pow, ← hq, ← hs, mul_left_comm] at H
  exact ha.pow m (ha.pow n H)

private theorem extend {V : Type} [CommRing V] [Algebra V R]
    (hi : Function.Injective i) (ha : IsLeftRegular (j a))
    (hV : ∀ v, ∃ p, i p = algebraMap V R v) (s : Set R)
    (hs : ∀ x ∈ s, ∃ y, clears i j a x y) :
    ∃ F : Algebra.adjoin V s →+* T, ∀ x y, clears i j a x.val y → F x = y := by
  have h (x : R) (hx : x ∈ Algebra.adjoin V s) : ∃ y, clears i j a x y := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap v =>
      obtain ⟨p, hp⟩ := hV v
      exact ⟨j p, hp ▸ clears_base i j a p⟩
    | add x z _ _ hx hz =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨w, hw⟩ := hz
      exact ⟨y + w, clears_add i j a hy hw⟩
    | mul x z _ _ hx hz =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨w, hw⟩ := hz
      exact ⟨y * w, clears_mul i j a hy hw⟩
  choose f hf using fun x : Algebra.adjoin V s => h x.val x.property
  have he (x : Algebra.adjoin V s) (y : T) (hy : clears i j a x.val y) : f x = y :=
    clears_unique i j a hi ha (hf x) hy
  refine ⟨{ toFun := f
            map_zero' := he 0 _ ?_
            map_one' := he 1 _ ?_
            map_add' := fun x z => he _ _ (clears_add i j a (hf x) (hf z))
            map_mul' := fun x z => he _ _ (clears_mul i j a (hf x) (hf z)) }, he⟩
  · change clears i j a 1 1
    simpa only [map_one] using clears_base i j a 1
  · change clears i j a 0 0
    simpa only [map_zero] using clears_base i j a 0

end Clearing

open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {V K U : Type} [CommRing V] [CommRing K] [CommRing U] [Algebra V K] [Algebra V U]
  {σ : Type} (E : Subalgebra V (MvPolynomial σ K)) (t : V)

/-- A presentation by labels and equations divided by the parameter.
Each equation has coefficients in the integral base. -/
structure DividedChart (x : σ → U) : Prop where
  hasX : ∀ i, X i ∈ E
  generates : ∃ s, E = Algebra.adjoin V (Set.range X ∪ s) ∧
    ∀ y ∈ s, ∃ f : MvPolynomial σ V,
      C (algebraMap V K t) * y = MvPolynomial.map (algebraMap V K) f ∧
      algebraMap V U t ∣ aeval x f

namespace DividedChart
variable {E t} {x : σ → U}

/-- Integral substitution at an arbitrary displacement of the chosen labels. -/
theorem evaluate (H : DividedChart E t x) (hi : Function.Injective (algebraMap V K))
    (ht : IsLeftRegular (algebraMap V U t)) (y : σ → U) :
    ∃ a : E →ₐ[V] U, ∀ j, a ⟨X j,H.hasX j⟩ = x j + algebraMap V U t * y j := by
  let z := fun j => x j + algebraMap V U t * y j
  let i := MvPolynomial.map (σ := σ) (algebraMap V K)
  let j := (aeval (R := V) z).toRingHom
  have he (f : MvPolynomial σ V) : algebraMap V U t ∣ aeval z f - aeval x f := by
    let p := Ideal.Quotient.mk (Ideal.span {algebraMap V U t})
    have h : p.comp (aeval (R := V) z).toRingHom = p.comp (aeval (R := V) x).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      · intro l
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
        rw [show z l = x l + algebraMap V U t * y l from rfl, map_add, map_mul,
          show p (algebraMap V U t) = 0 from
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul, add_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_sub p _ _).trans (sub_eq_zero.mpr (RingHom.congr_fun h f))))
  obtain ⟨s,hs,hf⟩ := H.generates
  subst E
  have hj (a : V) : j (C a) = algebraMap V U a := aeval_C _ _
  have hjt : IsLeftRegular (j (C t)) := by rw [hj]; exact ht
  have hi' (v : V) : i (C v) = algebraMap V (MvPolynomial σ K) v := by
    unfold i
    rw [map_C]
    rfl
  obtain ⟨F,hF⟩ := extend i j (C t) (MvPolynomial.map_injective _ hi) hjt
    (fun v => ⟨C v, hi' v⟩) (Set.range X ∪ s) (by
      rintro w (⟨l,rfl⟩|hw)
      · have h := clears_base i j (C t) (X l)
        rw [show i (X l) = X l from MvPolynomial.map_X _ _] at h
        exact ⟨_,h⟩
      · obtain ⟨f,h,g⟩ := hf w hw
        have g' := dvd_add (he f) g
        rw [sub_add_cancel] at g'
        obtain ⟨u,hu⟩ := g'
        exact ⟨u,1,f,by rw [pow_one,hi']; exact h,by rw [pow_one,hj]; exact hu.symm⟩)
  have hb (a : V) : F (algebraMap V _ a) = algebraMap V U a := by
    refine (hF _ _ ?_).trans (hj a)
    have h := clears_base i j (C t) (C a)
    rw [hi'] at h
    exact h
  refine ⟨{ F with commutes' := hb }, fun l => ?_⟩
  have h := clears_base i j (C t) (X l)
  rw [show i (X l) = X l from MvPolynomial.map_X _ _] at h
  exact (hF _ _ h).trans (aeval_X z l)


private theorem polynomial_value (H : DividedChart E t x) (f : MvPolynomial σ V) :
    (aeval (fun j => (⟨X j,H.hasX j⟩ : E)) f).val =
      MvPolynomial.map (algebraMap V K) f := by
  induction f using MvPolynomial.induction_on with
  | C v => rw [aeval_C, map_C]; rfl
  | add p q hp hq => rw [map_add, Subalgebra.coe_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Subalgebra.coe_mul, map_mul, hp, aeval_X, map_X]

/-- Regularity of the parameter makes extensions from polynomial variables unique. -/
theorem ext (H : DividedChart E t x) (ht : IsLeftRegular (algebraMap V U t))
    (a b : E →ₐ[V] U) (hab : ∀ j, a ⟨X j,H.hasX j⟩ = b ⟨X j,H.hasX j⟩) : a = b := by
  let ι := aeval (R := V) (fun j => (⟨X j,H.hasX j⟩ : E))
  have hι : a.comp ι = b.comp ι := by
    ext j
    rw [AlgHom.comp_apply, AlgHom.comp_apply, show ι (X j) = ⟨X j,H.hasX j⟩ from aeval_X _ j]
    exact hab j
  obtain ⟨s,hs,hf⟩ := H.generates
  subst E
  apply AlgHom.ext
  rintro ⟨w,hw⟩
  induction hw using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨j,rfl⟩|h
    · exact hab j
    obtain ⟨f,hf',-⟩ := hf z h
    have he : algebraMap V (Algebra.adjoin V (Set.range X ∪ s)) t * ⟨z,Algebra.subset_adjoin
        (Or.inr h)⟩ = ι f := by
      apply Subtype.ext
      exact hf'.trans (H.polynomial_value f).symm
    apply ht
    beta_reduce
    rw [← a.commutes, ← map_mul, he, a.commutes, ← b.commutes, ← map_mul, he]
    exact DFunLike.congr_fun hι f
  | algebraMap v => exact (a.commutes v).trans (b.commutes v).symm
  | add z w hz hw az aw =>
    exact (map_add a ⟨z,hz⟩ ⟨w,hw⟩).trans ((congrArg₂ (· + ·) az aw).trans
      (map_add b ⟨z,hz⟩ ⟨w,hw⟩).symm)
  | mul z w hz hw az aw =>
    exact (map_mul a ⟨z,hz⟩ ⟨w,hw⟩).trans ((congrArg₂ (· * ·) az aw).trans
      (map_mul b ⟨z,hz⟩ ⟨w,hw⟩).symm)

end DividedChart

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
