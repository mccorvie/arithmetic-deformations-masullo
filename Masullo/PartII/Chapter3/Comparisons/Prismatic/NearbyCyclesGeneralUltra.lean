module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeBoolean
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic
public import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Separated ultraproducts of complete geometric points

The raw valuation ring retains infinitesimals. Its separated quotient
is again a complete geometric point, with no rank condition.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open Filter TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeBoolean

universe u
variable {p : ℕ} [Fact p.Prime]

section Quotients

variable {R : Type u} [CommRing R]

private theorem precomplete [IsPrecomplete (Ideal.span {(p : R)}) R] (I : Ideal R) :
    IsPrecomplete (Ideal.span {(p : R ⧸ I)}) (R ⧸ I) := by
  have h := IsPrecomplete.of_finite (Ideal.span {(p : R)}) (R ⧸ I)
  rwa [← IsPrecomplete.map_algebraMap_iff (S := R ⧸ I), Ideal.map_span,
    Set.image_singleton, map_natCast] at h

@[expose] def infinitesimals (p : ℕ) (R : Type u) [CommRing R] : Ideal R :=
  ⨅ n : ℕ, Ideal.span {(p : R) ^ n}

theorem mem_infinitesimals (x : R) :
    x ∈ infinitesimals p R ↔ ∀ n : ℕ, (p : R) ^ n ∣ x := by
  simp only [infinitesimals, Ideal.mem_iInf, Ideal.mem_span_singleton]

theorem separated_complete [IsPrecomplete (Ideal.span {(p : R)}) R] :
    IsAdicComplete (Ideal.span {(p : R ⧸ infinitesimals p R)}) (R ⧸ infinitesimals p R) where
  toIsPrecomplete := precomplete _
  haus' := by
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (mem_infinitesimals x).mpr
    intro n
    specialize hz n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
    obtain ⟨b, hb⟩ := hz
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_natCast (Ideal.Quotient.mk (infinitesimals p R)), ← map_pow, ← map_mul,
      Ideal.Quotient.eq] at hb
    exact (dvd_sub_left (dvd_mul_right _ y)).mp ((mem_infinitesimals _).mp hb n)

variable [IsDomain R] [ValuationRing R]

private theorem prime (hn : ¬IsUnit (p : R)) :
    (infinitesimals p R).IsPrime where
  ne_top' := (Ideal.ne_top_iff_one _).mpr fun h =>
    hn (isUnit_of_dvd_one (by simpa only [pow_one] using (mem_infinitesimals _).mp h 1))
  mem_or_mem' := by
    intro x y h
    by_cases hx : x ∈ infinitesimals p R
    · exact .inl hx
    right
    rw [mem_infinitesimals] at hx h ⊢
    push Not at hx
    obtain ⟨n, hn⟩ := hx
    have hd : x ∣ (p : R) ^ n := (ValuationRing.dvd_total _ _).resolve_left hn
    intro m
    specialize h (n + m)
    rw [pow_add] at h
    exact (mul_dvd_mul_iff_left (show x ≠ 0 from fun he => hn (he ▸ dvd_zero _))).mp
      ((mul_dvd_mul_right hd _).trans h)

theorem separated_cell [IsPrecomplete (Ideal.span {(p : R)}) R]
    [TauCeti.IsAbsolutelyIntegrallyClosed R] (hp : (p : R) ≠ 0) (hn : ¬IsUnit (p : R)) :
    IsCell p (R ⧸ infinitesimals p R) := by
  have := prime hn
  let I := infinitesimals p R
  let f := Ideal.Quotient.mk I
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : ValuationRing (R ⧸ I) := { toPreValuationRing := hs.preValuationRing f.toMulHom }
  have := separated_complete (p := p) (R := R)
  have := TauCeti.IsAbsolutelyIntegrallyClosed.of_surjective f hs
  refine { p_ne_zero := ?_ }
  rw [← map_natCast f]
  intro h
  replace h := (mem_infinitesimals _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  apply hn
  apply isUnit_of_dvd_one
  apply (mul_dvd_mul_iff_left hp).mp
  simpa only [pow_two, mul_one] using h 2

end Quotients

section Families

variable {ι : Type u} (T : ι → Type u) [∀ i, CommRing (T i)] (U : Ultrafilter ι)

/-- Divisibility in the raw ultraproduct is eventual divisibility. -/
theorem raw_dvd (x y : ∀ i, T i) :
    Ideal.Quotient.mk (ideal T U) x ∣ Ideal.Quotient.mk (ideal T U) y ↔
      ∀ᶠ i in U, x i ∣ y i := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, mk_eq_iff] at hz
    exact Eventually.mono hz (fun i h => ⟨w i, h⟩)
  · intro h
    classical
    choose c hc using fun i => show ∃ c : T i, x i ∣ y i → y i = x i * c from by
      by_cases hi : x i ∣ y i
      · exact ⟨hi.choose, fun _ => hi.choose_spec⟩
      · exact ⟨0, fun e => (hi e).elim⟩
    refine ⟨Ideal.Quotient.mk (ideal T U) c, ?_⟩
    rw [← map_mul, mk_eq_iff]
    exact h.mono hc

variable [∀ i, IsCell p (T i)]

theorem cell_product_complete :
    IsAdicComplete (Ideal.span {(p : ∀ i, T i)}) (∀ i, T i) :=
  (isAdicComplete_pi_span_singleton_iff _).mpr
    (fun i => IsCell.toIsAdicComplete (p := p) (V := T i))

theorem raw_cell :
    let R := (∀ i, T i) ⧸ ideal T U
    ∃ _ : IsDomain R, ValuationRing R ∧ IsPrecomplete (Ideal.span {(p : R)}) R ∧
    TauCeti.IsAbsolutelyIntegrallyClosed R ∧ (p : R) ≠ 0 ∧ ¬ IsUnit (p : R) := by
  have (i : ι) : IsDomain (T i) := IsCell.toIsDomain (p := p)
  have (i : ι) : ValuationRing (T i) := IsCell.toValuationRing (p := p)
  have (i : ι) : TauCeti.IsAbsolutelyIntegrallyClosed (T i) :=
    IsCell.toIsAbsolutelyIntegrallyClosed (p := p)
  have := cell_product_complete (p := p) T
  refine ⟨quotient_isDomain T U, quotient_valuationRing T U, precomplete _, inferInstance, ?_, ?_⟩
  · intro h
    rw [← map_natCast (Ideal.Quotient.mk (ideal T U)), Ideal.Quotient.eq_zero_iff_mem,
      mem_ideal_iff] at h
    obtain ⟨i, hi⟩ := (show ∀ᶠ i in U, (p : T i) = 0 from h).exists
    exact IsCell.p_ne_zero (p := p) hi
  · intro h
    have he : (p : (∀ i, T i) ⧸ ideal T U) ∣ 1 := h.dvd
    rw [← map_natCast (Ideal.Quotient.mk (ideal T U)),
      ← map_one (Ideal.Quotient.mk (ideal T U)), raw_dvd] at he
    obtain ⟨i, hi⟩ := he.exists
    exact IsCell.not_isUnit_p (p := p) (V := T i) (isUnit_of_dvd_one hi)

end Families

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
