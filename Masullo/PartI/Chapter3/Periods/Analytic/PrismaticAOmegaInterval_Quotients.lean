module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Linear

/-!
# Multiplication on the two coefficients of an interval

Paper: Complete I.3.5.3.1, p. 102. Tests for p-torsion pass from the ground ring to the
interval. This applies both to the parameter quotient and to boundedness modulo the prism ideal.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

local notation "E" => pairs t
local notation "ι" => algebraMap R E

theorem dvd_point (ht : IsRegular t) (d x y : R) :
    ι d ∣ point t x y ↔ d ∣ x ∧ d ∣ y := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨w, hw⟩ := exists_point t z
    rw [hw] at hz
    have h₁ : x = d * left t z := congrArg (left t) hz
    have h₂ : x + t * y = d * (left t z + t * w) := congrArg (right t) hz
    refine ⟨⟨_,h₁⟩, w, ht.left ?_⟩
    rw [h₁, mul_add, mul_left_comm d t] at h₂
    exact add_left_cancel h₂
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    refine ⟨point t a b, ?_⟩
    apply ext
    · rfl
    rw [map_mul, right_algebraMap, right_point, right_point]
    ring

theorem scale_point (a x y : R) :
    ι a * point t x y = point t (a*x) (a*y) := by
  apply ext
  · rfl
  rw [map_mul, right_algebraMap, right_point, right_point]
  ring

theorem quotient_transfer (ht : IsRegular t) {d a b : R}
    (h : ∀ z : R ⧸ Ideal.span {d}, Ideal.Quotient.mk _ a * z = 0 →
      Ideal.Quotient.mk _ b * z = 0) (z : E ⧸ Ideal.span {ι d})
    (hz : Ideal.Quotient.mk _ (ι a) * z = 0) : Ideal.Quotient.mk _ (ι b) * z = 0 := by
  have hb : ∀ x, d ∣ a*x → d ∣ b*x := by
    intro x hx
    have h' := h (Ideal.Quotient.mk _ x)
    rwa [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, imp_iff_right hx] at h'
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y,hy⟩ := exists_point t w
  rw [hy, ← map_mul, scale_point, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    dvd_point t ht] at hz ⊢
  exact ⟨hb _ hz.1, hb _ hz.2⟩

theorem p_regular (ht : IsRegular t) {p : ℕ} (hp : IsLeftRegular (p : R ⧸ Ideal.span {t})) :
    IsLeftRegular (p : E ⧸ Ideal.span {ι t}) := by
  intro x y h
  have he : (p : E ⧸ Ideal.span {ι t}) * (x - y) = 0 := by
    rw [mul_sub]
    exact sub_eq_zero.mpr h
  have H := quotient_transfer t ht (d := t) (a := (p : R)) (b := 1) (fun z hz => by
    rw [map_one, one_mul]
    rw [map_natCast] at hz
    exact hp (hz.trans (mul_zero _).symm)) (x-y)
  rw [map_natCast, map_natCast, map_one, map_one, one_mul] at H
  exact sub_eq_zero.mp (H he)

theorem bounded (ht : IsRegular t) {p : ℕ} {d : R}
    (hb : ∃ n : ℕ, ∀ x : R ⧸ Ideal.span {d}, (∃ m : ℕ, (p : R ⧸ Ideal.span {d})^m * x = 0) →
      (p : R ⧸ Ideal.span {d})^n * x = 0) :
    ∃ n : ℕ, ∀ x : E ⧸ Ideal.span {ι d}, (∃ m : ℕ, (p : E ⧸ Ideal.span {ι d})^m * x = 0) →
      (p : E ⧸ Ideal.span {ι d})^n * x = 0 := by
  obtain ⟨n,hn⟩ := hb
  refine ⟨n, ?_⟩
  rintro z ⟨m,hm⟩
  have H := quotient_transfer t ht (d := d) (a := (p : R)^m) (b := (p : R)^n)
    (fun x hx => by
      simp only [map_pow, map_natCast] at hx ⊢
      exact hn x ⟨m,hx⟩) z
  simp only [map_pow, map_natCast] at H
  exact H hm

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
