module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Linear

/-!
# Delta structure on two evaluations

Paper: Complete I.3.5.3.1, p. 102. The p-regular quotient modulo q − 1 lets us cancel p after
reduction. Hence the two endpoint maps respect delta.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

variable {p : ℕ} [Fact p.Prime] [DeltaRing p R] {q : R}

omit [Fact p.Prime] [DeltaRing p R] in
theorem cancel_p {x : R} (hp : IsLeftRegular (p : R ⧸ Ideal.span {t}))
    (hx : t ∣ (p : R) * x) : t ∣ x := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  rw [map_mul, map_natCast] at hx
  exact hp (hx.trans (mul_zero _).symm)

theorem delta_congruent (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1}))
    {a b : R} (h : q - 1 ∣ b - a) : q - 1 ∣ delta p b - delta p a := by
  have hφ : q - 1 ∣ frobenius p R b - frobenius p R a := by
    rw [← map_sub]
    obtain ⟨z,hz⟩ := h
    rw [hz, map_mul, frobenius_sub_one_of_delta_eq_zero hq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hpow : q - 1 ∣ b ^ p - a ^ p :=
    h.trans (sub_dvd_pow_sub_pow _ _ _)
  apply cancel_p _ hp
  rw [frobenius_apply, frobenius_apply] at hφ
  simpa only [add_sub_add_comm, add_sub_cancel_left, mul_sub] using dvd_sub hφ hpow

/-- The canonical delta structure, calculated separately at the two endpoints. -/
@[instance_reducible] def deltaStructure (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1})) : DeltaRing p (pairs (q - 1)) :=
  DeltaRing.subring (pairs (q - 1)).toSubring (fun _ h => delta_congruent hq hp h)

section
local notation "E" => pairs (q - 1)

theorem left_delta (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1})) :
    letI := deltaStructure hq hp
    ∀ a : E, left (q - 1) (delta p a) = delta p (left (q - 1) a) :=
  fun a => (congrArg Prod.fst (coe_delta_subring (p := p) (pairs (q - 1)).toSubring
    (fun _ h => delta_congruent hq hp h) a)).trans (fst_delta a.val)

theorem right_delta (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1})) :
    letI := deltaStructure hq hp
    ∀ a : E, right (q - 1) (delta p a) = delta p (right (q - 1) a) :=
  fun a => (congrArg Prod.snd (coe_delta_subring (p := p) (pairs (q - 1)).toSubring
    (fun _ h => delta_congruent hq hp h) a)).trans (snd_delta a.val)

theorem diagonal_delta (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1})) :
    letI := deltaStructure hq hp
    ∀ a : R, delta p (algebraMap R E a) = algebraMap R E (delta p a) :=
  fun _ => ext _ (left_delta hq hp _) (right_delta hq hp _)

theorem left_phi (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1})) :
    letI := deltaStructure hq hp
    ∀ a : E, left (q - 1) (frobenius p E a) = frobenius p R (left (q - 1) a) := by
  let := deltaStructure hq hp
  intro a
  rw [frobenius_apply, frobenius_apply, map_add, map_mul, map_pow, map_natCast, left_delta hq hp]

theorem right_phi (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1})) :
    letI := deltaStructure hq hp
    ∀ a : E, right (q - 1) (frobenius p E a) = frobenius p R (right (q - 1) a) := by
  let := deltaStructure hq hp
  intro a
  rw [frobenius_apply, frobenius_apply, map_add, map_mul, map_pow, map_natCast, right_delta hq hp]

end

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
