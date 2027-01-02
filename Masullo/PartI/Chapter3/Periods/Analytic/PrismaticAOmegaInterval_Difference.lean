module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Quotients

/-!
# One step in divisibility of normalized evaluations

Paper: Complete I.3.5.3.1, p. 102. Lift the first still varying edge to a pair. When the left
value vanishes, a multiple of the kth power of the parameter on this pair yields a multiple of
the next power at its right endpoint.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

/-- An extra factor at the second endpoint, using regularity only for the
first endpoint. -/
theorem next_power (ht : IsRegular t) (k : ℕ) {a : pairs t}
    (h : algebraMap R (pairs t) t ^ k ∣ a) (hz : left t a = 0) :
    t ^ (k + 1) ∣ right t a := by
  obtain ⟨w,rfl⟩ := h
  rw [map_mul, map_pow, left_algebraMap] at hz
  have h0 : left t w = 0 := (ht.pow k).left (hz.trans (mul_zero _).symm)
  have hw := difference t w
  rw [h0, sub_zero] at hw
  rw [map_mul, map_pow, right_algebraMap, pow_succ]
  exact mul_dvd_mul_left _ hw

/-- Collapse vertex i onto its successor and keep the others fixed. -/
@[expose] def repeatNext {n : ℕ} (i : Fin (n+1)) (r : Fin (n+2)) : Fin (n+2) :=
  i.castSucc.succAbove (i.predAbove r)

theorem repeatNext_ne {n : ℕ} {i : Fin (n+1)} {r : Fin (n+2)} (h : r ≠ i.castSucc) :
    repeatNext i r = r := Fin.succAbove_predAbove h

theorem repeatNext_at {n : ℕ} (i : Fin (n+1)) :
    repeatNext i i.castSucc = i.succ := by
  rw [repeatNext, Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]

theorem join_edge {n : ℕ} (i : Fin (n+1)) (f : Fin (n+2) → R)
    (h : t ∣ f i.succ - f i.castSucc) (r : Fin (n+2)) :
    t ∣ f r - f (repeatNext i r) := by
  by_cases he : r = i.castSucc
  · rw [he, repeatNext_at, ← neg_sub, dvd_neg]
    exact h
  rw [repeatNext_ne he, sub_self]
  exact dvd_zero _

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
