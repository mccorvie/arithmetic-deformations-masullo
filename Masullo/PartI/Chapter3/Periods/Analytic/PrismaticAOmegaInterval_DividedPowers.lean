module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Delta

/-!
# Divided powers for congruent endpoints

Paper: Complete I.3.5.3.1, p. 102. Frobenius on the difference quotient introduces exactly the
factor [p]q. The divided power belongs to the required ideal because its left endpoint does.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

variable {p : ℕ} [Fact p.Prime] [DeltaRing p R] {q : R}
local notation "E" => pairs (q - 1)
local notation "ι" => algebraMap R E

theorem frobenius_le (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1}))
    {J : Ideal R} (hJ : J ≤ frobeniusPreimageIdeal p q) :
    letI := deltaStructure hq hp
    ideal (q - 1) J ≤ frobeniusPreimageIdeal p (ι q) := by
  let := deltaStructure hq hp
  intro a ha
  obtain ⟨z,hz⟩ := mem_frobeniusPreimageIdeal.mp (hJ ((mem_ideal _ _ _).mp ha))
  obtain ⟨y, hy⟩ := exists_point _ a
  refine mem_frobeniusPreimageIdeal.mpr ⟨point _ z (frobenius p R y), ?_⟩
  apply ext
  · rw [left_phi hq hp, hz, map_mul, map_qInteger, left_algebraMap, left_point]
  · have he : right (q - 1) a = left (q - 1) a + (q - 1) * y :=
      (congrArg (right _) hy).trans (right_point _ _ _)
    rw [right_phi hq hp, he, map_add, map_mul, frobenius_sub_one_of_delta_eq_zero hq,
      hz, map_mul, map_qInteger, right_algebraMap, right_point]
    ring

theorem regular_qInteger {n : ℕ} (hd : IsRegular (qInteger q n)) :
    IsRegular (qInteger (ι q) n) := by
  rw [← map_qInteger]
  exact regular _ hd

theorem left_gamma (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1}))
    (hd : IsRegular (qInteger q p)) :
    letI := deltaStructure hq hp
    ∀ a ∈ frobeniusPreimageIdeal p (ι q),
      left (q - 1) (gamma p (ι q) a) = gamma p q (left (q - 1) a) := by
  let := deltaStructure hq hp
  intro a ha
  symm
  apply gamma_eq_of_mul_eq hd
  have h := congrArg (left (q - 1)) (pAnalog_mul_gamma ha)
  rwa [map_mul, map_qInteger, left_algebraMap, map_add, left_delta hq hp, left_phi hq hp] at h

theorem gamma_stable (hq : delta p q = 0)
    (hp : IsLeftRegular (p : R ⧸ Ideal.span {q - 1}))
    (hd : IsRegular (qInteger q p)) {J : Ideal R} (hJ : J ≤ frobeniusPreimageIdeal p q)
    (hg : ∀ a ∈ J, gamma p q a ∈ J) :
    letI := deltaStructure hq hp
    ∀ a ∈ ideal (q - 1) J, gamma p (ι q) a ∈ ideal (q - 1) J := by
  let := deltaStructure hq hp
  intro a ha
  rw [mem_ideal, left_gamma hq hp hd _ (frobenius_le hq hp hJ ha)]
  exact hg _ ((mem_ideal _ _ _).mp ha)

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
