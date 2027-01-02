module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCoordinates

/-!
# One translation at a single vertex

Paper: Complete I.3.5.3.1, pp. 102–103. Translating one vertex by a chosen generator is dilation of exactly one variable. The translated difference is a multiple of the parameter times a coefficient in the very same envelope.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII Masullo.ADII.Affine ToricPresentation MvPolynomial

local notation "S" => Polynomial ℤ
variable {p : Nat.Primes} {r : ℕ} {R : Type} [CommRing R] [Algebra S R]
  {U : ToricPresentation r R} {G : Type} [CommGroup G] {g : Fin r → G}
  {M : Type} [CommRing M] (z : Coordinates p U g M)

namespace Coordinates

/-- Left translation of one entry of the tuple. -/
@[expose] def moveAt {a : ℕ} (j : Fin (a+1)) (w : G) (t : Fin (a+1) → G) :
    Fin (a+1) → G := fun k => if k = j then w * t k else t k

theorem moveAt_self {a : ℕ} (j : Fin (a+1)) (w : G) (t : Fin (a+1) → G) :
    moveAt j w t j = w * t j := ite_eq_left rfl

theorem moveAt_other {a : ℕ} {j k : Fin (a+1)} (hjk : k ≠ j) (w : G) (t : Fin (a+1) → G) :
    moveAt j w t k = t k := ite_eq_right hjk

private theorem translate_variable {a : ℕ} (j : Fin (a+1)) (i : Fin r)
    (t : Fin (a+1) → G) (l : Fin ((a+1)*r)) :
    z.val a (moveAt j (g i) t) ((U.blocks a).polynomial (X l)) =
      if l = finProdFinEquiv (j,i) then
        z.sc Polynomial.X * z.val a t ((U.blocks a).polynomial (X l))
      else z.val a t ((U.blocks a).polynomial (X l)) := by
  obtain ⟨⟨k,m⟩,rfl⟩ := (@finProdFinEquiv (a+1) r).surjective l
  rw [z.val_X, z.val_X]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hk : k = j
  · subst k
    rw [moveAt_self, mul_comm (g i), ← z.act_mul, z.action]
    by_cases hm : m = i
    · rw [ite_eq_left hm, map_mul, z.fixed, ite_eq_left ⟨rfl,hm⟩]
    · rw [ite_eq_right hm, ite_eq_right (fun e => hm e.2)]
  · rw [moveAt_other hk, ite_eq_right (fun e => hk e.1)]

/-- The logarithmic Jackson derivative in one ordinary vertex. -/
@[expose] def logPartial {a : ℕ} (j : Fin (a+1)) (i : Fin r) (x : (U.blocks a).coeff) :
    (U.blocks a).coeff :=
  (U.blocks a).polynomial (X (finProdFinEquiv (j,i))) *
    (U.blocks a).partialOp (finProdFinEquiv (j,i)) x

theorem difference {a : ℕ} (j : Fin (a+1)) (i : Fin r) (t : Fin (a+1) → G)
    (x : (U.blocks a).coeff) :
    z.val a (moveAt j (g i) t) x - z.val a t x = z.sc h * z.val a t (logPartial j i x) := by
  have := z.sep
  have e := coordinate_difference (U.blocks a) (finProdFinEquiv (j,i)) p z.ideal
    (z.val a t) (z.val a (moveAt j (g i) t)) z.prime
    (by rw [z.val_C]; exact z.parameter)
    (fun s hs => by rw [z.val_C]; exact z.regular s hs)
    (fun s => by rw [z.val_C, z.val_C])
    (fun l => by rw [z.val_C]; exact z.translate_variable j i t l) x
  rw [← e, z.val_C, logPartial, map_mul, mul_assoc]

end Coordinates
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
