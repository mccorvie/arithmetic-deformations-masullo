module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedStar_Segments

/-!
# Normalized coefficients and starred evaluations

Paper: Complete I.3.5.3.1, pp. 102–103. The ordinary codegeneracies repeat adjacent old vertices and leave the distinguished vertex fixed. This gives the successive vanishings required for all the horizontal factors.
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

open SimplexCategory
open scoped Simplicial

private theorem repeat_star {b : ℕ} (i : Fin (b+1)) (t : Fin (b+3) → G)
    (ht : t i.castSucc.castSucc = t i.succ.castSucc) :
    ∃ t' : Fin (b+2) → G, t' ∘ keepStar (σ i).toOrderHom = t := by
  refine ⟨t ∘ keepStar i.castSucc.succAbove, funext fun k => ?_⟩
  change t (keepStar i.castSucc.succAbove (keepStar i.predAbove k)) = t k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [keepStar, keepStar, Fin.lastCases_last, Fin.lastCases_last]
  rw [keepStar, keepStar, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  by_cases e : j = i.castSucc
  · rw [e, Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self, ht]
  rw [Fin.succAbove_predAbove e]

open CategoryTheory

private theorem simplex_zero {s t : SimplexCategory} (f : s ⟶ t)
    (a c : ℕ) (ha : s.len = a) (hc : t.len = c)
    (l : Fin (a+1) → Fin (c+1)) (hl : l = (ha ▸ hc ▸ (f.toOrderHom : Fin (s.len+1) → Fin (t.len+1))))
    (x : U.starred.obj s) (hx : U.starred.map f x = 0)
    (t' : Fin (c+2) → G) :
    let u : U.starred.obj s ⟶ (U.blocks (a+1)).coeff := eqToHom (by subst a; rfl)
    z.val (a+1) (t' ∘ keepStar l) (u x) = 0 := by
  subst a c l
  exact (z.val_block t' (keepStar f.toOrderHom) x).symm.trans
    ((congrArg (z.val (t.len+1) t') hx).trans (map_zero (z.val (t.len+1) t')))

private theorem degenerate_val {b : ℕ} (x : normalizedCoeff U.starred (b+1)) (i : Fin (b+1))
    (t' : Fin (b+2) → G) :
    z.val (b+2) (t' ∘ keepStar (σ i).toOrderHom) x.val = 0 :=
  z.simplex_zero (σ i) (b+1) b rfl rfl (σ i).toOrderHom rfl x.val
    ((mem_normalizedCoeff U.starred b x.val).mp x.property i) t'

theorem vanish_star {b : ℕ} (x : normalizedCoeff U.starred b) :
    z.Vanishes 0 b (a := b+1) x.val := by
  intro j _ hj t ht
  cases b with
  | zero => omega
  | succ b =>
    let i : Fin (b+1) := ⟨j.val, by omega⟩
    have hh : t i.castSucc.castSucc = t i.succ.castSucc := ht
    obtain ⟨t', et⟩ := repeat_star i t hh
    rw [← et]
    exact z.degenerate_val x i t'

theorem normalized_star_power (hr : IsLeftRegular (z.sc h)) {b : ℕ}
    (x : normalizedCoeff U.starred b) (t : Fin (b+1) → G) (ht : Generated g t) :
    z.sc h ^ b ∣ z.atStar b t x.val := by
  refine z.segment_power (a := b+1) hr b 0 (by omega) x.val (z.vanish_star x) (Fin.snoc t 1) ?_
  intro k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [Fin.snoc_last]
    exact Subgroup.one_mem _
  rw [Fin.snoc_castSucc]
  exact ht i

end Coordinates
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
