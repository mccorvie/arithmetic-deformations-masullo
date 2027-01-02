module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredShift

/-!
# Completed evaluations of toric tuples

Paper: Complete, I.1.7.1.1, p. 47, and I.3.5.3.1, p. 102.
The group translates, block substitutions and starred differential
are forced by the values of the polynomial variables.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII Masullo.ADII.Affine ToricPresentation MvPolynomial

local notation "S" => Polynomial ℤ
variable (p : Nat.Primes) {r : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation r R) {G : Type} [CommGroup G] (g : Fin r → G) (M : Type) [CommRing M]

/-- Algebraic data of an evaluation at tuples of translates of toric coordinates. -/
structure Coordinates where
  sc : S →+* M
  ideal : Ideal M
  sep : IsHausdorff ideal M
  prime : (p.val : M) ∈ ideal
  parameter : sc h ∈ ideal
  regular (s : S) (hs : s.eval 1 ≠ 0) : IsRegular (sc s)
  act : G → M →+* M
  act_one (x : M) : act 1 x = x
  act_mul (v w : G) (x : M) : act v (act w x) = act (v*w) x
  fixed (v : G) (s : S) : act v (sc s) = sc s
  u : Fin r → M
  action (i j : Fin r) : act (g i) (u j) = if j = i then sc Polynomial.X * u j else u j
  val (a : ℕ) (t : Fin (a+1) → G) : (U.blocks a).coeff →+* M
  val_C (a : ℕ) (t : Fin (a+1) → G) (s : S) :
    val a t ((U.blocks a).polynomial (C s)) = sc s
  val_X (a : ℕ) (t : Fin (a+1) → G) (j : Fin (a+1)) (i : Fin r) :
    val a t ((U.blocks a).polynomial (X (finProdFinEquiv (j,i)))) = act (t j) (u i)

namespace Coordinates

variable {p U g M} (z : Coordinates p U g M)

theorem unique {a : ℕ} (t : Fin (a+1) → G) (f : (U.blocks a).coeff →+* M)
    (hc : ∀ s, f ((U.blocks a).polynomial (C s)) = z.sc s)
    (hx : ∀ (j : Fin (a+1)) (i : Fin r), f ((U.blocks a).polynomial (X (finProdFinEquiv (j,i)))) =
      z.act (t j) (z.u i)) :
    z.val a t = f := by
  have := z.sep
  apply coefficient_ext (U.blocks a) p z.ideal _ _ z.prime
  · erw [z.val_C]
    exact z.parameter
  · intro s hs
    erw [z.val_C]
    exact z.regular s hs
  · intro s
    exact (z.val_C a t s).trans (hc s).symm
  · intro l
    obtain ⟨⟨j,i⟩,rfl⟩ := (@finProdFinEquiv (a+1) r).surjective l
    exact (z.val_X a t j i).trans (hx j i).symm

theorem polynomial_C {k : ℕ} (V : ToricPresentation k R) (s : S) :
    V.polynomial (C s) = algebraMap S V.coeff s := by
  rfl

theorem val_block {a b : ℕ} (t : Fin (b+1) → G) (l : Fin (a+1) → Fin (b+1))
    (x : (U.blocks a).coeff) :
    z.val b t (U.blockMap l x) = z.val a (t ∘ l) x := by
  refine RingHom.congr_fun (z.unique (t ∘ l) ((z.val b t).comp (U.blockMap l).toRingHom)
    (fun s => ?_) (fun j i => ?_)).symm x
  · change z.val b t (U.blockMap l _) = _
    rw [polynomial_C, AlgHom.commutes, ← polynomial_C]
    exact z.val_C b t s
  · change z.val b t (U.blockMap l _) = _
    rw [blockMap_X, z.val_X]
    rfl

theorem val_action {a : ℕ} (t : Fin (a+1) → G) (v : G) (x : (U.blocks a).coeff) :
    z.act v (z.val a t x) = z.val a (fun j => v * t j) x := by
  refine RingHom.congr_fun (z.unique (fun j => v * t j) ((z.act v).comp (z.val a t))
    (fun s => ?_) (fun j i => ?_)).symm x
  · rw [RingHom.comp_apply, z.val_C, z.fixed]
  · rw [RingHom.comp_apply, z.val_X, z.act_mul]

/-- Evaluation with the final block fixed to the original tuple. -/
@[expose] def atStar (b : ℕ) (t : Fin (b+1) → G) : (U.blocks (b+1)).coeff →+* M :=
  z.val (b+1) (Fin.snoc t 1)

theorem atStar_C (b : ℕ) (t : Fin (b+1) → G) (s : S) :
    z.atStar b t ((U.blocks (b+1)).polynomial (C s)) = z.sc s :=
  z.val_C _ _ _

theorem atStar_X (b : ℕ) (t : Fin (b+1) → G) (i : Fin r) :
    z.atStar b t ((U.blocks (b+1)).polynomial (X (finProdFinEquiv (Fin.last (b+1),i)))) =
      z.u i := by
  rw [atStar, z.val_X, Fin.snoc_last, z.act_one]

theorem atStar_old (b : ℕ) (t : Fin (b+1) → G) (x : (U.blocks b).coeff) :
    z.atStar b t (U.blockMap Fin.castSucc x) = z.val b t x := by
  rw [atStar, z.val_block]
  exact congrArg (fun y => z.val b y x) (funext fun j => Fin.snoc_castSucc _ _ j)

theorem atStar_block {a b : ℕ} (t : Fin (b+1) → G) (l : Fin (a+1) → Fin (b+1))
    (x : (U.blocks (a+1)).coeff) :
    z.atStar b t (U.blockMap (keepStar l) x) = z.atStar a (t ∘ l) x := by
  rw [atStar, atStar, z.val_block]
  refine congrArg (fun y => z.val (a+1) y x) (funext fun j => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) j <;>
    simp only [Function.comp_apply, keepStar, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.snoc_last, Fin.snoc_castSucc]

private theorem translate_X (b : ℕ) (i : Fin r) (t : Fin (b+1) → G)
    (l : Fin ((b+2)*r)) :
    z.act (g i) (z.atStar b (fun j => (g i)⁻¹ * t j)
      ((U.blocks (b+1)).polynomial (X l))) =
      if l = finProdFinEquiv (Fin.last (b+1),i) then
        z.sc Polynomial.X * z.atStar b t ((U.blocks (b+1)).polynomial (X l))
      else z.atStar b t ((U.blocks (b+1)).polynomial (X l)) := by
  obtain ⟨⟨j,k⟩,rfl⟩ := (@finProdFinEquiv (b+2) r).surjective l
  refine Fin.lastCases ?_ (fun d => ?_) j
  · rw [z.atStar_X, z.atStar_X, z.action]
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]
  · rw [atStar, atStar, z.val_X, z.val_X, Fin.snoc_castSucc, Fin.snoc_castSucc, z.act_mul,
      mul_inv_cancel_left]
    exact (ite_eq_right ((@finProdFinEquiv (b+2) r).injective.ne
      (fun he => (Fin.castSucc_ne_last d) (congrArg Prod.fst he)))).symm

/-- Simultaneous translation on old variables cancels the action there.
The only remaining difference is that in the starred coordinate. -/
theorem atStar_translate (b : ℕ) (i : Fin r) (t : Fin (b+1) → G)
    (x : (U.blocks (b+1)).coeff) :
    z.sc h * z.u i * z.atStar b t (U.starPartial b i x) =
      z.act (g i) (z.atStar b (fun j => (g i)⁻¹ * t j) x) - z.atStar b t x := by
  have := z.sep
  have eq := coordinate_difference (U.blocks (b+1)) (finProdFinEquiv (Fin.last (b+1),i))
    p z.ideal (z.atStar b t) ((z.act (g i)).comp (z.atStar b (fun j => (g i)⁻¹ * t j)))
    z.prime (by rw [z.atStar_C]; exact z.parameter)
    (fun s hs => by rw [z.atStar_C]; exact z.regular s hs)
    (fun s => by rw [RingHom.comp_apply, z.atStar_C, z.atStar_C, z.fixed])
    (fun l => by rw [RingHom.comp_apply, z.atStar_C]; exact z.translate_X b i t l) x
  rw [z.atStar_C, z.atStar_X] at eq
  exact eq

end Coordinates
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
