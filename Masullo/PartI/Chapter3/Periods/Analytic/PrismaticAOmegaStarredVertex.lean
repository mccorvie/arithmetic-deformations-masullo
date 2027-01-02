module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCoordinates
import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Integral

/-!
# The specialization at the extra vertex

Paper: Complete, I.3.5.3.1, p. 102. The evaluation on the starred edge
is the unique map on the one-copy completed coefficient ring taking
the Taylor variables to their Teichmüller lifts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII MvPolynomial
local notation "S" => Polynomial ℤ
variable {p : Nat.Primes} {r : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation r R)

open Masullo.ADII.Scholze.QPowerCech

theorem star_generator (i : Fin r) :
    U.includeStar (U.polynomial (X i)) =
      (U.blocks 1).polynomial (X (finProdFinEquiv (1, i))) := by
  let f := fun i : Fin r => finProdFinEquiv ((1 : Fin (1+1)), i)
  let g := U.exists_rename (U.blocks 1) f U.starIndex_eval
  refine (localCompletedMap_polynomial U (U.blocks 1) g.choose (X i)).trans ?_
  exact congrArg (U.blocks 1).polynomial
    ((RingHom.congr_fun g.choose_spec _).trans (MvPolynomial.rename_X f i))

namespace Coordinates

variable {U} {G' : Type} [CommGroup G'] {g : Fin r → G'}
  {M : Type} [CommRing M] (z : Coordinates p U g M)

/-- Evaluation at the distinguished vertex of the starred presentation. -/
def vertex : U.coeff →+* M :=
  (z.val 1 1).comp U.includeStar.toRingHom

theorem vertex_apply (x : U.coeff) :
    z.vertex x = z.val 1 1 (U.includeStar x) := by rfl

theorem vertex_star (x : U.coeff) :
    z.vertex x = z.atStar 0 1 (U.includeStar x) := by
  have he : Fin.snoc (1 : Fin 1 → G') (1 : G') = (1 : Fin 2 → G') := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]; rfl
    · rw [Fin.snoc_castSucc]; rfl
  rw [atStar, he]
  exact z.vertex_apply x

theorem vertex_C (s : S) : z.vertex (U.polynomial (C s)) = z.sc s := by
  rw [vertex_apply, polynomial_C, AlgHom.commutes, ← polynomial_C]
  exact z.val_C 1 1 s

theorem vertex_X (i : Fin r) : z.vertex (U.polynomial (X i)) = z.u i := by
  rw [vertex_apply, star_generator]
  exact (z.val_X 1 1 1 i).trans (z.act_one _)

theorem vertex_unique (f : U.coeff →+* M)
    (hc : ∀ s, f (U.polynomial (C s)) = z.sc s)
    (hx : ∀ i, f (U.polynomial (X i)) = z.u i) :
    f = z.vertex := by
  have := z.sep
  apply coefficient_ext U p z.ideal _ _ z.prime
  · erw [hc]
    exact z.parameter
  · intro s hs
    erw [hc]
    exact z.regular s hs
  · exact fun s => (hc s).trans (z.vertex_C s).symm
  · exact fun i => (hx i).trans (z.vertex_X i).symm

end Coordinates
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
