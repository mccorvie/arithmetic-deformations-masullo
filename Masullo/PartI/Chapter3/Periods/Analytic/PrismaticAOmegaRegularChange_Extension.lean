module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Labels

/-!
# Extending a regular presentation with prescribed reductions

Paper: Complete I.3.5.3.1–2, pp. 102–104. Lift a family of coordinates along a quotient, keeping the chosen lifts of the old generators exactly, and retain a regular equation list.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open scoped Classical

local notation "S" => Polynomial ℤ

private theorem extend_values {A B I J : Type} (p : A → B) (hp : Function.Surjective p)
    (g : I → J) (hg : Function.Injective g) (u : I → A) (v : J → B)
    (h : ∀ i, p (u i) = v (g i)) :
    ∃ z : J → A, (∀ j, p (z j) = v j) ∧ ∀ i, z (g i) = u i := by
  let z (j : J) := if e : ∃ i, g i = j then u e.choose else (hp (v j)).choose
  refine ⟨z, fun j => ?_, fun i => ?_⟩
  · unfold z
    split
    · rename_i e
      rw [h, e.choose_spec]
    · exact (hp (v j)).choose_spec
  · have e : ∃ k, g k = g i := ⟨i, rfl⟩
    unfold z
    rw [dif_pos e, hg e.choose_spec]

open MvPolynomial
variable {R : Type} [CommRing R] [Algebra S R] {e k : ℕ} {V : ToricPresentation e R}

theorem extend_regular_presentation (q : Equations V) {B : Type} (p : R → B)
    (hp : Function.Surjective p) (g : Fin e → Fin k) (hg : Function.Injective g)
    (v : Fin k → B) (h : ∀ i, p (V.ε (X i)) = v (g i)) :
    ∃ W : ToricPresentation k R, Nonempty (Equations W) ∧
      ∀ j, p (W.ε (X j)) = v j := by
  obtain ⟨z,hz,hold⟩ := extend_values p hp g hg (fun i => V.ε (X i)) v h
  let w : MvPolynomial (Fin k) S →ₐ[S] R := aeval z
  have hw (j : Fin k) : w (X j) = z j := aeval_X _ _
  have he : w.comp (MvPolynomial.rename g) = V.ε := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, rename_X, hw, hold]
  have onto : Function.Surjective w := by
    intro x
    obtain ⟨y,hy⟩ := V.onto x
    exact ⟨MvPolynomial.rename g y, (DFunLike.congr_fun he y).trans hy⟩
  obtain ⟨W,hW⟩ := ToricPresentation.exists_of_eval V.smooth w onto
  exact ⟨W, q.enlarge g hg (fun j => by rw [hW, hw, hold]), fun j => by rw [hW, hw, hz]⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
