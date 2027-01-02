module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter2.UncompletedSite.Charts
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

/-!
# The projective line: properness and a rational point

Complete, Definition II.3.8.1.1 and Theorem II.3.8.1.2, pp. 206–207. The structure map
`projectiveLineMap T` of `Proj T[T₀, T₁]` is the polynomial model of projective space used in the
Stacks library (`projToSpecCoeff_eq_projectiveLineMap`). It is proper, and the standard chart
`D₊(T₀)` has the rational point `T₁/T₀ = 0` (`exists_projectiveLine_point`).
-/

public section
noncomputable section

namespace Masullo.ADIV.ProjectiveLineTate

open AlgebraicGeometry CategoryTheory
open Masullo.PartII.Chapter2 Masullo.ADIV.PrimeComparison
open Stacks.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- Paper: Complete, Definition II.3.8.1.1, p. 206. The structure map of the projective line is the
one of the polynomial model of projective space. -/
theorem projToSpecCoeff_eq_projectiveLineMap (T : Type u) [CommRing T] :
    projToSpecCoeff T 1 = projectiveLineMap T := by
  let gr := polyGrading T 1
  have he : (GradedRing.projZeroRingHom' gr).comp (algebraMap T (MvPolynomial (Fin (1 + 1)) T)) =
      algebraMap T (gr 0) := by
    ext t
    rw [RingHom.comp_apply, ← SetLike.GradeZero.coe_algebraMap gr t,
      GradedRing.projZeroRingHom'_apply_coe]
  rw [projToSpecCoeff, he]
  rfl

/-- Paper: Complete, Definition II.3.8.1.1, p. 206. The projective line is proper over its base. -/
theorem projectiveLine_isProper (T : Type u) [CommRing T] : IsProper (projectiveLineMap T) :=
  projToSpecCoeff_eq_projectiveLineMap T ▸
    Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff T 1

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The chart `D₊(T₀)` of the projective line
has a point over the base: its coordinate ring has an `A₀`-algebra map to `A₀`. -/
theorem exists_projectiveLine_point : ∃ (U : (AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin 2)
      (A ⧸ G.I))).AffineEtale) (r : U.left.unop →+* A ⧸ G.I),
    r.comp (chartScalars (projectiveLineMap (A ⧸ G.I)) U) = RingHom.id _ := by
  let ι := AlgebraicGeometry.Proj.awayι (polyGrading (A ⧸ G.I) 1) (MvPolynomial.X 0)
    (X_mem_one (A ⧸ G.I) 1 0) Nat.one_pos
  let U : (AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin 2) (A ⧸ G.I))).AffineEtale :=
    Scheme.AffineEtale.mk ι
  have hc : chartScalars (projectiveLineMap (A ⧸ G.I)) U = coeffToAway (A ⧸ G.I) 1 0 := by
    have h : Spec.map (CommRingCat.ofHom (chartScalars (projectiveLineMap (A ⧸ G.I)) U)) =
        Spec.map (CommRingCat.ofHom (coeffToAway (A ⧸ G.I) 1 0)) := by
      refine (chartScalars_map _ U).trans ?_
      change ι ≫ projectiveLineMap (A ⧸ G.I) = _
      rw [← projToSpecCoeff_eq_projectiveLineMap]
      exact Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff (A ⧸ G.I) 1 0
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let r : HomogeneousLocalization.Away (polyGrading (A ⧸ G.I) 1) (MvPolynomial.X 0) →+* A ⧸ G.I :=
    (MvPolynomial.eval₂Hom (RingHom.id _) 0).comp (chartRetract (A ⧸ G.I) 1 0)
  refine ⟨U, r, (congrArg r.comp hc).trans (RingHom.ext fun a => ?_)⟩
  change MvPolynomial.eval₂Hom (RingHom.id _) 0 (chartRetract (A ⧸ G.I) 1 0
    (coeffToAway (A ⧸ G.I) 1 0 a)) = a
  rw [← chartHom_C]
  refine (congrArg (MvPolynomial.eval₂Hom (RingHom.id _) 0)
    (RingHom.congr_fun (chartRetract_comp_chartHom (A ⧸ G.I) 1 0) _)).trans ?_
  exact MvPolynomial.eval₂Hom_C _ _ _

end Masullo.ADIV.ProjectiveLineTate
