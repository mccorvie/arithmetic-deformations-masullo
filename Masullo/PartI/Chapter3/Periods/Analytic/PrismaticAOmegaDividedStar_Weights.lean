module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedStar_Summands
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedStar_Normalized
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedStar_Resolution
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCoordinateTotal

/-!
# Both factors on a summand of the starred total

Paper: Complete I.3.5.3.1, pp. 102–103. The weight contributes one factor per exterior generator and normalization contributes one per ordinary edge. Together they supply the total cochain degree.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII Masullo.ADII.Affine ToricPresentation MvPolynomial

open CategoryTheory TopRep PeriodChart
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "π" => ComplexShape.up ℕ
attribute [local instance] affineTensorSigns

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} {g : Fin r → G} {X : TopRep.{0} k G} {s : S →+* k}
  {R : Type} [CommRing R] [Algebra S R] {U : ToricPresentation r R}
  {p : Nat.Primes} {M : Type} [CommRing M] [Algebra k M]
  [TopologicalSpace M] [IsTopologicalRing M]

namespace Coordinates.Realization

variable {z : Coordinates p U g M} (D : Realization X s z)

theorem weighted_power {a : ℕ} (I : Fin a ↪o Fin r) :
    z.sc h ^ a ∣ ∏ j, z.sc h * z.u (I j) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact dvd_mul_right _ _

theorem weighted_factor (hr : IsLeftRegular (z.sc h)) (b a : ℕ) (x : (U.column b).X a)
    (I : Fin a ↪o Fin r) :
    D.weighted.tuples.coefficients.evaluation.value b a x I ∈
      divisibleTuples g X (s h ^ (b+a)) (b+1) := by
  rw [mem_divisibleTuples]
  intro t ht
  have hd : z.sc h ^ (b+a) ∣ (∏ j, z.sc h * z.u (I j)) * z.atStar b t (x I).val := by
    rw [Nat.add_comm, pow_add]
    exact mul_dvd_mul (weighted_power (z := z) I) (z.normalized_star_power hr (x I) t ht)
  obtain ⟨y, hy⟩ := hd
  refine ⟨D.e y, ?_⟩
  rw [D.weighted_evaluation, hy, ← map_smul, Algebra.smul_def, map_pow, D.scalar]

/-- Evaluation in total degree m is a multiple of the m-th power on every summand. -/
theorem resolution_power (hr : IsLeftRegular (z.sc h)) (b a m : ℕ) (hm : b+a = m)
    (x : (U.column b).X a) :
    ∃ y : (Fin m ↪o Fin r) → X.V,
      resolutionStep g X b a m hm (D.weighted.tuples.coefficients.evaluation.value b a x) =
        s h ^ m • y := by
  subst m
  have hJ := resolutionStep_divisible g X (s h ^ (b+a)) b a (b+a) rfl _
    (D.weighted_factor hr b a x)
  exact ⟨fun J => (hJ J).choose, funext fun J => (hJ J).choose_spec⟩

/-- Total comparison before period change, in integral coefficients. -/
theorem total_power (hr : IsLeftRegular (z.sc h)) (m : ℕ) (x : U.affineTotal.X m) :
    ∃ y : (Fin m ↪o Fin r) → X.V, D.weighted.tuples.coefficients.evaluation.total.f m x =
      s h ^ m • y := by
  let T := (ModuleCat.restrictScalars s).obj
    ((koszul (generatorDiff g X) (generatorDiff_commute g X)).X m)
  let f : U.affineTotal.X m ⟶ T := D.weighted.tuples.coefficients.evaluation.total.f m
  have he : ∀ y : T, h ^ m • y =
      (s h ^ m • (show (Fin m ↪o Fin r) → X.V from y) : (Fin m ↪o Fin r) → X.V) := by
    intro y
    rw [← map_pow]
    rfl
  obtain ⟨y,hy⟩ := total_divisible U f (h ^ m) (fun b a hm u => by
    obtain ⟨v,hv⟩ := D.resolution_power hr b a m hm u
    refine ⟨v, ?_⟩
    exact (Evaluation.total_ι _ b a m hm u).trans (hv.trans (he v).symm)) x
  exact ⟨y,hy.trans (he y)⟩

end Coordinates.Realization
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
