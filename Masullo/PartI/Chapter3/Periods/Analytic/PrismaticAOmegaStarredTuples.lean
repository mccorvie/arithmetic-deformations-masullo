module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCoefficients

/-!
# Tuple evaluations and the two edge formulas

Paper: Complete, I.1.7.1.1, p. 47, and I.3.5.3.1, p. 102.
Work pointwise in the continuous resolution. The action on an evaluation
translates all ordinary vertices by the inverse group element.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open CategoryTheory TopRep PeriodChart Masullo.ADII Masullo.ADII.ToricPresentation
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "π" => ComplexShape.up ℕ
attribute [local instance] affineTensorSigns

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} (g : Fin r → G) (X : TopRep.{0} k G) (s : S →+* k)
  {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

local notation "W" b:max => TopRep.V (resolutionX X (b+1))

open SimplexCategory
local notation "A" b:max => (U.starred.obj ⦋b⦌)

/-- Pointwise evaluation. The value already includes its exterior weight. -/
structure Tuples where
  val (b a : ℕ) (I : Fin a ↪o Fin r) (t : Fin (b+1) → G) : A b →ₛₗ[s] X.V
  cont (b a : ℕ) (I : Fin a ↪o Fin r) (x : A b) : Continuous (fun t => val b a I t x)
  delete (b a : ℕ) (I : Fin a ↪o Fin r) (x : A b) (t : Fin (b+2) → G) (i : Fin (b+2)) :
    val (b+1) a I t (U.starred.map (δ i) x) = val b a I (t ∘ i.succAbove) x
  translate (b a : ℕ) (I : Fin (a+1) ↪o Fin r) (j : Fin (a+1)) (x : A b) (t : Fin (b+1) → G) :
    val b (a+1) I t (U.starPartial b (I j) x) =
      X.ρ (g (I j)) (val b a (j.succAboveOrderEmb.trans I) (fun i => (g (I j))⁻¹ * t i) x) -
        val b a (j.succAboveOrderEmb.trans I) t x

namespace Tuples

variable {g X s U} (z : Tuples g X s U)

/-- The tuple function as a coinduced resolution element. -/
def curry (b a : ℕ) (I : Fin a ↪o Fin r) : A b →ₛₗ[s] W b where
  toFun x := resolutionCurry X (b+1) ⟨fun t => z.val b a I t x, z.cont b a I x⟩
  map_add' x y := by
    apply resolutionEval_injective
    rw [map_add, resolutionEval_resolutionCurry, resolutionEval_resolutionCurry,
      resolutionEval_resolutionCurry]
    funext t
    exact map_add (z.val b a I t) x y
  map_smul' c x := by
    apply resolutionEval_injective
    rw [map_smul, resolutionEval_resolutionCurry, resolutionEval_resolutionCurry]
    funext t
    exact LinearMap.map_smulₛₗ (z.val b a I t) c x

theorem curry_eval (b a : ℕ) (I : Fin a ↪o Fin r) (x : A b) (t : Fin (b+1) → G) :
    resolutionEval X (b+1) (z.curry b a I x) t = z.val b a I t x :=
  congrFun (resolutionEval_resolutionCurry X (b+1) ⟨_, z.cont b a I x⟩) t

/-- The homogeneous coefficient identities follow from deletion and translation. -/
def coefficients : Coefficients g X s U where
  coeff := z.curry
  face b a I x := by
    apply resolutionEval_injective
    funext t
    rw [z.curry_eval, resolutionEval_d_apply]
    simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [z.curry_eval]
    exact congrArg (((-1 : ℤ) ^ i.val) • ·) (z.delete b a I x t i)
  star b a I j x := by
    apply resolutionEval_injective
    funext t
    change _ = resolutionEval X (b+1)
      ((resolutionX X (b+1)).ρ (g (I j)) (z.curry b a (j.succAboveOrderEmb.trans I) x) -
        z.curry b a (j.succAboveOrderEmb.trans I) x) t
    erw [map_sub, Pi.sub_apply, resolutionEval_ρ_apply, z.curry_eval, z.curry_eval,
      z.curry_eval]
    exact z.translate b a I j x t

theorem total_iota (h : Continuous fun u : G × X.V => X.ρ u.1 u.2)
    (b : ℕ) (x : normalizedCoeff U.cech b) (f : C(Fin b → G, X.V))
    (hf : ∀ (I : Fin 0 ↪o Fin r) (t : Fin (b+1) → G),
      z.val b 0 I t (U.blockMap Fin.castSucc x.val) =
        X.ρ (t 0) (f fun i => (t i.castSucc)⁻¹ * t i.succ)) :
    (U.iota ≫ z.coefficients.evaluation.total).f b x =
      ((continuousKoszulMap g X h).f b).hom f := by
  apply Evaluation.total_iota
  intro I
  apply resolutionEval_injective
  funext t
  erw [resolutionEval_homogenization, Coefficients.evaluation_value]
  exact (z.curry_eval b 0 I _ t).trans (hf I t)

theorem total_eta (a : ℕ) (x : U.K.X a) (I : Fin a ↪o Fin r) :
    (U.eta ≫ z.coefficients.evaluation.total).f a x I =
      z.val 0 a I 1 (U.includeStar (x I)) := by
  erw [Evaluation.total_eta, Coefficients.evaluation_value]
  have h := z.curry_eval 0 a I (U.includeStar (x I)) 1
  rw [resolutionEval_succ_apply, resolutionEval_zero_apply] at h
  exact h

/-- The homogeneous coefficient of a tuple retains its prescribed values. -/
theorem coefficients_eval (b a : ℕ) (I : Fin a ↪o Fin r) (x : A b) (t : Fin (b+1) → G) :
    resolutionEval X (b+1) (z.coefficients.coeff b a I x) t = z.val b a I t x :=
  z.curry_eval b a I x t

end Tuples
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
