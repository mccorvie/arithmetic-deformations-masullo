module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredTuples

/-!
# Weights for starred evaluation

Paper: Complete, I.1.7.1.1, p. 47, and I.3.5.3.1, p. 102.
Multiplication by the product of the weights on a wedge converts a single
difference identity into translation on every exterior symbol.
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


open SimplexCategory
local notation "A" b:max => (U.starred.obj ⦋b⦌)

variable (M : Type) [CommRing M] [Algebra k M] [TopologicalSpace M] [IsTopologicalRing M]

/-- Evaluation on ordinary coefficients in a topological ring with
a commuting scalar action. The reference vertex is kept fixed. -/
structure Weighted where
  e : M ≃ₗ[k] X.V
  cont_e : Continuous e
  γ : Fin r → M →+* M
  action (i : Fin r) (x : M) : X.ρ (g i) (e x) = e (γ i x)
  w : Fin r → M
  fixed (i j : Fin r) (h : j ≠ i) : γ i (w j) = w j
  ev (b : ℕ) (t : Fin (b+1) → G) : A b →ₛₗ[s] M
  cont (b : ℕ) (x : A b) : Continuous (fun t => ev b t x)
  delete (b : ℕ) (x : A b) (t : Fin (b+2) → G) (i : Fin (b+2)) :
    ev (b+1) t (U.starred.map (δ i) x) = ev b (t ∘ i.succAbove) x
  translate (b : ℕ) (i : Fin r) (x : A b) (t : Fin (b+1) → G) :
    w i * ev b t (U.starPartial b i x) =
      γ i (ev b (fun j => (g i)⁻¹ * t j) x) - ev b t x

namespace Weighted

variable {g X s U M} (z : Weighted g X s U M)

/-- Product of the elementary weights on the given exterior basis element. -/
@[expose] def weight {a : ℕ} (I : Fin a ↪o Fin r) : M := ∏ j, z.w (I j)

theorem weight_step {a : ℕ} (I : Fin (a+1) ↪o Fin r) (j : Fin (a+1)) :
    z.weight I = z.weight (j.succAboveOrderEmb.trans I) * z.w (I j) := by
  rw [mul_comm]
  exact Fin.prod_univ_succAbove (fun l => z.w (I l)) j

theorem weight_fixed {a : ℕ} (I : Fin (a+1) ↪o Fin r) (j : Fin (a+1)) :
    z.γ (I j) (z.weight (j.succAboveOrderEmb.trans I)) =
      z.weight (j.succAboveOrderEmb.trans I) := by
  rw [weight, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  exact z.fixed _ _ (I.injective.ne (Fin.succAbove_ne j l))

/-- Ring-valued evaluation including the exterior weights. -/
def tuples : Tuples g X s U where
  val b _ I t := {
    toFun x := z.e (z.weight I * z.ev b t x)
    map_add' := by intros; rw [map_add, mul_add, map_add]
    map_smul' := by intros; rw [LinearMap.map_smulₛₗ, mul_smul_comm, map_smul]
  }
  cont b _ I x := z.cont_e.comp (continuous_const.mul (z.cont b x))
  delete b _ I x t i := congrArg (fun y => z.e (z.weight I * y)) (z.delete b x t i)
  translate b a I j x t := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [z.action, map_mul (z.γ (I j)), z.weight_fixed I j, ← map_sub z.e, ← mul_sub, ← z.translate,
      z.weight_step I j, mul_assoc]

theorem tuples_val {a : ℕ} (b : ℕ) (I : Fin a ↪o Fin r) (t : Fin (b+1) → G) (x : A b) :
    z.tuples.val b a I t x = z.e (z.weight I * z.ev b t x) := by rfl

theorem total_iota (h : Continuous fun u : G × X.V => X.ρ u.1 u.2)
    (b : ℕ) (x : normalizedCoeff U.cech b) (f : C(Fin b → G, X.V))
    (hf : ∀ t : Fin (b+1) → G, z.e (z.ev b t (U.blockMap Fin.castSucc x.val)) =
        X.ρ (t 0) (f fun i => (t i.castSucc)⁻¹ * t i.succ)) :
    (U.iota ≫ z.tuples.coefficients.evaluation.total).f b x =
      ((continuousKoszulMap g X h).f b).hom f := by
  apply Tuples.total_iota
  intro I t
  have hI : z.weight I = 1 := Finset.prod_of_isEmpty _
  erw [z.tuples_val, hI, one_mul, hf]

theorem total_eta (a : ℕ) (x : U.K.X a) (I : Fin a ↪o Fin r) :
    (U.eta ≫ z.tuples.coefficients.evaluation.total).f a x I =
      z.e (z.weight I * z.ev 0 1 (U.includeStar (x I))) := by
  erw [Tuples.total_eta, z.tuples_val]

end Weighted
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
