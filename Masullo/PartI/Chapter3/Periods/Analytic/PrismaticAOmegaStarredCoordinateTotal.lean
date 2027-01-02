module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCoordinates
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredWeights

/-!
# Total comparison from toric coordinate evaluations

Paper: Complete, I.1.7.1.1, p. 47, and I.3.5.3.1, p. 102.
Construct the two differentials from toric coordinates alone.
The ordinary edge uses inhomogeneous group cochains and the Jackson
edge is given by the original specialization times the exterior weight.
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


variable {p : Nat.Primes} {M : Type} [CommRing M] [Algebra k M]
  [TopologicalSpace M] [IsTopologicalRing M]

namespace Coordinates

variable {g U} (z : Coordinates p U g M)

/-- A topological realization of the coordinate values in the given
continuous representation. -/
structure Realization where
  e : M ≃ₗ[k] X.V
  cont_e : Continuous e
  act (v : G) (x : M) : X.ρ v (e x) = e (z.act v x)
  scalar (c : S) : z.sc c = algebraMap k M (s c)
  cont (b : ℕ) (x : (U.blocks b).coeff) : Continuous (fun t => z.val b t x)

namespace Realization

variable {z X s} (D : Realization X s z)

private def semilinear (B : CommAlgCat.{0} S) (f : B →+* M)
    (hs : ∀ c, f (algebraMap S B c) = algebraMap k M (s c)) : B →ₛₗ[s] M where
  toFun x := f x
  map_add' := map_add f
  map_smul' c x := by rw [Algebra.smul_def, map_mul, hs, Algebra.smul_def]

private theorem star_eq (b : ℕ) :
    U.starred.obj ⦋b⦌ = (U.blocks (b+1)).coeff := by rfl

private def forgetStar (b : ℕ) :
    (U.starred.obj ⦋b⦌) →ₐ[S] (U.blocks (b+1)).coeff := by
  rw [star_eq]
  exact AlgHom.id S _

private theorem forgetStar_apply (b : ℕ) (x : U.starred.obj ⦋b⦌) :
    forgetStar (U := U) b x = x := by rfl

private def raw (b : ℕ) (t : Fin (b+1) → G) : (U.blocks (b+1)).coeff →ₛₗ[s] M :=
  semilinear (s := s) (U.blocks (b+1)).coeff (z.atStar b t) (fun c => by
    rw [← polynomial_C, z.atStar_C, D.scalar])

/-- Semilinear specialization at a tuple with final vertex fixed. -/
def specialize (b : ℕ) (t : Fin (b+1) → G) : (U.starred.obj ⦋b⦌) →ₛₗ[s] M :=
  (D.raw b t).comp (forgetStar (U := U) b).toLinearMap

private theorem raw_apply (b : ℕ) (t : Fin (b+1) → G) (x : (U.blocks (b+1)).coeff) :
    D.raw b t x = z.atStar b t x := by rfl

private theorem specialize_eq (b : ℕ) (t : Fin (b+1) → G) (x : U.starred.obj ⦋b⦌) :
    D.specialize b t x = z.atStar b t (forgetStar b x) := by
  unfold specialize
  rw [LinearMap.comp_apply, D.raw_apply, AlgHom.toLinearMap_apply]

theorem specialize_apply (b : ℕ) (t : Fin (b+1) → G) (x : U.starred.obj ⦋b⦌) :
    D.specialize b t x = z.atStar b t x := by
  rw [D.specialize_eq, forgetStar_apply]

include D in
private theorem cont_star (b : ℕ) (x : (U.blocks (b+1)).coeff) :
    Continuous (fun t : Fin (b+1) → G => z.atStar b t x) := by
  refine (D.cont (b+1) x).comp (show Continuous (fun t : Fin (b+1) → G =>
    (Fin.snoc t 1 : Fin (b+2) → G)) from continuous_pi fun j => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
    exact continuous_const
  · simp only [Fin.snoc_castSucc]
    exact continuous_apply _

private theorem delete_star (b : ℕ) (x : U.starred.obj ⦋b⦌) (t : Fin (b+2) → G)
    (i : Fin (b+2)) :
    D.specialize (b+1) t (U.starred.map (SimplexCategory.δ i) x) =
      D.specialize b (t ∘ i.succAbove) x := by
  rw [D.specialize_eq, D.specialize_eq]
  have he (y : U.starred.obj ⦋b⦌) :
      forgetStar (b+1) (U.starred.map (SimplexCategory.δ i) y) =
      U.blockMap (keepStar (SimplexCategory.δ i).toOrderHom) (forgetStar b y) := by
    rw [forgetStar_apply, forgetStar_apply]
    rfl
  rw [he, z.atStar_block]
  rfl

private theorem translate (b : ℕ) (i : Fin r) (x : U.starred.obj ⦋b⦌) (t : Fin (b+1) → G) :
    z.sc h * z.u i * D.specialize b t (U.starPartial b i x) =
      z.act (g i) (D.specialize b (fun j => (g i)⁻¹ * t j) x) - D.specialize b t x := by
  rw [D.specialize_eq b (fun j => (g i)⁻¹ * t j) x, D.specialize_eq b t x]
  refine (congrArg (fun y => z.sc h * z.u i * y)
    (D.specialize_eq b t (U.starPartial b i x))).trans ?_
  have he (y : U.starred.obj ⦋b⦌) :
      forgetStar b (U.starPartial b i y) = U.starPartial b i (forgetStar b y) := by
    rw [forgetStar_apply]
    exact forgetStar_apply (U := U) b (U.starPartial b i y)
  rw [he]
  exact z.atStar_translate b i t (forgetStar b x)

/-- The full double-complex comparison specialized to toric coordinates. -/
def weighted : Weighted g X s U M where
  e := D.e
  cont_e := D.cont_e
  γ i := z.act (g i)
  action i x := D.act _ _
  w i := z.sc h * z.u i
  fixed i j hji := by rw [map_mul, z.fixed, z.action, ite_eq_right hji]
  ev b t := D.specialize b t
  cont b x := (D.cont_star b x).congr (fun t => (D.specialize_apply b t x).symm)
  delete := D.delete_star
  translate := D.translate

private theorem translate_tuple (b : ℕ) (t : Fin (b+1) → G) :
    (fun j => t 0 * Fin.partialProd (fun i : Fin b => (t i.castSucc)⁻¹ * t i.succ) j) = t := by
  funext j
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [Fin.partialProd_succ, ← mul_assoc, ih, mul_inv_cancel_left]

theorem total_iota (hX : Continuous fun v : G × X.V => X.ρ v.1 v.2)
    (b : ℕ) (x : normalizedCoeff U.cech b) (f : C(Fin b → G, X.V))
    (hf : ∀ t : Fin b → G, f t = D.e (z.val b (Fin.partialProd t) x.val)) :
    (U.iota ≫ D.weighted.tuples.coefficients.evaluation.total).f b x =
      ((continuousKoszulMap g X hX).f b).hom f := by
  apply Weighted.total_iota
  intro t
  change D.e (D.specialize b t (U.blockMap Fin.castSucc x.val)) = _
  refine (congrArg D.e (D.specialize_eq b t (U.blockMap Fin.castSucc x.val))).trans ?_
  rw [hf, D.act]
  apply congrArg D.e
  have he : forgetStar b (U.blockMap Fin.castSucc x.val) =
      U.blockMap Fin.castSucc x.val := forgetStar_apply (U := U) b _
  refine (congrArg (z.atStar b t) he).trans ((z.atStar_old b t x.val).trans ?_)
  have h := z.val_action (a := b)
    (Fin.partialProd (fun i : Fin b => (t i.castSucc)⁻¹ * t i.succ)) (t 0) x.val
  rw [translate_tuple] at h
  exact h.symm

theorem total_eta (a : ℕ) (x : U.K.X a) (I : Fin a ↪o Fin r) :
    (U.eta ≫ D.weighted.tuples.coefficients.evaluation.total).f a x I =
      D.e ((∏ j, z.sc h * z.u (I j)) * z.atStar 0 1 (U.includeStar (x I))) := by
  rw [Weighted.total_eta]
  exact congrArg (fun y => D.e (D.weighted.weight I * y)) (D.specialize_apply 0 1 _)

/-- Evaluation of a summand before the signed resolution contraction. -/
theorem weighted_evaluation (b a : ℕ) (x : (U.column b).X a) (I : Fin a ↪o Fin r)
    (t : Fin (b+1) → G) :
    resolutionEval X (b+1) (D.weighted.tuples.coefficients.evaluation.value b a x I) t =
      D.e ((∏ j, z.sc h * z.u (I j)) * z.atStar b t (x I).val) := by
  rw [Coefficients.evaluation_value, Tuples.coefficients_eval, Weighted.tuples_val]
  exact congrArg (fun y => D.e (D.weighted.weight I * y)) (D.specialize_apply b t (x I).val)

end Realization
end Coordinates
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
