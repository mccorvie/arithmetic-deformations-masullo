module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Reduction
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity

/-! The joint statement on the fixed relative model, including the
ordinary Gauss–Manin identification on the special fibre. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory AlgebraicGeometry RelativeTotal
open scoped TensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ)
local notation "M" => relCoh f (relativeComplex F) j
local notation "N" => relDeRhamCoh f j

/-- The components of the ordinary connection, as additive maps. -/
def gaussManin (i : Fin d) : N →+ N :=
  (ordinaryOperator F f j i).hom.toAddMonoidHom

/-- The specialization map on underlying additive groups. -/
def reduceH : M →+ N := (specializeGlobal F f j).hom.toAddMonoidHom

theorem gaussManin_apply (i : Fin d) (x : N) :
    gaussManin F f j i x = ordinaryOperator F f j i x := by rfl

theorem reduceH_apply (x : M) : reduceH F f j x = specializeGlobal F f j x := by rfl

theorem reduceH_linear (r : AdicCompletion (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h})
      (Polynomial ℤ ⊗[ℤ] R)) (x : M) :
    reduceH F f j (r • x) = constAug R r • reduceH F f j x :=
  ConcreteCategory.congr_hom (specializeGlobal_smul F f j r) x

theorem reduceH_D (i : Fin d) (x : M) :
    reduceH F f j ((globalConnection F f j).D i x) =
      gaussManin F f j i (reduceH F f j x) :=
  (global_boundary F f j i x).symm

variable [IsProper f]

theorem reduceH_surjective
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    Function.Surjective (reduceH F f j) := by
  intro y
  obtain ⟨x, hx⟩ := globalReduction_surjective F f j (proper_regular F f (j+1) hp) y
  exact ⟨x, (globalReduction_apply F f j x).symm.trans hx⟩

theorem gaussManin_comm
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    (i k : Fin d) (v : N) :
    gaussManin F f j i (gaussManin F f j k v) =
      gaussManin F f j k (gaussManin F f j i v) := by
  obtain ⟨x, rfl⟩ := reduceH_surjective F f j hp v
  rw [← reduceH_D, ← reduceH_D, ← reduceH_D, ← reduceH_D, (globalConnection F f j).comm]

theorem gaussManin_leibniz
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    (i : Fin d) (r : R) (v : N) :
    gaussManin F f j i (r • v) =
      constAug R (F.lift.partialOp i (constIncl R r)) • v + r • gaussManin F f j i v := by
  obtain ⟨x, rfl⟩ := reduceH_surjective F f j hp v
  have h : constAug R (F.lift.shift i (constIncl R r)) = r := by
    have hdiff := congrArg (constAug R) (F.lift.partial_difference i (constIncl R r))
    have ht : constAug R (algebraMap (Polynomial ℤ) _ h) = 0 := by
      apply RingHom.mem_ker.mp
      rw [Projectivity.ker_constAug R]
      exact Ideal.subset_span rfl
    rw [map_mul, map_mul, map_sub, ht, zero_mul, zero_mul, constAug_constIncl] at hdiff
    exact sub_eq_zero.mp hdiff.symm
  have hr := reduceH_linear F f j (constIncl R r) x
  rw [constAug_constIncl] at hr
  rw [← hr, ← reduceH_D, (globalConnection F f j).leibniz, map_add, reduceH_linear, reduceH_linear,
    h, reduceH_D]

/-- Paper: Complete Corollary I.3.5.5.2 and Proposition A.7.3.12, pp. 109, 581. One and the same strict
relative model, q-connection and reduction map give the ordinary
Gauss–Manin connection computed by the base-first connecting cocycle. -/
theorem relative_gauss_manin :
    IsRelativeComplexModel F (chainModel F) (relativeComplex F) ∧
    ProperProjective (relativeComplex F) ∧
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f]
      (j : ℤ), ∃ C : QConnection F (relCoh f (relativeComplex F) j),
      (∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) →
      let η := (ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app (relCoh f (relativeComplex F) j)
      ∃ e : (ModuleCat.extendScalars (constAug R)).obj (relCoh f (relativeComplex F) j) ≅
        relDeRhamCoh f j, (∀ x, e.hom (η x) = reduceH F f j x) ∧
        ∀ (i : Fin d) x, e.hom (η (C.D i x)) = gaussManin F f j i (e.hom (η x)) := by
  refine ⟨(chainModel_and_properProjective F).1, (chainModel_and_properProjective F).2,
    fun X f _ _ j => ⟨globalConnection F f j, fun hp => ?_⟩⟩
  obtain ⟨e, he, hD⟩ := proper_boundary F f j hp
  exact ⟨e, fun x => (he x).trans (globalReduction_apply F f j x), fun i x => (hD i x).symm⟩

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
