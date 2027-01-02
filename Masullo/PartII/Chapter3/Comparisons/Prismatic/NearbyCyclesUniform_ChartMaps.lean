module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_FiniteEtale
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Maps to a finite étale chart over a fixed base
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]
variable {R U : Type u} [CommRing R] [CommRing U]
variable [Algebra A R] [Algebra V U] [Algebra R U] [Algebra A U]
variable [IsScalarTower A R U] [IsScalarTower A V U]
variable (p : ℕ)
variable [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U]


open TensorProduct Algebra.TensorProduct

/-- Maps over an arbitrary base to a finite étale chart descend uniquely
from the completed source. The bijection is induced by scalar extension. -/
theorem chart_maps (hA : HenselianPair A (Ideal.span {(p : A)}))
    (hV : HenselianPair V (Ideal.span {(p : V)})) (hv : IsRegular (p : V))
    (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a)
    (D B : Type u) [CommRing D] [CommRing B] [Algebra D R] [Algebra D U] [IsScalarTower D R U]
    [Algebra D B] [Module.Finite D B] [Algebra.Etale D B] :
    Function.Bijective (fun s : B →ₐ[D] R => ((Algebra.ofId R U).restrictScalars D).comp s) := by
  let h : (R ⊗[D] B →ₐ[R] R) → (R ⊗[D] B →ₐ[R] U) :=
    fun s => (Algebra.ofId R U).comp s
  have hh : Function.Bijective h := sections p hA hV hv hd hr (R ⊗[D] B)
  have he : (fun s : B →ₐ[D] R => ((Algebra.ofId R U).restrictScalars D).comp s) =
      (liftEquivRight D R B U).symm ∘ (h ∘ (liftEquivRight D R B R)) := by
    funext s
    ext b
    exact congrArg (algebraMap R U)
      (DFunLike.congr_fun ((liftEquivRight D R B R).symm_apply_apply s).symm b)
  rw [he]
  exact (liftEquivRight D R B U).symm.bijective.comp (hh.comp (liftEquivRight D R B R).bijective)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
