module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionDescent_Criterion
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Derived reduction in the module universe of prismatic tests

Paper: Complete Theorem II.3.8.2.1, p. 208. The unit into an ordinary principal quotient presents the derived quotient on flat terms.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits DerivedCategory
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open DerivedCriterion ProjectionDescent
attribute [local instance] HasDerivedCategory.standard DerivedCriterion.extend_additive

universe u

variable {A : Type u} [CommRing A] (H : Ideal A)

local notation "q₀" => Ideal.Quotient.mk H

private def reduceUnit (T : CochainComplex (ModuleCat.{u + 1} A) ℤ) :
    T ⟶ (rc q₀).obj ((bc q₀).obj T) :=
  ((ModuleCat.extendRestrictScalarsAdj.{u + 1,u,u} q₀).mapHomologicalComplex
    (ComplexShape.up ℤ)).unit.app T

private theorem unit_exact (M : ModuleCat.{u + 1} A) (s : A) (hs : H = Ideal.span {s}) :
    let a := (ModuleCat.extendRestrictScalarsAdj.{u + 1,u,u} q₀).unit.app M
    Function.Exact (fun x : M => s • x) a.hom ∧ Function.Surjective a.hom := by
  let e := TensorProduct.quotTensorEquivQuotSMul M H
  let a := (ModuleCat.extendRestrictScalarsAdj.{u + 1,u,u} q₀).unit.app M
  have he (x : M) : e (a x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul H x
  constructor
  · intro x
    refine (show _ ↔ e (a x) = 0 from e.map_eq_zero_iff.symm).trans ?_
    rw [he, Submodule.Quotient.mk_eq_zero, hs,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · intro y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

/-- A complex with flat terms can be reduced degreewise along a principal regular
quotient, including the case where the ideal is zero. -/
theorem largeReduction (hH : H = ⊥ ∨ ∃ s : A, IsRegular s ∧ H = Ideal.span {s})
    (T : CochainComplex (ModuleCat.{u + 1} A) ℤ) (hT : ∀ i, Module.Flat A (T.X i)) :
    Nonempty ((totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.obj (Q.obj T) ≅
      Q.obj ((bc q₀).obj T)) := by
  have hi : IsIso (derivedTranspose q₀ (reduceUnit H T)) := by
    rcases hH with hb | ⟨s, hr, hs⟩
    · apply (derivedTranspose_isIso_iff_of_bot q₀ Ideal.Quotient.mk_surjective
        (Ideal.mk_ker.trans hb) _).mpr
      have (i : ℤ) : IsIso ((reduceUnit H T).f i) := by
        have h := unit_exact H (T.X i) 0 (hb.trans Ideal.span_singleton_zero.symm)
        apply (ConcreteCategory.isIso_iff_bijective _).mpr
        refine ⟨(injective_iff_map_eq_zero ((reduceUnit H T).f i).hom).mpr fun x hx => ?_, h.2⟩
        obtain ⟨y, hy⟩ := (h.1 x).mp hx
        exact hy.symm.trans (zero_smul _ y)
      have : IsIso (reduceUnit H T) := HomologicalComplex.Hom.isIso_of_components _
      infer_instance
    · have h (i : ℤ) := unit_exact H (T.X i) s hs
      have hw : (s • 𝟙 T) ≫ reduceUnit H T = 0 := by
        ext i x
        exact ((h i).1 _).mpr ⟨x, rfl⟩
      apply (derivedTranspose_isIso_iff q₀ Ideal.Quotient.mk_surjective s hr
        (Ideal.mk_ker.trans hs) (reduceUnit H T) hw).mpr
      apply coneDesc_exact _ _ hw
      refine HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i => ?_)
      have := hT i
      have inj : IsSMulRegular (T.X i) s :=
        Module.Flat.isSMulRegular_of_nonZeroDivisors hr.mem_nonZeroDivisors
      exact ModuleCat.shortComplex_shortExact _ (h i).1 inj (h i).2
  exact ⟨asIso (derivedTranspose q₀ (reduceUnit H T))⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
