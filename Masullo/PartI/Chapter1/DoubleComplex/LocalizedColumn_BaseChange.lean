module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Precision
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Scalar extension of the uncompleted Newton basis. -/

public section
noncomputable section
namespace Masullo.ADII.ToricPresentation.LocalizedColumn

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

section

variable {R H T A X : Type} [CommRing R] [CommRing H] [CommRing T]
  [CommRing A] [CommRing X] [Algebra R T] [Algebra R A] [Algebra R X]

private theorem baseChange_bijective (c : R) (hc : algebraMap R T c = 0) (f : A →ₐ[R] X)
    (hf : Function.Bijective (Ideal.quotientMap (Ideal.span {f (algebraMap R A c)}) f.toRingHom
      (show Ideal.span {algebraMap R A c} ≤ _ from
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))))) :
    Function.Bijective (f.toLinearMap.baseChange T) := by
  let h := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _)) :
    Ideal.span {algebraMap R A c} ≤ (Ideal.span {f (algebraMap R A c)}).comap f)
  have hg := Hab.PowerDescent.tensor_bijective T R c hc f h hf
  have hmap : (Algebra.TensorProduct.map (AlgHom.id R R) f).toLinearMap =
      f.toLinearMap.baseChange R := TensorProduct.AlgebraTensorModule.ext (fun _ _ => rfl)
  rw [hmap, LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearMap.coe_comp] at hg
  exact (Function.Bijective.of_comp_iff _ (cancelBaseChange R R T T A).bijective).mp
    ((Function.Bijective.of_comp_iff' (cancelBaseChange R R T T X).symm.bijective _).mp hg)

variable [Algebra R H] [Algebra H T] [Algebra H X] [IsScalarTower R H T] [IsScalarTower R H X]

private theorem scalarBalance (c : R) (hc : algebraMap R T c = 0)
    (h : ∀ b : H, ∃ a u, b = algebraMap R H a + algebraMap R H c * u) :
    TensorProduct.CompatibleSMul R H T X := by
  have hz (x : T) : c • x = 0 := by rw [Algebra.smul_def, hc, zero_mul]
  constructor
  intro b x y
  obtain ⟨a, u, rfl⟩ := h b
  simp only [add_smul, mul_smul, algebraMap_smul, hz, add_zero, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul, TensorProduct.zero_tmul]

/-- A coefficient map inducing an isomorphism modulo a scalar killed at the base point
also induces a linear isomorphism after base change. The balancing condition permits
the target to be tensored over the completed base ring. -/
theorem completionEquiv (c : R) (hc : algebraMap R T c = 0) (f : A →ₐ[R] X)
    (hf : Function.Bijective (Ideal.quotientMap (Ideal.span {f (algebraMap R A c)}) f.toRingHom
      (show Ideal.span {algebraMap R A c} ≤ _ from
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _)))))
    (h : ∀ b : H, ∃ a u, b = algebraMap R H a + algebraMap R H c * u) :
    ∃ E : T ⊗[R] A ≃ₗ[T] T ⊗[H] X, ∀ t a, E (t ⊗ₜ[R] a) = t ⊗ₜ[H] f a := by
  let := scalarBalance (X := X) c hc h
  let E := (LinearEquiv.ofBijective (f.toLinearMap.baseChange T)
    (baseChange_bijective c hc f hf)).trans (TensorProduct.equivOfCompatibleSMul H R T T X)
  exact ⟨E, fun _ _ => rfl⟩

end

section

variable {R T A A' M N ι : Type} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]

/-- A finitely supported expansion before base change transports along coefficient
comparison isomorphisms, provided the maps on pure tensors are compatible. -/
theorem transportBasis (E : (ι →₀ A) ≃ₗ[R] A')
    (Eold : T ⊗[R] A ≃ₗ[T] M) (Enew : T ⊗[R] A' ≃ₗ[T] N)
    (v : ι → M →ₗ[T] N)
    (h : ∀ i t a, Enew (t ⊗ₜ[R] E (Finsupp.single i a)) =
      v i (Eold (t ⊗ₜ[R] a))) :
    ∃ E' : (ι →₀ M) ≃ₗ[T] N, ∀ i x, E' (Finsupp.single i x) = v i x := by
  classical
  let : Module R N := Module.compHom N (algebraMap R T)
  let : IsScalarTower R T N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let E' := (Finsupp.mapRange.linearEquiv Eold.symm).trans
    ((TensorProduct.finsuppRight R T T A ι).symm.trans
      ((E.baseChange R T (ι →₀ A) A').trans Enew))
  refine ⟨E', fun i x => ?_⟩
  obtain ⟨y, rfl⟩ := Eold.surjective x
  have hlin : E'.toLinearMap.comp ((Finsupp.lsingle i).comp Eold.toLinearMap) =
      (v i).comp Eold.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t a
    change E' (Finsupp.single i (Eold (t ⊗ₜ[R] a))) = v i (Eold (t ⊗ₜ[R] a))
    have hs : Finsupp.mapRange.linearEquiv Eold.symm (Finsupp.single i (Eold (t ⊗ₜ[R] a))) =
        Finsupp.single i (t ⊗ₜ[R] a) := by
      change Finsupp.mapRange Eold.symm Eold.symm.map_zero _ = _
      rw [Finsupp.mapRange_single, Eold.symm_apply_apply]
    dsimp only [E', LinearEquiv.trans_apply]
    rw [hs, TensorProduct.finsuppRight_symm_apply_single, LinearEquiv.baseChange_tmul]
    exact h i t a
  exact LinearMap.congr_fun hlin y

end

end Masullo.ADII.ToricPresentation.LocalizedColumn
