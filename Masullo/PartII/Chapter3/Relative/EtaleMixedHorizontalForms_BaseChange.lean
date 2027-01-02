module

public import StacksFrontier.AlgebraicGeometry.Crystalline.ModuleDifferentials.Functoriality
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerRelations
import StacksFrontier.RingTheory.DeRham.Basic
import Mathlib.RingTheory.Etale.Kaehler

/-! # Base change for the horizontal terms of the mixed crystalline comparison

An affine open immersion need not be a single principal localization. Formal
étaleness gives the required base change on Kähler differentials. The PD ideal
is extended, so the relations on the images of its elements suffice.
-/

public section
noncomputable section

namespace Masullo.AffineCris.HorizontalForms

open Crystalline
open scoped KaehlerDifferential

section

variable {R T M N : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module T N] [Module R N] [IsScalarTower R T N]

private theorem quotientBaseChange {f : M →ₗ[R] N} (hf : IsBaseChange T f)
    (P : Submodule R M) (Q : Submodule T N) (hQ : Q ≤ Submodule.span T (f '' (P : Set M)))
    (g : (M ⧸ P) →ₗ[R] (N ⧸ Q)) (hg : ∀ x, g (P.mkQ x) = Q.mkQ (f x)) :
    IsBaseChange T g := by
  refine IsBaseChange.of_lift_unique _ fun L _ _ _ _ a ↦ ?_
  let : AddCommGroup L := Module.addCommMonoidToAddCommGroup T
  let b := hf.lift (a.comp P.mkQ)
  have hb : Q ≤ LinearMap.ker b := by
    refine hQ.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    change b (f x) = 0
    rw [show b (f x) = a (P.mkQ x) from hf.lift_eq _ _,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hx, map_zero]
  let c := Q.liftQ b hb
  refine ⟨c, LinearMap.ext fun x ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    change c (g (P.mkQ x)) = _
    rw [hg]
    exact hf.lift_eq _ _
  · have he : d.comp Q.mkQ = b := by
      apply hf.algHom_ext
      intro x
      change d (Q.mkQ (f x)) = b (f x)
      rw [← hg]
      exact (DFunLike.congr_fun hd (P.mkQ x)).trans (hf.lift_eq (a.comp P.mkQ) x).symm
    apply LinearMap.ext
    intro y
    obtain ⟨y, rfl⟩ := Q.mkQ_surjective y
    exact DFunLike.congr_fun he y

private def linearOverBase (g : M →ₛₗ[algebraMap R T] N) : M →ₗ[R] N where
  toFun := g
  map_add' := map_add g
  map_smul' r m := (g.map_smulₛₗ r m).trans (IsScalarTower.algebraMap_smul T r (g m))

end

section

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    {I : Ideal B} {J : Ideal C} (δ : DividedPowers I) (ε : DividedPowers J)

private theorem relations_le (hIJ : I.map (algebraMap B C) = J)
    (hf : δ.IsDPMorphism ε (algebraMap B C)) :
    dividedPowerDifferentialRelations (A := A) ε ≤ Submodule.span C
      (KaehlerDifferential.map A A B C '' (dividedPowerDifferentialRelations (A := A) δ : Set Ω[B⁄A])) := by
  let φ := KaehlerDifferential.map A A B C
  let D := (KaehlerDifferential.D A C).toLinearMap.toAddMonoidHom
  have hin (x : I) : algebraMap B C x ∈ J := hf.ideal_comp (Ideal.mem_map_of_mem _ x.property)
  have hφ (x : I) (n : ℕ) : φ (dividedPowerDifferentialRelation (A := A) δ x n) =
      dpRelation ε D (algebraMap B C x) n := by
    simp only [φ, dividedPowerDifferentialRelation, dpRelation, map_sub, map_smul,
      KaehlerDifferential.map_D]
    change _ - _ = KaehlerDifferential.D A C (ε.dpow (n+1) (algebraMap B C x)) -
      ε.dpow n (algebraMap B C x) • KaehlerDifferential.D A C (algebraMap B C x)
    rw [hf.dpow_comp _ x.property, hf.dpow_comp _ x.property, IsScalarTower.algebraMap_smul]
  let V := Submodule.span C (φ '' (dividedPowerDifferentialRelations (A := A) δ : Set Ω[B⁄A]))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,n⟩,rfl⟩
  let E := algebraMap B C '' (I : Set B)
  have hE : E ⊆ J := by
    rintro _ ⟨b,hb,rfl⟩
    exact hin ⟨b,hb⟩
  have hgen : ∀ b ∈ E, ∀ n, dpRelation ε D b n ∈ V := by
    rintro _ ⟨b,hb,rfl⟩ n
    rw [← hφ ⟨b,hb⟩ n]
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨(⟨b,hb⟩,n), rfl⟩, rfl⟩
  have hx : x.val ∈ Submodule.span C E := hIJ.symm ▸ x.property
  exact dpRelation_mem_of_mem_span (D := D) (KaehlerDifferential.D A C).leibniz V hE hgen hx n

private theorem omegaBaseChange [Algebra.FormallyEtale B C]
    (hIJ : I.map (algebraMap B C) = J) (hf : δ.IsDPMorphism ε (algebraMap B C))
    (g : dividedPowerDifferentials (A := A) δ →ₗ[B] dividedPowerDifferentials (A := A) ε)
    (hg : ∀ b, g (dividedPowerDifferential (A := A) δ b) =
      dividedPowerDifferential (A := A) ε (algebraMap B C b)) :
    IsBaseChange C g := by
  refine quotientBaseChange (KaehlerDifferential.isBaseChange_of_formallyEtale A B C)
    _ _ (relations_le δ ε hIJ hf) g ?_
  intro x
  have hx : x ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [KaehlerDifferential.map_D]
    exact hg b
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, map_smul, hx, ← IsScalarTower.algebraMap_smul C,
      ← IsScalarTower.algebraMap_smul C (M := Ω[C⁄A]), map_smul]

end

/-- Paper: GB Corollary 5.2.2, p. 30. Along a formally étale PD map with
extended ideal, pullback of PD forms in every degree gives scalar extension. -/
theorem formsBaseChange {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {I : Ideal B} {J : Ideal C}
    (δ : DividedPowers I) (ε : DividedPowers J) (f : B →ₐ[A] C)
    (hf : δ.IsDPMorphism ε f.toRingHom) (hIJ : I.map f.toRingHom = J)
    (het : letI := f.toRingHom.toAlgebra; Algebra.FormallyEtale B C) (μ : ℕ) :
    letI := f.toRingHom.toAlgebra
    ∃ e : TensorProduct B C (dividedPowerDifferentialForms (A := A) δ μ) ≃ₗ[C]
        dividedPowerDifferentialForms (A := A) ε μ,
      ∀ x, e (TensorProduct.tmul B 1 x) = mapDifferentialFormsOfDPMorphism I δ ε f hf μ x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.FormallyEtale B C := het
  let w := linearOverBase (R := B) (T := C) (mapDifferentialsOfDPMorphismₛₗ I δ ε f hf)
  have hw := omegaBaseChange (A := A) δ ε hIJ hf w (mapDifferentialsOfDPMorphism_d I δ ε f hf)
  let ω := linearOverBase (R := B) (T := C) (mapDifferentialFormsOfDPMorphism I δ ε f hf μ)
  have hb := DeRhamBaseChange.isBaseChange_exteriorPower hw ω
    (mapDifferentialFormsOfDPMorphism_ιMulti I δ ε f hf μ)
  exact ⟨hb.equiv, fun m ↦ (hb.equiv_tmul 1 m).trans (one_smul _ _)⟩

end Masullo.AffineCris.HorizontalForms
