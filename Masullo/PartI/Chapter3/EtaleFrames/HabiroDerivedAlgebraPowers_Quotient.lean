module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.CosimplicialCup
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import StacksFrontier.Homology.TorAmplitude.TermwiseTensorSingleIsoApp

/-!
# Reduction of a complex by a principal ideal

Paper: Complete I.3.2.1.4, p. 85. Compute the map to the ordinary
tensor product with a principal quotient in degree zero. The regularity
condition for derived reduction is separate.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.PrincipalTensor
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open CochainComplex.DerivedTensor StacksDraft.TorAmplitude DerivedCategory
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open scoped TensorProduct Pointwise
universe u
variable {R : Type u} [CommRing R]
local notation "upZ" => ComplexShape.up ℤ
local notation "ι₀" => CochainComplex.singleFunctor (ModuleCat R) 0
local notation "R₀" => ModuleCat.of R R
local notation "unitR" => (𝟙_ (CochainComplex (ModuleCat R) ℤ))
variable (r : R)
local notation "I" => (Ideal.span (singleton r : Set R))
local notation "Y" => (ModuleCat.of R (R ⧸ (I)))

section

private theorem tensorSurjection (M : ModuleCat.{u} R) :
    Function.Surjective (fun x : M => x ⊗ₜ[R] (Ideal.Quotient.mk I 1)) ∧
      ∀ x : M, x ⊗ₜ[R] (Ideal.Quotient.mk I 1) = 0 ↔ ∃ y : M, r • y = x := by
  let e := TensorProduct.tensorQuotEquivQuotSMul M I
  have h (x : M) : e (x ⊗ₜ[R] Ideal.Quotient.mk I 1) =
      (I • (⊤ : Submodule R M)).mkQ x := by
    rw [TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, one_smul]
    rfl
  constructor
  · intro z
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (I • (⊤ : Submodule R M)) (e z)
    exact ⟨x, e.injective ((h x).trans hx)⟩
  · intro x
    rw [← e.map_eq_zero_iff, h, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]

/-- The quotient map on the ring, as a map of modules. -/
@[expose] def quotient : R₀ ⟶ Y := ModuleCat.ofHom (I).mkQ

variable (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The quotient map is tensoring the ring quotient with the given complex. -/
@[expose] def reduce : K ⟶ K ⊗ (ι₀).obj Y :=
  (ρ_ K).inv ≫ (𝟙 K ⊗ₘ (ι₀).map (quotient r))

private theorem reduce_apply (n : ℤ) (x : K.X n) :
    (reduce r K).f n x = (tensorSingleInclusion Y K).f n
      (x ⊗ₜ[R] Ideal.Quotient.mk I 1) := by
  have e := rightUnitor'_inv K n
  have v := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x
  have w : (ρ_ K).inv.f n x =
      pureTensor K unitR (add_zero n) x ((singleObjXSelf upZ 0 R₀).inv (1 : R)) := v
  rw [reduce, comp_f, ModuleCat.comp_apply, w]
  have e' := ι_mapBifunctorMap (𝟙 K) ((ι₀).map (quotient r))
    (curriedTensor (ModuleCat.{u} R)) upZ n 0 n (add_zero n)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e')
    (x ⊗ₜ[R] (singleObjXSelf upZ 0 R₀).inv (1 : R))

theorem reduce_quotient (n : ℤ) :
    Function.Surjective ((reduce r K).f n) ∧
      ∀ x, (reduce r K).f n x = 0 ↔ ∃ y, r • y = x := by
  have := tensorSingleInclusion_isIso Y K
  have he := ConcreteCategory.bijective_of_isIso ((tensorSingleInclusion Y K).f n)
  obtain ⟨hs, hk⟩ := tensorSurjection r (K.X n)
  constructor
  · intro z
    obtain ⟨w, rfl⟩ := he.surjective z
    obtain ⟨x, rfl⟩ := hs w
    exact ⟨x, reduce_apply r K n x⟩
  · intro x
    rw [reduce_apply, ← hk]
    exact ⟨fun h => he.injective (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

end
end Masullo.Complete.EInfinity.PrincipalTensor
