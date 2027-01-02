module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Scalars
public import Masullo.ForMathlib.RingTheory.AdicCompletion.FiniteProjectiveLift
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.RingTheory.Ideal.Operations

/-!
# Lifting finite projectives for the reduction of a perfect complex
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Cohomology

open CategoryTheory Limits DerivedCategory PerfectTower
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

local notation "U(" σ ")" => ModuleCat.restrictScalars σ
local notation "E(" σ ")" => ModuleCat.extendScalars σ
local notation "adj(" σ ")" => ModuleCat.extendRestrictScalarsAdj σ
local notation "res(" σ ")" => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)
local notation "rc(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)
local notation "ec(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars σ) (ComplexShape.up ℤ)
local notation "H(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "fac(" σ ")" => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars σ)

open FiniteRoof (mate unit_mate)
variable (I : Ideal R)
local notation "q" => Ideal.Quotient.mk I

theorem unit_epi (M : ModuleCat.{u} R) : Epi (adj(q).unit.app M) := by
  rw [ModuleCat.epi_iff_surjective]
  let e := TensorProduct.quotTensorEquivQuotSMul M I
  intro z
  obtain ⟨x, hx⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective (e z)
  exact ⟨x, e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x).trans hx)⟩

theorem unit_kernel (M : ModuleCat.{u} R) (x : M) (h : x ∈ I • (⊤ : Submodule R M)) :
    adj(q).unit.app M x = 0 := by
  let e := TensorProduct.quotTensorEquivQuotSMul M I
  exact e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x).trans
    ((Submodule.Quotient.mk_eq_zero _).mpr h |>.trans (map_zero e).symm))

section

-- Use the presenting matrix of Masullo.ForMathlib.RingTheory.AdicCompletion.FiniteProjectiveLift.
-- Here it is the lifted summand itself that is needed in each degree.


variable {S : Type u} [CommRing S] (I : Ideal S) {n : ℕ}

/-- Lift a projector, retaining the compatibility of its action on column vectors. -/
private theorem lift_projector [IsAdicComplete I S]
    (e : (Fin n → S ⧸ I) →ₗ[S ⧸ I] (Fin n → S ⧸ I)) (he : e ∘ₗ e = e) :
    ∃ E : (Fin n → S) →ₗ[S] (Fin n → S), E ∘ₗ E = E ∧
      ∀ v, Ideal.Quotient.mk I ∘ E v = e (Ideal.Quotient.mk I ∘ v) := by
  have h : IsIdempotentElem (LinearMap.toMatrix' e) := by
    rw [IsIdempotentElem, ← LinearMap.toMatrix'_comp, he]
  obtain ⟨A, hA, hred⟩ := exists_idempotent_matrix_lift I _ h
  refine ⟨A.mulVecLin, ?_, fun v => ?_⟩
  · rw [← Matrix.mulVecLin_mul, hA.eq]
  · rw [← LinearMap.toMatrix'_mulVec e, ← hred]
    exact funext ((Ideal.Quotient.mk I).map_mulVec A v)

/-- The projector restricts to the identity on its image. -/
private theorem projector_fixes_range {P : Type*} [AddCommGroup P] [Module S P]
    (E : P →ₗ[S] P) (hE : E ∘ₗ E = E) (x : E.range) : E.rangeRestrict x.val = x := by
  apply Subtype.ext
  obtain ⟨v, hv⟩ := x.property
  change E x.val = x.val
  rw [← hv]
  exact LinearMap.congr_fun hE v

/-- Reduction of the image of the lifted projector gives the prescribed module. -/
private theorem exists_projective_presentation [IsAdicComplete I S]
    (N : Type*) [AddCommGroup N] [Module S N] [Module (S ⧸ I) N] [IsScalarTower S (S ⧸ I) N]
    [Module.Finite (S ⧸ I) N] [Module.Projective (S ⧸ I) N] :
    ∃ (m : ℕ) (P : Submodule S (Fin m → S)) (g : P →ₗ[S] N),
      Module.Finite S P ∧ Module.Projective S P ∧ Function.Surjective g ∧
      g.ker ≤ I • (⊤ : Submodule S P) := by
  obtain ⟨m, a, b, ha, _, hab⟩ := Module.Finite.exists_comp_eq_id_of_projective (S ⧸ I) N
  have he : (b ∘ₗ a) ∘ₗ (b ∘ₗ a) = b ∘ₗ a := by
    apply LinearMap.ext
    intro v
    exact congrArg b (LinearMap.congr_fun hab (a v))
  obtain ⟨E, hE, hred⟩ := lift_projector I _ he
  let ρ := (Ideal.Quotient.mkₐ S I).toLinearMap.compLeft (Fin m)
  let g := a.restrictScalars S ∘ₗ ρ ∘ₗ E.range.subtype
  have hfix := projector_fixes_range E hE
  refine ⟨m, E.range, g, Module.Finite.of_surjective _ E.surjective_rangeRestrict,
    Module.Projective.of_split E.range.subtype E.rangeRestrict (LinearMap.ext hfix), ?_, ?_⟩
  · intro y
    obtain ⟨w, hw⟩ := ha y
    choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
    refine ⟨E.rangeRestrict v, ?_⟩
    change a (Ideal.Quotient.mk I ∘ E v) = y
    rw [hred, show Ideal.Quotient.mk I ∘ v = w from funext hv, LinearMap.comp_apply]
    exact (LinearMap.congr_fun hab (a w)).trans hw
  · intro x hx
    have hz : Ideal.Quotient.mk I ∘ x.val = 0 := by
      calc
        _ = Ideal.Quotient.mk I ∘ E x.val := congrArg (fun z : E.range =>
          Ideal.Quotient.mk I ∘ z.val) (hfix x).symm
        _ = b (g x) := hred _
        _ = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
    have hm : x.val ∈ I • (⊤ : Submodule S (Fin m → S)) := by
      refine (I.mem_smul_top_pi_iff (N := fun _ => S)).mpr fun i => ?_
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz i)
    rw [← hfix x]
    exact Submodule.smul_top_le_comap_smul_top I E.rangeRestrict hm

end

/-- Paper: Complete II.3.5.2.4, pp. 191–192. Lift a finite projective special
fibre together with the identification of its ordinary scalar extension. -/
theorem lift_projective [IsAdicComplete I R] (N : ModuleCat.{u} (R ⧸ I))
    [Module.Finite (R ⧸ I) N] [Module.Projective (R ⧸ I) N] :
    ∃ M : ModuleCat.{u} R, Module.Finite R M ∧ Projective M ∧ Nonempty (E(q).obj M ≅ N) := by
  let : Module R N := (U(q).obj N).isModule
  have : IsScalarTower R (R ⧸ I) N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨_, P, g, hf, hp, hs, hk⟩ := exists_projective_presentation I N
  let M := ModuleCat.of R P
  let t : M ⟶ U(q).obj N := ModuleCat.ofHom g
  let b : E(q).obj M ⟶ N := mate q t
  have he (x : M) : b (adj(q).unit.app M x) = g x :=
    ConcreteCategory.congr_hom (unit_mate q t) x
  have h : IsIso b := by
    apply (ConcreteCategory.isIso_iff_bijective b).mpr
    constructor
    · apply (injective_iff_map_eq_zero b.hom).mpr
      intro y hy
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp (unit_epi I M) y
      exact unit_kernel I M x (hk (LinearMap.mem_ker.mpr ((he x).symm.trans hy)))
    · intro y
      obtain ⟨x, hx⟩ := hs y
      exact ⟨_, (he x).trans hx⟩
  exact ⟨M, hf, ModuleCat.projective_of_categoryTheory_projective M, ⟨asIso b⟩⟩

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
