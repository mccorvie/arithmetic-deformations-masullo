module

public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Envelope
public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Overlap
import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Imports

/-!
# Retraction and finite projective descent on an arbitrary Ch test

Paper: Complete I.3.5.6.2 and I.3.5.7.3, pp. 110, 113, Ch Proposition 1.1.2,
pp. 2–4. Given a relative envelope, `gammaEquiv` identifies the completed
sum and `retract` extracts the constant coefficient. The joint ideal is
(p,[p]q). The derived fibre comparison uses a projective resolution of the
quotient by (p,h). The overlap maps and identities in `ChRetraction_Overlap`
also allow different algebras at the vertices.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChRetraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open scoped TensorProduct

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {T : Test p R} {F : ZFrame d R}

namespace GeneralEnvelopeWitness

variable (W : GeneralEnvelopeWitness T F)

local notation "A" => B(T)
local notation "E" => B(W.U)
local notation "I" => joint T
local notation "scalars" => RingHom.toAlgebra ρ(W.base)
local notation "J" => Ideal.span {(p.val : A), hElt p A}
local notation "P" => AdicCompletion I ((Fin d →₀ ℕ) →₀ A)

/-- Paper: Ch (1.1.2), p. 4. Resolving the residue ring computes the
ordinary tensor on both sides. The comparison maps are the augmentations
of the same resolution. -/
theorem derived_fibre (L : ProjectiveResolution (ModuleCat.of A (A ⧸ J))) :
    letI := scalars
    QuasiIso (((tensorLeft (ModuleCat.of A E)).mapHomologicalComplex (ComplexShape.down ℕ)).map L.π) ∧
    QuasiIso (((tensorLeft (ModuleCat.of A P)).mapHomologicalComplex (ComplexShape.down ℕ)).map L.π) := by
  let := scalars
  constructor
  · exact RingTheory.TorIndependence.quasiIso_tensor_map_projectiveResolution_of_isZero_Tor
      _ _ L W.derived_reduction
  · refine RingTheory.TorIndependence.quasiIso_tensor_map_projectiveResolution_of_isZero_Tor
      _ _ L (fun n hn => ?_)
    exact (W.derived_reduction n hn).of_iso
      (((Tor (ModuleCat A) n).flip.obj (ModuleCat.of A (A ⧸ J))).mapIso W.gammaEquiv.toModuleIso)

/-- The basis map on the ordinary tensor with the residue ring. -/
def fibreEquiv :
    letI := scalars
    P ⊗[A] (A ⧸ J) ≃ₗ[A] E ⊗[A] (A ⧸ J) :=
  letI := scalars
  W.gammaEquiv.rTensor (A ⧸ J)

theorem fibreEquiv_single (α : Fin d →₀ ℕ) (b : A ⧸ J) :
    letI := scalars
    W.fibreEquiv (AdicCompletion.of I _ (Finsupp.single α 1) ⊗ₜ[A] b) = W.gamma α ⊗ₜ[A] b := by
  let := scalars
  rw [fibreEquiv, LinearEquiv.rTensor_tmul, W.gammaEquiv_single, map_one, one_mul]

/-- The coefficient-zero equations determine the linear retraction uniquely
even on infinite expansions. -/
theorem retract_unique :
    letI := scalars
    ∀ f : E →ₗ[A] A, (∀ α, f (W.gamma α) = if α = 0 then 1 else 0) → f = W.retract := by
  let := scalars
  have := joint_complete T
  intro f hf
  have he : f ∘ₗ W.gammaEquiv.toLinearMap = W.retract ∘ₗ W.gammaEquiv.toLinearMap := by
    apply completion_ext (joint_fg T)
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single i a =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, W.gammaEquiv_single]
      change f (a • W.gamma i) = W.retract (a • W.gamma i)
      rw [map_smul, map_smul, hf, W.retract_gamma]
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := W.gammaEquiv.surjective y
  exact DFunLike.congr_fun he x

/-- Faithful flatness of the actual ordinary base change at each positive
precision, for use with systems of finite projectives. -/
theorem faithfullyFlat_pow (n : ℕ) (hn : 1 ≤ n) :
    letI := scalars
    Module.FaithfullyFlat (A ⧸ I ^ n) ((A ⧸ I ^ n) ⊗[A] E) := by
  let := scalars
  exact faithfullyFlat_quotient_pow_of_completelyFaithfullyFlat _ n hn W.faithfullyFlat

/-- The inclusion of scalars realizes the equalizer on the completed pair. -/
theorem equalizer (x : E) :
    letI := scalars
    left I E x = right I E x ↔ ∃! a : A, ρ(W.base) a = x := by
  let := scalars
  have := joint_complete_over W.base
  exact scalar_descent I W.retract W.retract_one x

section Coordinates

local notation "coord(" i ")" => ρ(W.leg) (W.presentation.frame.chart
  (PowerSeries.C (algebraMap R _ (F.x (MvPolynomial.X i)))))

/-- The projected coordinate is the lift used to form the series variable. -/
theorem retract_coord (i : Fin d) :
    W.retract (coord(i)) = W.presentation.coord i := by
  have he := W.retract_epsilon i
  rwa [W.epsilon_eq, map_sub, W.retract_base, sub_eq_zero] at he

/-- Paper: Ch (1.3.5), p. 6. The image of a frame difference in the
completed pair is independent of the chosen lift in the receiving test. -/
theorem difference_coord (i : Fin d) :
    letI := scalars
    difference I (coord(i)) = pair I (1 : E) (W.epsilon i) - pair I (W.epsilon i) (1 : E) := by
  let := scalars
  rw [← difference_eq, W.epsilon_eq]
  exact (difference_sub_base I _ (W.presentation.coord i)).symm

/-- Paper: Ch (1.3.5), p. 6. Every difference belongs to the sum of the
extended q-PD ideals before taking the closure. -/
theorem difference_mem (y : E) :
    letI := scalars
    difference I y ∈ W.U.pair.ideal.map (right (C := E) I E).toRingHom ⊔
      W.U.pair.ideal.map (left (B := E) I E).toRingHom := by
  let := scalars
  rw [← difference_sub_base I y (W.retract y), difference_eq, ← right_apply, ← left_apply]
  exact sub_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (W.augmentation y)))
    (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (W.augmentation y)))

/-- Contracting the first or the second factor recovers the two signs
of the difference variable on the single envelope. -/
theorem contract_coord (i : Fin d) :
    letI := scalars
    letI := joint_complete_over W.base
    dropLeft (C := E) I W.retract (difference I (coord(i))) = W.epsilon i ∧
    dropRight (B := E) I W.retract (difference I (coord(i))) = -W.epsilon i := by
  let := scalars
  have := joint_complete_over W.base
  rw [W.difference_coord]
  simp only [map_sub, dropLeft_pair, dropRight_pair, W.retract_one, W.retract_epsilon,
    one_smul, zero_smul, sub_zero, zero_sub, and_self]

end Coordinates

/-- The completed triple contraction for the given envelope. -/
theorem overlap :
    letI := scalars
    letI := joint_complete_over W.base
    let s := dropFirst (C := E) (D := E) I W.retract
    let t := dropLeft (C := E) I W.retract
    s ∘ₗ (edge12 (C := E) (D := E) I E).toLinearMap = LinearMap.id ∧
    s ∘ₗ (edge01 (B := E) (C := E) I E).toLinearMap = (left (B := E) I E).toLinearMap ∘ₗ t ∧
    s ∘ₗ (edge02 (B := E) (D := E) I E).toLinearMap = (right (C := E) I E).toLinearMap ∘ₗ t := by
  let := scalars
  have := joint_complete_over W.base
  exact contraction (C := E) (D := E) (joint_fg T) W.retract W.retract_one

/-- Paper: Complete I.3.5.6.2, pp. 110–111. An evaluation which is derived
complete and completely flat is finite projective if its completed extension
to the relative envelope is finite projective. -/
theorem descend {M : Type} [AddCommGroup M] [Module A M] (hM : IsDerivedComplete I M)
    (hf : IsCompletelyFlatModule A I (ModuleCat.of A M)) :
    letI := scalars
    let N := AdicCompletion (Ideal.map (algebraMap A E) I) (E ⊗[A] M)
    Module.Finite E N → Module.Projective E N → Module.Finite A M ∧ Module.Projective A M := by
  let := scalars
  have := joint_complete T
  have := (IsAdicComplete.map_algebraMap_iff (S := E) I E).mpr (joint_complete_over W.base)
  intro N hN hP
  exact finite_projective_descent (joint_fg T) W.retract W.retract_one hM hf

/-- Finite projective modules upstairs are already complete for the ideal
of the receiving test, by boundedness and restriction of scalars. -/
theorem module_complete (N : Type) [AddCommGroup N] [Module E N]
    [Module.Finite E N] [Module.Projective E N] :
    letI := scalars
    letI := Module.compHom N ρ(W.base)
    IsAdicComplete I N := by
  let := scalars
  let := Module.compHom N ρ(W.base)
  have := IsScalarTower.of_compHom A E N
  have := (IsAdicComplete.map_algebraMap_iff (S := E) I E).mpr (joint_complete_over W.base)
  exact (IsAdicComplete.map_algebraMap_iff (S := E) I N).mp
    (IsAdicComplete.of_finite_projective _ N)

/-- Paper: Complete I.3.5.6.2, p. 110 and Ch Theorem 1.3.3, pp. 6–8.
For descent in the other direction start with a finite projective module
upstairs and its completed coaction. The fixed submodule is finite projective
and its actual inclusion exhibits the base-change isomorphism. -/
theorem effective {N : Type} [AddCommGroup N] [Module E N]
    [Module.Finite E N] [Module.Projective E N] :
    letI := scalars
    letI := Module.compHom N ρ(W.base)
    letI := IsScalarTower.of_compHom A E N
    letI := W.module_complete N
    ∀ δ : CompletedDatum I E N,
      Module.Finite A δ.fixed ∧ Module.Projective A δ.fixed ∧ IsBaseChange E δ.fixed.subtype := by
  let := scalars
  let := Module.compHom N ρ(W.base)
  have := IsScalarTower.of_compHom A E N
  have := (IsAdicComplete.map_algebraMap_iff (S := E) I E).mpr (joint_complete_over W.base)
  have := W.module_complete N
  intro δ
  exact δ.effective W.retract (joint_fg T) W.retract_one

end GeneralEnvelopeWitness
end Masullo.ADII.Scholze.PComplete.ChRetraction
