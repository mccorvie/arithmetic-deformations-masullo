module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateDiagonalUnits_Cocycle
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Presentation

/-!
# Conormal reduction of the logarithmic edge

Complete II.3.8.1.2, p. 207. The conormal formula is used in degree one only.
The input identifies log(1 + d t) with t times a lift of [d] modulo d.
The divided coboundary of the marked lift then computes the Bockstein of T.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateDiagonalUnits

open CategoryTheory TauCeti TatePrismaticLog HodgeTateCup TateTwist
open Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped Simplicial TensorProduct
attribute [local instance] instTermDelta HasDerivedCategory.standard

universe u

section Fibre

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
  {L : ModuleCat.{u} B} [Module.Invertible B L] {Λ : ModuleCat.{u} C}
  (β : extendLine C L ≃ₗ[C] Λ)

/-- The inverse line under scalar extension and the specified fibre identification. -/
@[expose] def inverseFibre (μ : linePower L (-1)) : linePower Λ (-1) :=
  letI : Module.Invertible C Λ := .congr β
  lineMap β (-1) (lineExtend C L (-1) ((1 : C) ⊗ₜ[B] μ))

theorem inverseFibre_eval [Module.Invertible C Λ] (μ : linePower L (-1)) (e : L) :
    negOneEval Λ (inverseFibre β μ ⊗ₜ[C] β ((1 : C) ⊗ₜ[B] e)) =
      algebraMap B C (negOneEval L (μ ⊗ₜ[B] e)) := by
  have h := lineExtend_step C L (-1) 1 1 μ e
  rw [one_mul] at h
  erw [negOneEval_apply, inverseFibre, ← lineMap_step β (-1) _ ((1 : C) ⊗ₜ[B] e), ← h]
  rw [negOneEval_apply L]
  let b := linePowerZero L (lineStep L (-1) (μ ⊗ₜ[B] e))
  change linePowerZero Λ (lineMap β 0 (lineExtend C L 0
    ((1 : C) ⊗ₜ[B] (linePowerZero L).symm b))) = algebraMap B C b
  rw [lineExtend_zero, lineMap_zero, LinearEquiv.apply_symm_apply, Algebra.smul_def, mul_one]

end Fibre

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {N : Normalization G} {p : Nat.Primes} [Fact p.val.Prime]

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Λ" => ModuleCat.of C (Ideal.Cotangent J)
local notation "dₚ" => algebraMap A B (N.d p)

section Contraction

variable (N p)

private theorem contract_eval [Module.Invertible C Λ] (ν : linePower Λ (-1)) :
    HodgeTateForms.contract N p ν =
      negOneEval Λ (ν ⊗ₜ[C] (J).toCotangent (HodgeTateForms.generator N p)) := by
  let f : linePower Λ (-1) ≃ₗ[C] Module.Dual C Λ := PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  have he : ν = PiTensorProduct.tprod C (fun _ : Fin 1 => f ν) := by
    apply f.injective
    exact (PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) (fun _ => f ν)).symm
  erw [he, HodgeTateForms.contract_apply, negOneEval_apply, lineStep_negOne]
  exact congrArg (fun g : Module.Dual C Λ => g ((J).toCotangent (HodgeTateForms.generator N p)))
    (PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) (fun _ => f ν))

/-- Contracting with [dₚ] gives exactly the reduced evaluation on its lift. -/
theorem contract_inverseFibre {L : ModuleCat.{u} B} [Module.Invertible B L]
    (β : extendLine C L ≃ₗ[C] Λ) (μ : linePower L (-1)) (e : L)
    (he : β ((1 : C) ⊗ₜ[B] e) = (J).toCotangent (HodgeTateForms.generator N p)) :
    HodgeTateForms.contract N p (inverseFibre β μ) =
      Ideal.Quotient.mk J (negOneEval L (μ ⊗ₜ[B] e)) := by
  have : Module.Invertible C Λ := .congr β
  rw [contract_eval, ← he]
  exact inverseFibre_eval β μ e

end Contraction

variable {R : CommAlgCat.{u} (A ⧸ G.I)} (M : Presentation N p R)
  (T : M.V.generators)

local notation "E" n:arg => M.D.algebras.obj ⦋n⦌
local notation "K" => Functor.obj (affineCochains C) (M.D.algebras ⋙ cartierFibre J)
local notation "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (E n)) J)
local notation "r" => pullbackCoordinate G R p
local notation "P" => Ideal.span {(p.val : C)}
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential A₀ R)
local notation "W" => AdicCompletion P (C ⊗[A₀] Ω)

section Symbols

variable (p R) in
/-- The completed form +dT/T, with coefficient T⁻¹ on the left. -/
@[expose] def logForm (t : Rˣ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    W :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  AdicCompletion.of P _ (1 ⊗ₜ[A₀] ((↑t⁻¹ : R) •
    exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R (t : R))))

private theorem vertex_difference (hT : IsUnit T.val) :
    diagonalDifferential M.D.algebras 0 (vertex M.D T hT ⦋0⦌ 0) =
      (vertex M.D T hT ⦋1⦌ 1 : E 1) - vertex M.D T hT ⦋1⦌ 0 := by
  rw [differential_zero, vertex_def, M.D.substitution, M.D.substitution, vertex_def, vertex_def]
  rfl

private theorem inverse_residue (hT : IsUnit T.val) :
    (red 1) ↑(vertex M.D T hT ⦋1⦌ 0)⁻¹ = (M.D.point ⦋1⦌).mark (r ↑hT.unit⁻¹) := by
  let g := (M.D.point ⦋1⦌).mark.comp r
  have h : Units.map (red 1).toMonoidHom (vertex M.D T hT ⦋1⦌ 0) =
      Units.map g.toMonoidHom hT.unit := Units.ext (vertex_residue M.D T hT _ _)
  exact congrArg (fun u : (E 1 ⧸ Ideal.map (algebraMap B (E 1)) J)ˣ => u.val)
    ((map_inv _ _).trans ((congrArg Inv.inv h).trans (map_inv _ _).symm))

/-- The form with any inverse conormal coefficient, evaluated on the actual
presentation using the specified divided coboundary b. -/
theorem logForm_projection (hT : IsUnit T.val) (ν : linePower Λ (-1)) (b : E 1)
    (hb : diagonalDifferential M.D.algebras 0 (vertex M.D T hT ⦋0⦌ 0) =
      algebraMap B (E 1) dₚ * b) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (K).homologyι 1 ((M.iso 1).hom (logForm p R hT.unit ⊗ₜ[C] ν)) =
      HodgeTateForms.contract N p ν • fibreProjection J M.D.algebras 1
        (b * ↑(vertex M.D T hT ⦋1⦌ 0)⁻¹) := by
  let := (completedResidue G p).toAlgebra
  rw [Presentation.iso_hom]
  change ((K).homologyι 1).hom ((diagonalFibreHomologyIso M.D 1).hom
    (comparison M.D M.hD 1 (logForm p R hT.unit ⊗ₜ[C] ν))) = _
  erw [comparison_one, HodgeTateForms.comparison_tmul, logForm, HodgeTateForms.oriented_apply,
    map_smul, fibreProjection_apply, map_mul, inverse_residue, mul_comm]
  exact congrArg (HodgeTateForms.contract N p ν • ·)
    (markedAction_apply M.D 1 _ _ _
      (HodgeTateForms.beta_apply M.D _ _ b (vertex_residue M.D T hT _ _) hb))

end Symbols

section Reduction

variable (L : ModuleCat.{u} (CompletedBase G p)) [Module.Invertible (CompletedBase G p) L]
  (μ : linePower L (-1))
  (ℓ : ∀ a : SimplexCategory, rankOneUnits (M.D.point a).prism →*
    Multiplicative (M.D.algebras.obj a ⊗[CompletedBase G p] L))

/-- The conormal rule of BL Proposition 2.5.19, p. 31, in the orientation
dₚ and with e lifting its class. This condition concerns only degree one. -/
@[expose] def ConormalRule (e : L) : Prop :=
  ∀ (v : rankOneUnits (M.D.point ⦋1⦌).prism) (t : E 1),
    (v.val : E 1) - 1 = algebraMap B (E 1) dₚ * t →
    ∃ w : E 1 ⊗[B] L, (ℓ ⦋1⦌ v).toAdd = t ⊗ₜ[B] e + dₚ • w

/-- The paired edge projects to the positive logarithmic differential
with the reduced inverse twist. -/
theorem edge_projection (hT : IsUnit T.val) (β : extendLine C L ≃ₗ[C] Λ) (e : L)
    (he : β ((1 : C) ⊗ₜ[B] e) = (J).toCotangent (HodgeTateForms.generator N p))
    (hc : ConormalRule M L ℓ e) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (K).homologyι 1 ((M.iso 1).hom (logForm p R hT.unit ⊗ₜ[C] inverseFibre β μ)) =
      fibreProjection J M.D.algebras 1 (edge M.D T L μ ℓ M.hD hT) := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨_, h⟩ := markedBockstein_exists M.D
  obtain ⟨b, hb, _⟩ := (h (r T.val) _ (vertex_residue M.D T hT ⦋0⦌ 0)).exists
  let v := ratio M.D T M.hD hT ⦋1⦌ 0 1
  let t : E 1 := b * ↑(vertex M.D T hT ⦋1⦌ 0)⁻¹
  have hv : (v.val : E 1) - 1 = algebraMap B (E 1) dₚ * t := by
    dsimp only [v, t]
    rw [ratio_def, ratio_sub_one, ← vertex_difference M T hT, hb, mul_assoc]
  obtain ⟨w, hw⟩ := hc v t hv
  have hd : Ideal.Quotient.mk J dₚ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (HodgeTateForms.generator N p).property
  rw [logForm_projection M T hT _ b hb, contract_inverseFibre N p β μ e he, edge, value_apply,
    hw, map_add, pair_apply, map_smul, map_add, fibreProjection_smul, fibreProjection_smul,
    hd, zero_smul, add_zero]

/-- Changing the lift also preserves the reduced edge modulo boundaries. -/
theorem changed_projection (hn : Natural M.D L ℓ) (hT : IsUnit T.val)
    (v : rankOneUnits (M.D.point ⦋0⦌).prism) :
    fibreProjection J M.D.algebras 1
      (value M.D L μ ℓ ⦋1⦌ (changed M.D T M.hD hT v)).toAdd =
      fibreProjection J M.D.algebras 1 (edge M.D T L μ ℓ M.hD hT) := by
  rw [edge_change M.D T L μ ℓ hn, map_add, add_eq_left, fibreProjection_apply]
  exact (fibreClass_eq_zero_iff J M.D.algebras 0 _).mpr ⟨_, rfl⟩

end Reduction

end Masullo.ADIV.PrimeComparison.TateDiagonalUnits
