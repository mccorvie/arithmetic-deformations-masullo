module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDifferential_Cochains
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein

/-!
# The conormal twist in the differential equation

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17369–17384), "Tensoring with `L_J^∨`".

The affine comparison in degree `n` has the twist `L_J^(-n)` with `L_J = J/J²`, and the Bockstein
adds one factor `L_J` to its target. The bookkeeping is the map `lineRaise : L_J^(-n) → L_J^(-n-1)`
which adds the dual of the class `[d_p]` as first factor. It is inverse to the contraction
`lineContract` of the first dual factor with `L_J`, and the contraction does not depend on `d_p`.
For a presentation `M` of a smooth algebra we obtain

`β (ω ⊗ ν) = (dω ⊗ [d_p]^∨ ν) ⊗ [d_p]`,

with no sign. In degree zero, `ω` is a function and its class is the structure section.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory HomologicalComplex HodgeTateForms HodgeTateCup
open Masullo.Foundations.PrismaticSite.ContinuousForms (completedDifferential
  completedDifferential_symbol completedDifferential_of)
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}

section Lines

variable (N : Normalization G) (p : Nat.Primes)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "L" n:arg => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(n : ℤ))
local notation "dual" => Module.Dual C (Ideal.Cotangent J)
local notation "e" => Ideal.toCotangent J (generator N p)

/-- Add the dual of the class of `d_p` as first factor, `L_J^(-n) ≃ L_J^(-n-1)`. -/
@[expose] def lineRaise (n : ℕ) : L n ≃ₗ[C] L (n + 1 : ℕ) :=
  (contractPower N p n).trans (contractPower N p (n + 1)).symm

theorem contractPower_raise (n : ℕ) (ν : L n) :
    contractPower N p (n + 1) (lineRaise N p n ν) = contractPower N p n ν :=
  (contractPower N p (n + 1)).apply_symm_apply _

/-- Contraction of the first dual factor with the conormal line,
`L_J^(-n-1) × L_J → L_J^(-n)`. See `lineContract_dualTensor` for its value on pure tensors, in
which no generator of `J` appears. -/
@[expose] def lineContract (n : ℕ) : L (n + 1 : ℕ) →ₗ[C] Ideal.Cotangent J →ₗ[C] L n :=
  ((LinearMap.mul C C).compl₁₂ (contractPower N p (n + 1)).toLinearMap
    (conormal N p).symm.toLinearMap).compr₂ (contractPower N p n).symm.toLinearMap

theorem contractPower_contract (n : ℕ) (μ : L (n + 1 : ℕ)) (l : Ideal.Cotangent J) :
    contractPower N p n (lineContract N p n μ l) =
      contractPower N p (n + 1) μ * (conormal N p).symm l :=
  (contractPower N p n).apply_symm_apply _

/-- A linear functional on the conormal line is determined by its value on the class of `d_p`. -/
theorem dual_apply (v : dual) (l : Ideal.Cotangent J) : v l = (conormal N p).symm l * v e := by
  have h : l = (conormal N p).symm l • e := by
    rw [← conormal_one, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  exact (congrArg v h).trans (v.map_smul _ _)

/-- On pure tensors the contraction is `(λ₀ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ, l) ↦ λ₀(l) λ₁ ⊗ ⋯ ⊗ λₙ`. -/
theorem lineContract_dualTensor (n : ℕ) (v : Fin (n + 1) → dual) (l : Ideal.Cotangent J) :
    lineContract N p n (dualTensor G p (n + 1) v) l =
      v 0 l • dualTensor G p n (fun i => v i.succ) := by
  apply (contractPower N p n).injective
  rw [contractPower_contract, contractPower_apply, map_smul, contractPower_apply,
    Fin.prod_univ_succ, smul_eq_mul, dual_apply N p (v 0) l]
  ring

/-- The class of `d_p` contracts the factor added by `lineRaise`. -/
theorem lineContract_raise (n : ℕ) (ν : L n) : lineContract N p n (lineRaise N p n ν) e = ν := by
  apply (contractPower N p n).injective
  rw [contractPower_contract, contractPower_raise, ← conormal_one, LinearEquiv.symm_apply_apply,
    mul_one]

/-- The element `lineRaise ν ⊗ [d_p]` is the preimage of `ν` under the contraction. Hence it does
not depend on the generator. -/
theorem lineRaise_contract (n : ℕ) (μ : L (n + 1 : ℕ)) (l : Ideal.Cotangent J) :
    lineRaise N p n (lineContract N p n μ l) ⊗ₜ[C] e = μ ⊗ₜ[C] l := by
  have h : l = (conormal N p).symm l • e := by
    rw [← conormal_one, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  have h' : lineRaise N p n (lineContract N p n μ l) = (conormal N p).symm l • μ := by
    apply (contractPower N p (n + 1)).injective
    rw [contractPower_raise, contractPower_contract, map_smul, smul_eq_mul, mul_comm]
  rw [h', TensorProduct.smul_tmul, ← h]

end Lines

section Classes

variable {N : Normalization G} {p : Nat.Primes} [Fact p.val.Prime] {R : CommAlgCat.{u} (A ⧸ G.I)}
  (M : Presentation N p R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "L" n:arg => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(n : ℤ))
local notation "W" n:arg => AdicCompletion P (C ⊗[A₀] (⋀[R]^n (KaehlerDifferential A₀ R)))
local notation "r" => pullbackCoordinate G R p

/-- The comparison contracts the twist with the class of `d_p`. -/
theorem iso_tmul (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (w : W n) (ν : L n), (M.iso n).hom (w ⊗ₜ[C] ν) =
      contractPower N p n ν • continuous M.D M.hD n w := by
  let := (completedResidue G p).toAlgebra
  intro w ν
  rw [Presentation.iso_hom]
  exact comparison_tmul M.D M.hD n w ν

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The Bockstein of the class of a twisted
continuous form is the class of its differential, `β (ω ⊗ ν) = dω ⊗ [d_p]^∨ ν`, in every degree and
for every completed form. Here `β` is oriented by `d_p`. There is no sign. -/
theorem classBockstein_iso (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (w : W n) (ν : L n), classBockstein M n ((M.iso n).hom (w ⊗ₜ[C] ν)) =
      (M.iso (n + 1)).hom (completedDifferential P R n w ⊗ₜ[C] lineRaise N p n ν) := by
  let := (completedResidue G p).toAlgebra
  intro w ν
  rw [iso_tmul, iso_tmul, contractPower_raise]
  exact ((classBockstein M n).map_smul _ _).trans
    (congrArg (contractPower N p n ν • ·) (bockstein_continuous M.D M.hD n w))

end Classes

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
