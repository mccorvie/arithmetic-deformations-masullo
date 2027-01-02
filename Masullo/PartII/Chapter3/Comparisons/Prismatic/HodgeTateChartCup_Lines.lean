module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup

/-!
# Products of dual conormal factors

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17384). Negative powers of the conormal line
multiply by concatenation of dual factors. With this product the wedge product of twisted forms is
the tensor product of the wedge product of forms and the product of the line factors.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HodgeTateForms
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)

local notation "A₀" => A ⧸ G.I
local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "C" => CompletedBase G p ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "L" n:arg => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(n : ℤ))
local notation "dual" => Module.Dual C (Ideal.Cotangent J)

/-- The product of negative powers of the conormal line. It is determined by
`lineProduct_dualTensor`, so it does not depend on the normalized generator. -/
@[expose] def lineProduct (i j : ℕ) : L i →ₗ[C] L j →ₗ[C] L (i + j) :=
  ((LinearMap.mul C C).compl₁₂ (contractPower N p i).toLinearMap
    (contractPower N p j).toLinearMap).compr₂ (contractPower N p (i + j)).symm.toLinearMap

theorem contractPower_lineProduct {i j : ℕ} (l : L i) (m : L j) :
    contractPower N p (i + j) (lineProduct N p i j l m) =
      contractPower N p i l * contractPower N p j m :=
  (contractPower N p (i + j)).apply_symm_apply _

/-- Pure tensors of dual factors multiply by concatenation. -/
theorem lineProduct_dualTensor {i j : ℕ} (v : Fin i → dual) (w : Fin j → dual) :
    lineProduct N p i j (dualTensor G p i v) (dualTensor G p j w) =
      dualTensor G p (i + j) (Fin.append v w) := by
  refine (contractPower N p (i + j)).injective ?_
  rw [contractPower_lineProduct, contractPower_apply, contractPower_apply, contractPower_apply,
    Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

include N in
/-- Every element of a negative power is a multiple of a pure tensor of dual factors. -/
theorem exists_dualTensor (n : ℕ) (l : L n) :
    ∃ (c : C) (v : Fin n → dual), l = c • dualTensor G p n v := by
  refine ⟨contractPower N p n l, fun _ => (HodgeTateForms.conormal N p).symm.toLinearMap, ?_⟩
  refine (contractPower N p n).injective ?_
  have h : (HodgeTateForms.conormal N p).symm ((J).toCotangent (generator N p)) = 1 := by
    rw [← conormal_one]
    exact (HodgeTateForms.conormal N p).symm_apply_apply 1
  rw [map_smul, contractPower_apply]
  refine ((mul_one _).symm.trans (congrArg (contractPower N p n l * ·) ?_)).trans
    (smul_eq_mul _ _).symm
  exact (Finset.prod_eq_one fun _ _ => h).symm

variable (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R]

/-- The wedge product of twisted forms is the product of its two factors. -/
theorem twistedWedge_lineProduct (i j : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : AdicCompletion P (C ⊗[A₀] (⋀[R]^i (KaehlerDifferential A₀ R)))) (l : L i)
      (y : AdicCompletion P (C ⊗[A₀] (⋀[R]^j (KaehlerDifferential A₀ R)))) (m : L j),
      twistedWedge R N p i j (x ⊗ₜ[C] l) (y ⊗ₜ[C] m) =
        completedWedge A₀ R (p.val : C) i j x y ⊗ₜ[C] lineProduct N p i j l m := by
  let := (completedResidue G p).toAlgebra
  intro x l y m
  obtain ⟨c, v, rfl⟩ := exists_dualTensor N p i l
  obtain ⟨d, w, rfl⟩ := exists_dualTensor N p j m
  simp only [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply]
  rw [twistedWedge_tmul, lineProduct_dualTensor]

end Masullo.ADIV.PrimeComparison.HodgeTateCup
