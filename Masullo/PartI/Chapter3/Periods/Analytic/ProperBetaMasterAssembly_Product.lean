module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Root

/-!
# Testing the product equation on the empty frame

Paper: Complete Theorem I.3.5.3.2, p. 104. It suffices to compute two
classes. For the empty-frame lift of z the test asks for the Teichmüller
coordinate on the first point and its negative on the second. The power basis
identifies a linear map with evaluation as an algebra homomorphism.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open EtaleComparison
open scoped TensorProduct

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "p₃" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "pol(" R ")" => (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "z(" R ")" => AdjoinRoot.root pol(R)

section
open Polynomial

private theorem product_of_basis {R A : Type} [CommRing R] [Nontrivial R]
    [CommRing A] [Algebra R A] (f : AdjoinRoot pol(R) →ₗ[R] A)
    (h₁ : f 1 = 1) (h₂ : f z(R) ^ 2 = -1) (x y : AdjoinRoot pol(R)) :
    f (x * y) = f x * f y := by
  have hm : (pol(R)).Monic := by
    simpa only [map_one] using monic_X_pow_add_C (1 : R) two_ne_zero
  have hd : (pol(R)).natDegree = 2 := by
    simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : R)) (n := 2))
  let e := AdjoinRoot.liftAlgHom pol(R) (Algebra.ofId R A) (f z(R))
    (by rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, h₂, neg_add_cancel])
  have he : f = e.toLinearMap := by
    apply (AdjoinRoot.powerBasis' hm).basis.ext
    intro i
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    have hi : i.val < 2 := lt_of_lt_of_eq i.isLt hd
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
    · rw [h, pow_zero, h₁, AlgHom.toLinearMap_apply, map_one]
    · rw [h, pow_one, AlgHom.toLinearMap_apply]
      exact (AdjoinRoot.liftAlgHom_root _ _ _ _).symm
  rw [he]
  exact map_mul e x y

end

/-- The class of the constant power series lifting the universal root. -/
@[expose] def gaussianZ : Q₀ :=
  toQY gaussian.hom gs 0 (gaussianSections.symm (PowerSeries.C z(B₂)))

variable (d : PeriodData 2 p₃) (e : Embeddings p₃)
local instance productW : CommRing d.W := PeriodData.instCommRingW d

local notation "T" => Localization.Away (PeriodData.μ d)
local instance productAlgebra : Algebra L₂ T := d.toTp.toAlgebra

/-- Evaluation at the two points in the order of the given embeddings. -/
def rootValue : T ⊗[L₂] (L₂ × L₂) :=
  algebraMap d.W T (wittI e) ⊗ₜ[L₂] ((1, -1) : L₂ × L₂)

theorem rootValue_sq : rootValue d e ^ 2 = -1 := by
  let z : d.W := wittI e
  have hz : z ^ 2 = -1 := wittI_sq e
  have hv : ((1, -1) : L₂ × L₂) * (1, -1) = 1 := by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, neg_mul_neg, one_mul] <;> rfl
  change (algebraMap d.W T z ⊗ₜ[L₂] ((1, -1) : L₂ × L₂)) ^ 2 = _
  rw [sq, Algebra.TensorProduct.tmul_mul_tmul, hv, ← sq, ← map_pow, hz, map_neg, map_one,
    TensorProduct.neg_tmul, Algebra.TensorProduct.one_def]

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Recover all products from
the images of 1 and z, with the specified ordering of the complex points. -/
theorem gaussian_product
    (β : (T ⊗[L₂] Q₀) ≃ₗ[T] (T ⊗[L₂] V₀))
    (h₁ : values d (β (1 ⊗ₜ[L₂] gaussianQOne)) = 1)
    (hz : values d (β (1 ⊗ₜ[L₂] gaussianZ)) = rootValue d e) (x y : Q₀) :
    values d (β (1 ⊗ₜ[L₂] gaussianQMul x y)) =
      values d (β (1 ⊗ₜ[L₂] x)) * values d (β (1 ⊗ₜ[L₂] y)) := by
  have : Nontrivial B₂ := (Masullo.ADI.Scholze.bettiToComplex 2).domain_nontrivial
  let f := (((β.trans (values d)).toLinearMap.restrictScalars L₂) ∘ₗ
    TensorProduct.mk L₂ T Q₀ 1) ∘ₗ gaussianQ.symm.toLinearMap
  have hf (x : Q₀) : f (gaussianQ x) = values d (β (1 ⊗ₜ[L₂] x)) := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.coe_restrictScalars, TensorProduct.mk_apply, LinearEquiv.trans_apply]
  have hu : f 1 = 1 := by rw [← gaussianQ_one, hf, h₁]
  have hr : f z(L₂) ^ 2 = -1 := by
    have hroot : gaussianQ gaussianZ = z(L₂) := gaussianQ_root
    rw [← hroot, hf, hz, rootValue_sq]
  rw [← hf, ← hf, ← hf, gaussianQ_mul]
  exact product_of_basis f hu hr _ _

end Masullo.Complete.BettiLattices.ProperBetaMaster
