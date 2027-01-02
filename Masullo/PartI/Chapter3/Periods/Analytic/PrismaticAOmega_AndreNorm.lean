module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.Norm.Projective
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.ConstantRank
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Norm polynomials in a finite étale algebra

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the splitting
step in the proof of almost purity. We compute both norms over an arbitrary
splitting and use a faithfully flat splitting to descend polynomial identities.
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre.Norm

variable {R B W : Type} [CommRing R] [CommRing B] [CommRing W]
  [Algebra R B] [Algebra R W] {r : ℕ}

/-- The coordinates of an element in the given splitting. -/
@[expose] def val (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (z : B) (i : Fin r) : W :=
  e (1 ⊗ₜ[R] z) i

section Coordinates

private def coord (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (i : Fin r) : B →ₐ[R] W :=
  (((Pi.evalAlgHom W (fun _ : Fin r => W) i).comp e.toAlgHom).restrictScalars R).comp
    Algebra.TensorProduct.includeRight

private theorem val_aeval (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (z : B) (i : Fin r)
    (p : R[X]) :
    val e (aeval z p) i = (p.map (algebraMap R W)).eval (val e z i) := by
  rw [eval_map]
  exact (aeval_algHom_apply (coord e i) z p).symm

/-- A splitting extends along any further base change, preserving the coordinates. -/
private theorem extend_split (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W))
    (U : Type) [CommRing U] [Algebra R U] [Algebra W U] [IsScalarTower R W U] :
    ∃ f : (U ⊗[R] B) ≃ₐ[U] (Fin r → U), ∀ (z : B) (i : Fin r),
      val f z i = algebraMap W U (val e z i) := by
  refine ⟨(Algebra.TensorProduct.cancelBaseChange R W U U B).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) e).trans
      (Algebra.TensorProduct.piScalarRight W U U (Fin r))), fun z i => ?_⟩
  rw [val, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.piScalarRight_tmul_apply, map_one, Algebra.smul_def, mul_one]
  rfl

end Coordinates

variable [Module.Finite R B] [Module.Projective R B]

variable (R) in
/-- The norm of the universal difference in the polynomial base change of `B`. -/
@[expose] def P (z : B) : R[X] :=
  Algebra.projectiveNormTC R[X] (X ⊗ₜ[R] (1 : B) - (1 : R[X]) ⊗ₜ[R] z)

section Norms

private theorem norm_split (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (z : B) :
    algebraMap R W (Algebra.projectiveNormTC R z) = ∏ i, val e z i := by
  rw [← Algebra.projectiveNorm_baseChange_tmul, ← Algebra.projectiveNorm_eq_of_algEquiv e,
    Algebra.projectiveNorm_eq_norm, TauCeti.Algebra.norm_pi, Algebra.norm_self]
  rfl

private theorem norm_sub (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (z : B) (w : W) :
    Algebra.projectiveNormTC W (w ⊗ₜ[R] (1 : B) - (1 : W) ⊗ₜ[R] z) =
      ∏ i, (w - val e z i) := by
  have hw : e (w ⊗ₜ[R] (1 : B)) = algebraMap W (Fin r → W) w := e.commutes w
  rw [← Algebra.projectiveNorm_eq_of_algEquiv e, Algebra.projectiveNorm_eq_norm,
    TauCeti.Algebra.norm_pi, Algebra.norm_self, map_sub, hw]
  rfl

end Norms

/-- In any splitting, the norm polynomial is the product of the coordinate factors. -/
theorem map_P (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (z : B) :
    (P R z).map (algebraMap R W) = ∏ i, (X - C (val e z i)) := by
  obtain ⟨f, hf⟩ := extend_split e W[X]
  rw [P, ← mapAlg_eq_map, ← Algebra.projectiveNorm_rTensor]
  simp only [map_sub, Algebra.TensorProduct.rTensor, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, mapAlg_eq_map, map_X, Polynomial.map_one, norm_sub f, hf, algebraMap_eq]

variable (R) in
/-- The signed discriminant, using the norm of the derivative with no sign correction. -/
@[expose] def δ (z : B) : R :=
  Algebra.projectiveNormTC R (aeval z (derivative (P R z)))

section Derivative

private theorem eval_derivative_prod (x : Fin r → W) (i : Fin r) :
    (derivative (∏ j, (X - C (x j)))).eval (x i) =
      ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  rw [← Finset.mul_prod_erase _ (fun j => X - C (x j)) (Finset.mem_univ i),
    derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

end Derivative

/-- Each ordered pair of different indices contributes one coordinate difference. -/
theorem map_δ (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (z : B) :
    algebraMap R W (δ R z) =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (val e z i - val e z j) := by
  rw [δ, norm_split e]
  apply Finset.prod_congr rfl
  intro i _
  rw [val_aeval, ← derivative_map, map_P e, eval_derivative_prod]

variable [Algebra.Etale R B]

section Splitting

private theorem exists_split (hr : Module.rankAtStalk (R := R) B = r) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (_ : FaithfulSMul R T),
      Nonempty ((T ⊗[R] B) ≃ₐ[T] (Fin r → T)) := by
  obtain ⟨T, _, _, _, _, _, he⟩ :=
    TauCeti.Algebra.exists_faithfullyFlat_etale_algEquiv_pi
      (R := R) (S := B) (ι := Fin r) (by simpa only [Nat.card_fin] using hr)
  exact ⟨T, _, _, inferInstance, he⟩

end Splitting

/-- Monicity descends from the product of linear factors. -/
theorem monic_P (hr : Module.rankAtStalk (R := R) B = r) (z : B) :
    (P R z).Monic := by
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := exists_split hr
  rw [(FaithfulSMul.algebraMap_injective R T).monic_map_iff, map_P e]
  exact monic_prod_X_sub_C _ _

/-- The natural degree is the constant rank, including when the rank is zero. -/
theorem natDegree_P [Nontrivial R] (hr : Module.rankAtStalk (R := R) B = r) (z : B) :
    (P R z).natDegree = r := by
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := exists_split hr
  have hi := FaithfulSMul.algebraMap_injective R T
  have : Nontrivial T := hi.nontrivial
  rw [← natDegree_map_eq_of_injective hi, map_P e, natDegree_finsetProd_X_sub_C_eq_card,
    Finset.card_univ, Fintype.card_fin]

/-- The norm polynomial has degree equal to the rank. -/
theorem degree_P [Nontrivial R] (hr : Module.rankAtStalk (R := R) B = r) (z : B) :
    (P R z).degree = r := by
  rw [degree_eq_natDegree (monic_P hr z).ne_zero, natDegree_P hr]

/-- Each coordinate of `z` is a root after splitting, so `z` is a root over the base. -/
theorem aeval_P (hr : Module.rankAtStalk (R := R) B = r) (z : B) :
    aeval z (P R z) = 0 := by
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := exists_split hr
  apply Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective R T)
  apply e.injective
  rw [map_zero, map_zero]
  funext i
  change val e (aeval z (P R z)) i = 0
  rw [val_aeval, map_P e, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])

variable {A : Type} [CommRing A] [Algebra A R] [Algebra A B] [IsScalarTower A R B]

/-- Integrality of the split coordinates implies integrality of every coefficient. -/
theorem isIntegral_coeff_P (hr : Module.rankAtStalk (R := R) B = r) {z : B}
    (hz : IsIntegral A z) (n : ℕ) : IsIntegral A ((P R z).coeff n) := by
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := exists_split hr
  let : Algebra A T := ((algebraMap R T).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A R T)
    (FaithfulSMul.algebraMap_injective R T)).mp
  rw [IsScalarTower.toAlgHom_apply, ← coeff_map, map_P e]
  refine isIntegral_coeff_prod _ _ ?_ n
  intro i _ j
  have hi : IsIntegral A (val e z i) := hz.map (coord e i)
  simp only [coeff_sub, coeff_X, coeff_C]
  apply IsIntegral.sub
  · split
    · exact isIntegral_one
    · exact isIntegral_zero
  · split
    · exact hi
    · exact isIntegral_zero

/-- Over a relatively integrally closed base the norm polynomial lifts with its
monicity and its degree preserved. -/
theorem exists_monic_lift_P [Nontrivial R] [IsIntegrallyClosedIn A R]
    (hr : Module.rankAtStalk (R := R) B = r) {z : B} (hz : IsIntegral A z) :
    ∃ p : A[X], p.map (algebraMap A R) = P R z ∧ p.Monic ∧ p.natDegree = r := by
  have hl : P R z ∈ lifts (algebraMap A R) :=
    (lifts_iff_coeff_lifts _).mpr fun i =>
      (IsIntegrallyClosedIn.isIntegral_iff (R := A)).mp (isIntegral_coeff_P hr hz i)
  obtain ⟨p, hp, hd, hm⟩ := lifts_and_natDegree_eq_and_monic hl (monic_P hr z)
  exact ⟨p, hp, hm, hd.trans (natDegree_P hr z)⟩

end Masullo.Foundations.PrismaticSite.AOmega.Andre.Norm
