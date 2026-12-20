module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_LineCone
import Masullo.PartI.Chapter2.Globalisation.Topologies_LineFrame
public import Mathlib.Algebra.Polynomial.Laurent

/-! # Polynomial coordinates of the finite normal algebras

Complete Proposition I.2.3.3.2, pp. 66–67. The coordinate equivalences
send every divided increment and inverted label to its indicated polynomial,
and commute with the second scalar extension. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation.LineDescent
open Masullo.ADII.Hab
open Masullo.ADII.Hab.PowerDescent Masullo.ADII.Hab.PowerDescent.NormalCone
open Masullo.ADII.Hab.PowerDescent.NormalCone.LineCone
open Masullo.ADII.Hab.TangentNerve
open Masullo.ADII.Affine
open MvPolynomial
open scoped TensorProduct

attribute [local instance high] Ring.toIntAlgebra
variable (prime m : ℕ) [Fact prime.Prime] [NeZero m]
variable (A : smoothRings.FullSubcategory) (W : generatingSets A.obj)
local notation "U" => (completeBase prime m)
local notation "L" => (ResidueRing prime m)
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "D" => (chart U A W (algebraMap (_root_.Polynomial ℤ) (FractionRing (_root_.Polynomial ℤ)) (cycl m)))
local notation "s" => (algebraMap (_root_.Polynomial ℤ) (FractionRing (_root_.Polynomial ℤ)) (cycl m))
local notation "idx(" p "," i ")" => finProdFinEquiv (p,i)
local notation "Tg" => labelTangent L A W
local notation "R[" n "]" => (L ⊗[U] (PolynomialNerve.ring D n))
variable (x : Fin W.val.card)

section Polynomial

private def polyFrame (x : Fin W.val.card) (hx : ∀ a : Fin W.val.card, a = x)
    (e : K ≃ₐ[L] _root_.Polynomial L) (hX : e (label L A W x) = Polynomial.X) (n : ℕ) :=
  lineFrame Tg n (singleLabelFrame L A W x hx) (polynomialLabel_surjective L A W x hx e hX)

/-- The normal chart of a single polynomial label is a polynomial algebra
in its successive increments. -/
def polynomialTermEquiv (x : Fin W.val.card) (hx : ∀ a : Fin W.val.card, a = x)
    (e : K ≃ₐ[L] _root_.Polynomial L) (hX : e (label L A W x) = Polynomial.X) (n : ℕ) : R[n] ≃ₐ[L] MvPolynomial (Fin n) (_root_.Polynomial L) :=
  (tensorEquiv prime A W m n).trans
    (((polynomialFrame (polyFrame prime m A W x hx e hX n)).restrictScalars L).trans
      (MvPolynomial.mapAlgEquiv (Fin n) e))

theorem polynomialTermEquiv_label (hx : ∀ a : Fin W.val.card, a = x) (e : K ≃ₐ[L] _root_.Polynomial L)
    (hX : e (label L A W x) = Polynomial.X) {n : ℕ} (p : Fin (n+1)) :
    polynomialTermEquiv prime m A W x hx e hX n ((1 : L) ⊗ₜ[U] ⟨X idx(p,x), (D).hasX n _⟩) =
      C Polynomial.X := by
  rw [polynomialTermEquiv, AlgEquiv.trans_apply, tensorEquiv_tmul, LineCone.stageTangentEquiv_label, AlgEquiv.trans_apply,
    AlgEquiv.restrictScalars_apply, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapAlgEquiv_apply,
    map_C]
  exact congrArg C hX

theorem polynomialTermEquiv_edge (hx : ∀ a : Fin W.val.card, a = x) (e : K ≃ₐ[L] _root_.Polynomial L)
    (hX : e (label L A W x) = Polynomial.X) {n : ℕ} (a : Fin n) :
    polynomialTermEquiv prime m A W x hx e hX n ((1 : L) ⊗ₜ[U]
      ⟨divided s (X idx(a.succ,x) - X idx(a.castSucc,x)),
        Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W a.castSucc a.succ x, rfl⟩)⟩) = X a := by
  rw [polynomialTermEquiv, AlgEquiv.trans_apply, tensorEquiv_tmul, LineCone.stageTangentEquiv_edge, AlgEquiv.trans_apply,
    AlgEquiv.restrictScalars_apply]
  let l := polyFrame prime m A W x hx e hX n
  have h : (LinearMap.proj a).comp l.toLinearMap = velocityDifference A W L a.castSucc a.succ x := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := (diagonal Tg n).mkQ_surjective z
    rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, velocityDifference_mk]
    exact (lineFrame_edge Tg n (singleLabelFrame L A W x hx) (polynomialLabel_surjective L A W x hx e hX) a v).trans
      (congrArg₂ (· - ·) (singleLabelFrame_apply L A W x hx (v a.succ))
        (singleLabelFrame_apply L A W x hx (v a.castSucc)))
  have h' := polynomialFrame_symm_X l a
  rw [h] at h'
  change MvPolynomial.mapAlgEquiv _ e (polynomialFrame l _) = _
  rw [← h', AlgEquiv.apply_symm_apply, MvPolynomial.mapAlgEquiv_apply, map_X]

end Polynomial

section Laurent
variable (y : Fin W.val.card)

private def torusFrame (x y : Fin W.val.card) (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) (n : ℕ) :=
  lineNormalFrame Tg n (inverseLabelFrame L A W x y hxy hcover)
    (inverseLabel_tangent L A W x y hxy hcover e hX hY)

/-- The inverse-pair presentation has one extra normal parameter per
vertex, in addition to the successive increments of the first label. -/
def torusTermEquiv (x y : Fin W.val.card) (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) (n : ℕ) : R[n] ≃ₐ[L] MvPolynomial (Fin (n+1)) (MvPolynomial (Fin n) (LaurentPolynomial L)) :=
  (tensorEquiv prime A W m n).trans
    (((polynomialFrame (torusFrame prime m A W x y hxy hcover e hX hY n)).restrictScalars L).trans
      ((MvPolynomial.mapAlgEquiv (Fin (n+1) ⊕ Fin n) e).trans
        ((MvPolynomial.sumAlgEquiv (LaurentPolynomial L) (Fin (n+1)) (Fin n)).restrictScalars L)))

theorem torusTermEquiv_label (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) {n : ℕ} (p : Fin (n+1)) (j : Fin W.val.card) :
    torusTermEquiv prime m A W x y hxy hcover e hX hY n ((1 : L) ⊗ₜ[U] ⟨X idx(p,j), (D).hasX n _⟩) =
      C (C (e (label L A W j))) := by
  rw [torusTermEquiv, AlgEquiv.trans_apply, tensorEquiv_tmul, LineCone.stageTangentEquiv_label, AlgEquiv.trans_apply,
    AlgEquiv.restrictScalars_apply, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, AlgEquiv.trans_apply,
    MvPolynomial.mapAlgEquiv_apply, map_C, AlgEquiv.restrictScalars_apply,
    MvPolynomial.sumAlgEquiv_C_inl]
  rfl

theorem torusTermEquiv_edge (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) {n : ℕ} (a : Fin n) :
    torusTermEquiv prime m A W x y hxy hcover e hX hY n ((1 : L) ⊗ₜ[U]
      ⟨divided s (X idx(a.succ,x) - X idx(a.castSucc,x)),
        Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W a.castSucc a.succ x, rfl⟩)⟩) = C (X a) := by
  rw [torusTermEquiv, AlgEquiv.trans_apply, tensorEquiv_tmul, LineCone.stageTangentEquiv_edge, AlgEquiv.trans_apply,
    AlgEquiv.restrictScalars_apply]
  let l := torusFrame prime m A W x y hxy hcover e hX hY n
  have h : (LinearMap.proj (Sum.inr a)).comp l.toLinearMap = velocityDifference A W L a.castSucc a.succ x := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := (diagonal Tg n).mkQ_surjective z
    rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, velocityDifference_mk]
    exact (lineNormalFrame_edge Tg n (inverseLabelFrame L A W x y hxy hcover)
      (inverseLabel_tangent L A W x y hxy hcover e hX hY) a v).trans
      (congrArg₂ (· - ·) (inverseLabelFrame_fst L A W x y hxy hcover (v a.succ))
        (inverseLabelFrame_fst L A W x y hxy hcover (v a.castSucc)))
  have h' := polynomialFrame_symm_X l (Sum.inr a)
  rw [h] at h'
  change ((MvPolynomial.mapAlgEquiv _ e).trans ((MvPolynomial.sumAlgEquiv _ _ _).restrictScalars L))
    (polynomialFrame l _) = _
  rw [← h', AlgEquiv.apply_symm_apply, AlgEquiv.trans_apply, MvPolynomial.mapAlgEquiv_apply,
    map_X, AlgEquiv.restrictScalars_apply, MvPolynomial.sumAlgEquiv_X_inr]

theorem torusTermEquiv_normal (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) {n : ℕ} (p : Fin (n+1))
    (h : (W.val.equivFin.symm x).val * (W.val.equivFin.symm y).val = 1) :
    torusTermEquiv prime m A W x y hxy hcover e hX hY n ((1 : L) ⊗ₜ[U]
      (⟨X idx(p,y), (D).hasX n _⟩ * ⟨divided s (X idx(p,x) * X idx(p,y) - 1),
        Algebra.subset_adjoin (Or.inr ⟨_, inverseRelation_mem A W p x y h, rfl⟩)⟩)) = X p := by
  let l := torusFrame prime m A W x y hxy hcover e hX hY n
  let cov := (LinearMap.proj (Sum.inl p)).comp l.toLinearMap
  have hc (v : Fin (n+1) → Fin W.val.card → K) : cov ((diagonal Tg n).mkQ v) =
      v p y + (label L A W y)^2 * v p x :=
    (lineNormalFrame_normal Tg n (inverseLabelFrame L A W x y hxy hcover)
      (inverseLabel_tangent L A W x y hxy hcover e hX hY) p v).trans
      (inverseLabelFrame_snd L A W x y hxy hcover (v p))
  rw [torusTermEquiv, AlgEquiv.trans_apply, tensorEquiv_tmul, stageTangentEquiv_inverse prime A W m p x y h cov hc,
    AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
  have h' := polynomialFrame_symm_X l (Sum.inl p)
  change ((MvPolynomial.mapAlgEquiv _ e).trans ((MvPolynomial.sumAlgEquiv _ _ _).restrictScalars L))
    (polynomialFrame l _) = _
  rw [← h', AlgEquiv.apply_symm_apply, AlgEquiv.trans_apply, MvPolynomial.mapAlgEquiv_apply,
    map_X, AlgEquiv.restrictScalars_apply, MvPolynomial.sumAlgEquiv_X_inl]

/-- The increment of the inverse label is the sum of the derivative term
and the difference of the two normal vertices. -/
theorem torusTermEquiv_inverse_edge (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) {n : ℕ} (a : Fin n) :
    torusTermEquiv prime m A W x y hxy hcover e hX hY n ((1 : L) ⊗ₜ[U]
      ⟨divided s (X idx(a.succ,y) - X idx(a.castSucc,y)),
        Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W a.castSucc a.succ y, rfl⟩)⟩) =
      X a.succ - X a.castSucc - C (C (LaurentPolynomial.T (-2) : LaurentPolynomial L) * X a) := by
  let l := torusFrame prime m A W x y hxy hcover e hX hY n
  let cov := fun j : Fin (n+1) ⊕ Fin n => (LinearMap.proj j).comp l.toLinearMap
  have h : velocityDifference A W L a.castSucc a.succ y =
      cov (Sum.inl a.succ) - cov (Sum.inl a.castSucc) - (label L A W y)^2 • cov (Sum.inr a) := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := (diagonal Tg n).mkQ_surjective z
    simp only [cov, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, velocityDifference_mk, smul_eq_mul]
    change v a.succ y - v a.castSucc y =
      l ((diagonal Tg n).mkQ v) (Sum.inl a.succ) - l ((diagonal Tg n).mkQ v) (Sum.inl a.castSucc) -
      (label L A W y)^2 * l ((diagonal Tg n).mkQ v) (Sum.inr a)
    have he (p : Fin (n+1)) : l ((diagonal Tg n).mkQ v) (Sum.inl p) = v p y + (label L A W y)^2 * v p x := by
      exact (lineNormalFrame_normal Tg n (inverseLabelFrame L A W x y hxy hcover)
        (inverseLabel_tangent L A W x y hxy hcover e hX hY) p v).trans (inverseLabelFrame_snd L A W x y hxy hcover (v p))
    have hd : l ((diagonal Tg n).mkQ v) (Sum.inr a) = v a.succ x - v a.castSucc x := by
      exact (lineNormalFrame_edge Tg n (inverseLabelFrame L A W x y hxy hcover)
        (inverseLabel_tangent L A W x y hxy hcover e hX hY) a v).trans (congrArg₂ (· - ·)
          (inverseLabelFrame_fst L A W x y hxy hcover (v a.succ)) (inverseLabelFrame_fst L A W x y hxy hcover (v a.castSucc)))
    rw [he, he, hd]
    ring
  let F := ((polynomialFrame l).restrictScalars L).trans
    ((MvPolynomial.mapAlgEquiv (Fin (n+1) ⊕ Fin n) e).trans
      ((MvPolynomial.sumAlgEquiv (LaurentPolynomial L) (Fin (n+1)) (Fin n)).restrictScalars L))
  have hF (j : Fin (n+1) ⊕ Fin n) : F (SymmetricAlgebra.ι K _ (cov j)) =
      MvPolynomial.sumAlgEquiv (LaurentPolynomial L) (Fin (n+1)) (Fin n) (X j) := by
    have h' := polynomialFrame_symm_X l j
    change (polynomialFrame l).symm (X j) = SymmetricAlgebra.ι K _ (cov j) at h'
    rw [← h']
    simp only [F, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.apply_symm_apply,
      MvPolynomial.mapAlgEquiv_apply, map_X]
  have hK (r : K) : F (algebraMap K _ r) = C (C (e r)) := by
    simp only [F, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapAlgEquiv_apply, map_C,
      MvPolynomial.sumAlgEquiv_C_inl]
    rfl
  change F (tensorEquiv prime A W m n _) = _
  rw [tensorEquiv_tmul, LineCone.stageTangentEquiv_edge, h, map_sub, map_sub, map_smul, Algebra.smul_def,
    map_sub, map_sub, map_mul, hF, hF, hF, hK, MvPolynomial.sumAlgEquiv_X_inl,
    MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr, ← map_mul,
    map_pow, hY, pow_two, ← LaurentPolynomial.T_add, show (-1 : ℤ) + -1 = -2 by decide]

end Laurent
section Specialization
variable (k : Type) [CommRing k] [Algebra (ResidueRing prime m) k]
local notation "F[" n "]" => (k ⊗[L] R[n])

/-- The line coordinates after the second scalar extension. -/
def polynomialSpecialEquiv (x : Fin W.val.card) (hx : ∀ a : Fin W.val.card, a = x)
    (e : K ≃ₐ[L] _root_.Polynomial L) (hX : e (label L A W x) = Polynomial.X) (n : ℕ) :
    F[n] ≃ₐ[k] MvPolynomial (Fin n) (_root_.Polynomial k) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k)
    (polynomialTermEquiv prime m A W x hx e hX n)).trans
      (tensorPolyEquiv (tensorMonoidEquiv L k ℕ) (Fin n))

theorem polynomialSpecialEquiv_label (hx : ∀ a : Fin W.val.card, a = x)
    (e : K ≃ₐ[L] _root_.Polynomial L) (hX : e (label L A W x) = Polynomial.X) {n : ℕ} (p : Fin (n+1)) :
    polynomialSpecialEquiv prime m A W k x hx e hX n ((1 : k) ⊗ₜ[L]
      ((1 : L) ⊗ₜ[U] rawLabel prime A W m p x)) = C Polynomial.X := by
  rw [polynomialSpecialEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one]
  change tensorPolyEquiv (tensorMonoidEquiv L k ℕ) _ ((1 : k) ⊗ₜ[L]
    polynomialTermEquiv prime m A W x hx e hX n ((1 : L) ⊗ₜ[U] rawLabel prime A W m p x)) = _
  rw [rawLabel, polynomialTermEquiv_label, tensorPolyEquiv_C]
  exact congrArg C (tensorMonoidEquiv_single L k ℕ 1)

theorem polynomialSpecialEquiv_edge (hx : ∀ a : Fin W.val.card, a = x)
    (e : K ≃ₐ[L] _root_.Polynomial L) (hX : e (label L A W x) = Polynomial.X) {n : ℕ} (a : Fin n) :
    polynomialSpecialEquiv prime m A W k x hx e hX n ((1 : k) ⊗ₜ[L]
      ((1 : L) ⊗ₜ[U] rawEdge prime A W m a.castSucc a.succ x)) = X a := by
  rw [polynomialSpecialEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one]
  change tensorPolyEquiv (tensorMonoidEquiv L k ℕ) _ ((1 : k) ⊗ₜ[L]
    polynomialTermEquiv prime m A W x hx e hX n ((1 : L) ⊗ₜ[U] rawEdge prime A W m a.castSucc a.succ x)) = _
  rw [rawEdge, polynomialTermEquiv_edge, tensorPolyEquiv_X]

/-- The inverse-pair coordinates after the second scalar extension. -/
def torusSpecialEquiv (x y : Fin W.val.card) (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) (n : ℕ) :
    F[n] ≃ₐ[k] MvPolynomial (Fin (n+1)) (MvPolynomial (Fin n) (LaurentPolynomial k)) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k)
    (torusTermEquiv prime m A W x y hxy hcover e hX hY n)).trans
      (tensorPolyEquiv (tensorPolyEquiv (tensorMonoidEquiv L k ℤ) (Fin n)) (Fin (n+1)))

variable (y : Fin W.val.card)

theorem torusSpecialEquiv_label (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) {n : ℕ} (p : Fin (n+1)) (j : Fin W.val.card) (r : ℤ)
    (hj : e (label L A W j) = LaurentPolynomial.T r) :
    torusSpecialEquiv prime m A W k x y hxy hcover e hX hY n ((1 : k) ⊗ₜ[L]
      ((1 : L) ⊗ₜ[U] rawLabel prime A W m p j)) = C (C (LaurentPolynomial.T r)) := by
  rw [torusSpecialEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one]
  change tensorPolyEquiv (tensorPolyEquiv (tensorMonoidEquiv L k ℤ) _) _ ((1 : k) ⊗ₜ[L]
    torusTermEquiv prime m A W x y hxy hcover e hX hY n ((1 : L) ⊗ₜ[U] rawLabel prime A W m p j)) = _
  rw [rawLabel, torusTermEquiv_label, hj, tensorPolyEquiv_C, tensorPolyEquiv_C]
  exact congrArg (C ∘ C) (tensorMonoidEquiv_single L k ℤ r)

theorem torusSpecialEquiv_edge (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) {n : ℕ} (a : Fin n) :
    torusSpecialEquiv prime m A W k x y hxy hcover e hX hY n ((1 : k) ⊗ₜ[L]
      ((1 : L) ⊗ₜ[U] rawEdge prime A W m a.castSucc a.succ x)) = C (X a) := by
  rw [torusSpecialEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one]
  change tensorPolyEquiv (tensorPolyEquiv (tensorMonoidEquiv L k ℤ) _) _ ((1 : k) ⊗ₜ[L]
    torusTermEquiv prime m A W x y hxy hcover e hX hY n ((1 : L) ⊗ₜ[U] rawEdge prime A W m a.castSucc a.succ x)) = _
  rw [rawEdge, torusTermEquiv_edge, tensorPolyEquiv_C, tensorPolyEquiv_X]

theorem torusSpecialEquiv_normal (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) {n : ℕ} (p : Fin (n+1))
    (h : (W.val.equivFin.symm x).val * (W.val.equivFin.symm y).val = 1) :
    torusSpecialEquiv prime m A W k x y hxy hcover e hX hY n ((1 : k) ⊗ₜ[L]
      ((1 : L) ⊗ₜ[U] rawNormal prime A W m p x y h)) = X p := by
  rw [torusSpecialEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one]
  change tensorPolyEquiv (tensorPolyEquiv (tensorMonoidEquiv L k ℤ) _) _ ((1 : k) ⊗ₜ[L]
    torusTermEquiv prime m A W x y hxy hcover e hX hY n ((1 : L) ⊗ₜ[U] rawNormal prime A W m p x y h)) = _
  rw [rawNormal, rawLabel, torusTermEquiv_normal prime m A W x y hxy hcover e hX hY p h, tensorPolyEquiv_X]

theorem torusSpecialEquiv_inverse_edge (hxy : x ≠ y) (hcover : ∀ a : Fin W.val.card, a = x ∨ a = y)
    (e : K ≃ₐ[L] LaurentPolynomial L) (hX : e (label L A W x) = LaurentPolynomial.T 1)
    (hY : e (label L A W y) = LaurentPolynomial.T (-1)) (h2 : (2 : k) = 0) {n : ℕ} (a : Fin n) :
    torusSpecialEquiv prime m A W k x y hxy hcover e hX hY n ((1 : k) ⊗ₜ[L]
      ((1 : L) ⊗ₜ[U] rawEdge prime A W m a.castSucc a.succ y)) =
      C (C (LaurentPolynomial.T (-2) : LaurentPolynomial k) * X a) + X a.succ - X a.castSucc := by
  rw [torusSpecialEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one]
  change tensorPolyEquiv (tensorPolyEquiv (tensorMonoidEquiv L k ℤ) _) _ ((1 : k) ⊗ₜ[L]
    torusTermEquiv prime m A W x y hxy hcover e hX hY n ((1 : L) ⊗ₜ[U] rawEdge prime A W m a.castSucc a.succ y)) = _
  rw [rawEdge, torusTermEquiv_inverse_edge, TensorProduct.tmul_sub, TensorProduct.tmul_sub,
    map_sub, map_sub, tensorPolyEquiv_X, tensorPolyEquiv_X, tensorPolyEquiv_C]
  have hmul : (1 : k) ⊗ₜ[L] (C (LaurentPolynomial.T (-2) : LaurentPolynomial L) * X a) =
      ((1 : k) ⊗ₜ[L] (C (LaurentPolynomial.T (-2) : LaurentPolynomial L))) * ((1 : k) ⊗ₜ[L] X a) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [hmul, map_mul, tensorPolyEquiv_C, tensorPolyEquiv_X]
  have ht : tensorMonoidEquiv L k ℤ ((1 : k) ⊗ₜ[L] (LaurentPolynomial.T (-2) : LaurentPolynomial L)) =
      LaurentPolynomial.T (-2) := tensorMonoidEquiv_single L k ℤ (-2)
  rw [ht]
  have hneg (b : MvPolynomial (Fin (n+1)) (MvPolynomial (Fin n) (LaurentPolynomial k))) : -b = b := by
    have he : (2 : MvPolynomial (Fin (n+1)) (MvPolynomial (Fin n) (LaurentPolynomial k))) = 0 := by
      rw [← map_ofNat (algebraMap k _) 2, h2, map_zero]
    apply neg_eq_of_add_eq_zero_left
    rw [← two_mul, he, zero_mul]
  rw [sub_eq_add_neg, hneg]
  abel

end Specialization
end Masullo.Complete.Globalisation.LineDescent
