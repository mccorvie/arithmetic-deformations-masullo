module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalTangent
import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Integral normal cone of a finite chart

Complete Proposition I.2.3.3.2, pp. 66–67. The integral normal-cone
comparison provides the coefficient, edge and normal-vertex functions. -/
public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone.LineCone

open MvPolynomial
open _root_.Masullo.ADII.Affine
open ToricPresentation (blockIndex)
open TangentNerve (labelTangent diagonal reindex label coordinate value)
open scoped TensorProduct

variable (prime : ℕ) [Fact prime.Prime]
local notation "S" => Polynomial ℤ
local notation "K₀" => FractionRing S
local notation "V[" m "]" => (completeBase prime m)
local notation "t[" m "]" => (algebraMap S V[m] (cycl m))
local notation "s[" m "]" => (algebraMap S K₀ (cycl m))
@[expose] def ResidueRing (m : ℕ) [NeZero m] : Type := V[m] ⧸ Ideal.span {t[m]}
instance instResidueRing (m : ℕ) [NeZero m] : CommRing (ResidueRing prime m) :=
  inferInstanceAs (CommRing (V[m] ⧸ Ideal.span {t[m]}))
local notation "L[" m "]" => (ResidueRing prime m)
@[expose] def projection (m : ℕ) [NeZero m] : V[m] →+* L[m] := Ideal.Quotient.mk (Ideal.span {t[m]})
theorem projection_surjective (m : ℕ) [NeZero m] : Function.Surjective (projection prime m) :=
  Ideal.Quotient.mk_surjective
-- Use the same integral scalar map as the polymorphic conormal construction.
section
variable (A : _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory) (W : generatingSets A.obj)
local notation "idx(" p "," i ")" => finProdFinEquiv (p,i)
variable {n : ℕ}
/-- The integral relations are the kernel of ordinary simultaneous evaluation. -/
private theorem relations_kernel (j : ℕ) :
    relations A W j = RingHom.ker (aeval (R := ℤ) (blockValue A W j)) := by
  have h := block_kernel A W ℤ j
  have idmap : MvPolynomial.map (algebraMap ℤ ℤ) =
      RingHom.id (MvPolynomial (Fin ((j+1)*W.val.card)) ℤ) := RingHom.ext fun x => MvPolynomial.map_id x
  rw [idmap, Ideal.map_id] at h
  rw [← h]
  let u := Algebra.TensorProduct.lid ℤ A.obj
  have he : u.toAlgHom.comp
      (aeval (R := ℤ) (fun i => (1 : ℤ) ⊗ₜ[ℤ] blockValue A W j i)) =
      aeval (R := ℤ) (blockValue A W j) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.lid_tmul, Algebra.smul_def, map_one, one_mul]
  rw [← he]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_eq_zero_iff _ u.injective]

/-- The equation of an inverse pair, at an arbitrary vertex. -/
theorem inverseRelation_mem (p : Fin (n+1)) (x y : Fin W.val.card)
    (h : (W.val.equivFin.symm x).val * (W.val.equivFin.symm y).val = 1) :
    X idx(p,x) * X idx(p,y) - 1 ∈ relations A W n := by
  rw [relations_kernel, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_X,
    blockValue, blockValue, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h, sub_self]

end

attribute [local instance high] Ring.toIntAlgebra

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "P[" W "," n "," R "]" => MvPolynomial (Fin ((n+1)*Finset.card (Subtype.val W))) R

variable (A : SmoothZ) (W : generatingSets A.obj) (m : ℕ) [NeZero m]

local notation "I[" n "]" =>
  (Ideal.map (MvPolynomial.map (algebraMap ℤ L[m])) (relations A W n))
local notation "B[" n "]" => (P[W,n,L[m]] ⧸ I[n])
local notation "N[" n "]" => SymmetricAlgebra B[n] (Ideal.Cotangent I[n])
local notation "D" => (chart V[m] A W s[m])
local notation "J[" n "]" => (Ideal.span {algebraMap V[m] (PolynomialNerve.ring D n) t[m]})
local notation "Q[" n "]" => (PolynomialNerve.ring D n ⧸ J[n])
local notation "red[" n "]" => (Ideal.Quotient.mk J[n])
local notation "idx(" p "," i ")" => finProdFinEquiv (p,i)

def stageEquiv (n : ℕ) : Q[n] ≃+* N[n] := (integralEquiv_exists prime m A W n).choose

/-- The map on scalars factors through the fixed cyclotomic point. -/
theorem stageEquiv_scalar (n : ℕ) (v : V[m]) :
    stageEquiv prime A W m n (red[n] (algebraMap V[m] _ v)) = onBase A W L[m] n (C (projection prime m v)) :=
  (integralEquiv_exists prime m A W n).choose_spec.1 v

/-- A coordinate descends to the base of the normal bundle. -/
theorem stageEquiv_X (n : ℕ) (i : Fin ((n+1)*W.val.card)) :
    stageEquiv prime A W m n (red[n] ⟨X i, (D).hasX n i⟩) = onBase A W L[m] n (X i) :=
  (integralEquiv_exists prime m A W n).choose_spec.2.1 i

/-- An integral equation divided by `Φₘ` becomes its degree-one class. -/
theorem stageEquiv_divided {n : ℕ} (f : relations A W n) :
    stageEquiv prime A W m n (red[n] ⟨divided s[m] f.val,
      Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩) = equation A W L[m] f :=
  (integralEquiv_exists prime m A W n).choose_spec.2.2 f

variable {n : ℕ}

local notation "K" => (L[m] ⊗[ℤ] A.obj)
local notation "T" => (labelTangent L[m] A W)
local notation "E0" => (Fin (Finset.card (Subtype.val W)) → K)
local notation "Vel[" n "]" => ((Fin ((n)+1) → E0) ⧸ diagonal T (n))
local notation "O[" n "]" => SymmetricAlgebra K (Module.Dual K Vel[n])
/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. In every degree the
fractional chart modulo the cyclotomic parameter has coordinate ring
`Sym_K ((E^(n+1)/ΔT)ᵛ)`, using the label embedding of the tangent module. -/
def stageTangentEquiv (n : ℕ) : Q[n] ≃+* O[n] :=
  (stageEquiv prime A W m n).trans (tangentEquiv A W L[m] n)

/-- Factorization through the normal cone in the same degree. -/
theorem stageTangentEquiv_apply (z : Q[n]) :
    stageTangentEquiv prime A W m n z = tangentEquiv A W L[m] n (stageEquiv prime A W m n z) := by rfl

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. The coordinate
`Y_{p,i}` is the function `xᵢ`, independently of `p`. -/
theorem stageEquiv_label {n : ℕ} (p : Fin (n+1)) (i : Fin W.val.card) :
    stageEquiv prime A W m n (red[n] ⟨X idx(p,i), (D).hasX n _⟩) =
      algebraMap B[n] N[n] ((coefficients A W L[m] n).symm
        ((1 : L[m]) ⊗ₜ[ℤ] (W.val.equivFin.symm i).val)) := by
  rw [stageEquiv_X, ← coefficients_X A W L[m] p i, AlgEquiv.symm_apply_apply]
  rfl

/-- A vertex label gives the same element of the smooth base at every vertex. -/
theorem stageTangentEquiv_label (p : Fin (n+1)) (i : Fin W.val.card) :
    stageTangentEquiv prime A W m n (red[n] ⟨X idx(p,i), (D).hasX n _⟩) =
      algebraMap K O[n] (label L[m] A W i) := by
  rw [stageTangentEquiv_apply, stageEquiv_label, tangentEquiv_base, AlgEquiv.apply_symm_apply,
    label]

/-- The image of a divided integral relation is the linear function of its differential. -/
theorem stageTangentEquiv_divided (f : relations A W n) :
    stageTangentEquiv prime A W m n (red[n] ⟨divided s[m] f.val,
      Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩) =
      SymmetricAlgebra.ι K _ (conormalEquiv A W L[m] n (I[n].toCotangent
        ⟨MvPolynomial.map (algebraMap ℤ L[m]) f.val, Ideal.mem_map_of_mem _ f.property⟩)) := by
  rw [stageTangentEquiv_apply, stageEquiv_divided, equation, tangentEquiv_ι]

/-- Compatibility with the coefficient homomorphism of the reduced chart. -/
theorem stageTangentEquiv_scalar (j : ℕ) (v : V[m]) :
    stageTangentEquiv prime A W m j (red[j] (algebraMap V[m] _ v)) =
      algebraMap K O[j] (algebraMap L[m] K (projection prime m v)) := by
  rw [stageTangentEquiv_apply, stageEquiv_scalar, onBase, RingHom.comp_apply, tangentEquiv_base]
  exact congrArg (algebraMap K O[j]) ((coefficients A W L[m] j).commutes _)

/-- The divided displacement is the linear edge covector, integrally. -/
theorem stageTangentEquiv_edge (p q : Fin (n+1)) (i : Fin W.val.card) :
    stageTangentEquiv prime A W m n (red[n] ⟨divided s[m] (X idx(q,i) - X idx(p,i)),
      Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W p q i, rfl⟩)⟩) =
      SymmetricAlgebra.ι K _ (velocityDifference A W L[m] p q i) := by
  have h : X idx(q,i) - X idx(p,i) ∈ I[n] := by
    simpa only [map_sub, map_X] using Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℤ L[m]))
      (difference_mem A W p q i)
  rw [stageTangentEquiv_divided prime A W m ⟨_, difference_mem A W p q i⟩]
  have he : I[n].toCotangent ⟨MvPolynomial.map (algebraMap ℤ L[m]) (X idx(q,i) - X idx(p,i)),
      Ideal.mem_map_of_mem _ (difference_mem A W p q i)⟩ = I[n].toCotangent ⟨_, h⟩ := by
    apply congrArg I[n].toCotangent
    apply Subtype.ext
    exact (map_sub (MvPolynomial.map (algebraMap ℤ L[m])) _ _).trans
      (congrArg₂ (· - ·) (map_X _ _) (map_X _ _))
  rw [he]
  apply congrArg (SymmetricAlgebra.ι K _)
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal T n).mkQ_surjective z
  rw [conormalEquiv_difference, velocityDifference_mk]

/-- The gradient of the inverse-pair equation, evaluated on a vertex tuple. -/
private theorem inverseConormal (p : Fin (n+1)) (x y : Fin W.val.card)
    (h : X idx(p,x) * X idx(p,y) - 1 ∈ I[n]) (v : Fin (n+1) → E0) :
    conormalEquiv A W L[m] n (I[n].toCotangent ⟨_, h⟩) ((diagonal T n).mkQ v) =
      label L[m] A W x * v p y + label L[m] A W y * v p x := by
  rw [conormalEquiv_apply]
  let ev := (coefficients A W L[m] n).toRingEquiv.toRingHom.comp (Ideal.Quotient.mk I[n])
  let a := fun i : Fin ((n+1)*W.val.card) => Function.uncurry v (finProdFinEquiv.symm i)
  change ∑ i, ev (pderiv i (X idx(p,x) * X idx(p,y) - 1)) * a i = _
  simp only [map_sub, pderiv_one, sub_zero, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
  rw [add_comm (label L[m] A W x * v p y) (label L[m] A W y * v p x)]
  congr 1
  · rw [Finset.sum_eq_single (idx(p,x))]
    · rw [pderiv_X_self, map_one, one_mul]
      change coefficients A W L[m] n (Ideal.Quotient.mk _ (X idx(p,y))) * a idx(p,x) = _
      rw [coefficients_X, label]
      simp only [a, Equiv.symm_apply_apply, Function.uncurry_apply_pair]
    · intro j _ hj
      rw [pderiv_X_of_ne hj.symm, map_zero, zero_mul, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single (idx(p,y))]
    · rw [pderiv_X_self, map_one, mul_one]
      change coefficients A W L[m] n (Ideal.Quotient.mk _ (X idx(p,x))) * a idx(p,y) = _
      rw [coefficients_X, label]
      simp only [a, Equiv.symm_apply_apply, Function.uncurry_apply_pair]
    · intro j _ hj
      rw [pderiv_X_of_ne hj.symm, map_zero, mul_zero, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- Multiplying the divided inverse-pair equation by the inverse label
normalizes its linear covector to dy + y² dx. -/
theorem stageTangentEquiv_inverse (p : Fin (n+1)) (x y : Fin W.val.card)
    (h : (W.val.equivFin.symm x).val * (W.val.equivFin.symm y).val = 1)
    (l : Module.Dual K Vel[n])
    (hl : ∀ v : Fin (n+1) → E0, l ((diagonal T n).mkQ v) = v p y + (label L[m] A W y)^2 * v p x) :
    stageTangentEquiv prime A W m n (red[n] (⟨X idx(p,y), (D).hasX n _⟩ *
      ⟨divided s[m] (X idx(p,x) * X idx(p,y) - 1),
        Algebra.subset_adjoin (Or.inr ⟨_, inverseRelation_mem A W p x y h, rfl⟩)⟩)) =
      SymmetricAlgebra.ι K _ l := by
  have hrel := inverseRelation_mem A W p x y h
  rw [map_mul, map_mul, stageTangentEquiv_label, stageTangentEquiv_divided prime A W m ⟨_, hrel⟩,
    ← Algebra.smul_def, ← map_smul]
  have hc : X idx(p,x) * X idx(p,y) - 1 ∈ I[n] := by
    simpa only [map_sub, map_mul, map_X, map_one] using Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℤ L[m])) hrel
  have he : I[n].toCotangent ⟨MvPolynomial.map (algebraMap ℤ L[m]) (X idx(p,x) * X idx(p,y) - 1),
      Ideal.mem_map_of_mem _ hrel⟩ = I[n].toCotangent ⟨_, hc⟩ := by
    apply congrArg I[n].toCotangent
    apply Subtype.ext
    exact (map_sub (MvPolynomial.map (algebraMap ℤ L[m])) _ _).trans
      (congrArg₂ (· - ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) (map_X _ _) (map_X _ _))) (map_one _))
  rw [he]
  apply congrArg (SymmetricAlgebra.ι K _)
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := (diagonal T n).mkQ_surjective z
  rw [LinearMap.smul_apply, inverseConormal, hl, smul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc, ← pow_two]
  have hxy : label L[m] A W y * label L[m] A W x = 1 := by
    rw [mul_comm, label, label, Algebra.TensorProduct.tmul_mul_tmul, one_mul, h]
    rfl
  rw [hxy, one_mul]

/-- A label in an unreduced chart. -/
@[expose] def rawLabel (p : Fin (n+1)) (i : Fin W.val.card) : (D).ring n :=
  ⟨X idx(p,i), (D).hasX n _⟩

/-- The divided difference between any two vertices. -/
@[expose] def rawEdge (p q : Fin (n+1)) (i : Fin W.val.card) : (D).ring n :=
  ⟨divided s[m] (X idx(q,i) - X idx(p,i)),
    Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W p q i, rfl⟩)⟩

/-- The inverse-pair equation divided by the cyclotomic parameter and
scaled by the inverse label. -/
@[expose] def rawNormal (p : Fin (n+1)) (x y : Fin W.val.card)
    (h : (W.val.equivFin.symm x).val * (W.val.equivFin.symm y).val = 1) : (D).ring n :=
  rawLabel prime A W m p y * ⟨divided s[m] (X idx(p,x) * X idx(p,y) - 1),
    Algebra.subset_adjoin (Or.inr ⟨_, inverseRelation_mem A W p x y h, rfl⟩)⟩

theorem rawEdge_self (p : Fin (n+1)) (i : Fin W.val.card) : rawEdge prime A W m p p i = 0 := by
  apply Subtype.ext
  change divided s[m] (X idx(p,i) - X idx(p,i)) = 0
  rw [sub_self, divided, map_zero, mul_zero]

theorem rawEdge_add (p q r : Fin (n+1)) (i : Fin W.val.card) :
    rawEdge prime A W m p q i + rawEdge prime A W m q r i = rawEdge prime A W m p r i := by
  apply Subtype.ext
  change divided s[m] (X idx(q,i) - X idx(p,i)) + divided s[m] (X idx(r,i) - X idx(q,i)) =
    divided s[m] (X idx(r,i) - X idx(p,i))
  rw [divided, divided, divided, map_sub, map_sub, map_sub]
  ring

variable {j : ℕ}

theorem subst_rawLabel (α : Fin (n+1) → Fin (j+1)) (p : Fin (n+1)) (i : Fin W.val.card) :
    (D).subst α (rawLabel prime A W m p i) = rawLabel prime A W m (α p) i := by
  apply Subtype.ext
  rw [PolynomialNerve.subst_val]
  change rename (blockIndex α) (X idx(p,i)) = X idx(α p,i)
  rw [rename_X, blockIndex, Equiv.symm_apply_apply]

theorem subst_rawEdge (α : Fin (n+1) → Fin (j+1)) (p q : Fin (n+1)) (i : Fin W.val.card) :
    (D).subst α (rawEdge prime A W m p q i) = rawEdge prime A W m (α p) (α q) i := by
  apply Subtype.ext
  rw [PolynomialNerve.subst_val]
  change rename (blockIndex α) (divided s[m] (X idx(q,i) - X idx(p,i))) =
    divided s[m] (X idx(α q,i) - X idx(α p,i))
  rw [divided, divided, map_mul, rename_C, ← map_rename, map_sub, rename_X, rename_X]
  simp only [blockIndex, Equiv.symm_apply_apply]

theorem subst_rawNormal (α : Fin (n+1) → Fin (j+1)) (p : Fin (n+1)) (x y : Fin W.val.card)
    (h : (W.val.equivFin.symm x).val * (W.val.equivFin.symm y).val = 1) :
    (D).subst α (rawNormal prime A W m p x y h) = rawNormal prime A W m (α p) x y h := by
  rw [rawNormal, rawNormal, map_mul, subst_rawLabel]
  congr 1
  apply Subtype.ext
  rw [PolynomialNerve.subst_val]
  change rename (blockIndex α) (divided s[m] (X idx(p,x) * X idx(p,y) - 1)) =
    divided s[m] (X idx(α p,x) * X idx(α p,y) - 1)
  rw [divided, divided, map_mul, rename_C, ← map_rename, map_sub, map_mul, map_one, rename_X, rename_X]
  simp only [blockIndex, Equiv.symm_apply_apply]

instance instResidueAlgebra (m : ℕ) [NeZero m] : Algebra V[m] L[m] := (projection prime m).toAlgebra

section Tensor
open CategoryTheory

private theorem quotientTensorEquiv {R B L C : Type} [CommRing R] [CommRing B]
    [CommRing L] [CommRing C] [Algebra R B] [Algebra R L] [Algebra L C]
    (hf : Function.Surjective (algebraMap R L)) (t : R)
    (ht : RingHom.ker (algebraMap R L) = Ideal.span {t})
    (e : (B ⧸ Ideal.span {algebraMap R B t}) ≃+* C)
    (he : ∀ v, e (Ideal.Quotient.mk _ (algebraMap R B v)) = algebraMap L C (algebraMap R L v)) :
    ∃ e' : (L ⊗[R] B) ≃ₐ[L] C, ∀ x : B, e' ((1 : L) ⊗ₜ[R] x) = e (Ideal.Quotient.mk _ x) := by
  let I := RingHom.ker (algebraMap R L)
  let J := Ideal.span {algebraMap R B t}
  have hJ : J = I.map (algebraMap R B) := by rw [show I = Ideal.span {t} from ht, Ideal.map_span, Set.image_singleton]
  let h : (R ⧸ I) ≃ₐ[R] L := AlgEquiv.ofCommutes (RingHom.quotientKerEquivOfSurjective hf) (fun _ => rfl)
  let d := ((Ideal.quotEquivOfEq hJ).trans
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toRingEquiv).trans
        (Algebra.TensorProduct.congr h (AlgEquiv.refl : B ≃ₐ[R] B)).toRingEquiv
  have hd (x : B) : d (Ideal.Quotient.mk J x) = (1 : L) ⊗ₜ[R] x := by
    change Algebra.TensorProduct.congr h (AlgEquiv.refl : B ≃ₐ[R] B)
      ((1 : R ⧸ I) ⊗ₜ[R] x) = _
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  let E' := d.symm.trans e
  have hE (l : L) : E' (algebraMap L (L ⊗[R] B) l) = algebraMap L C l := by
    obtain ⟨r, rfl⟩ := hf l
    have hr : algebraMap L (L ⊗[R] B) (algebraMap R L r) = (1 : L) ⊗ₜ[R] (algebraMap R B r) :=
      Algebra.TensorProduct.tmul_one_eq_one_tmul (A := L) (B := B) r
    rw [hr, ← hd]
    exact (congrArg e (d.symm_apply_apply _)).trans (he r)
  refine ⟨AlgEquiv.ofCommutes E' hE, fun x => ?_⟩
  change E' ((1 : L) ⊗ₜ[R] x) = _
  rw [← hd]
  exact congrArg e (d.symm_apply_apply _)

/-- The quotient computation identifies the actual termwise extension with
its tangent coordinate algebra over the cyclotomic residue ring. -/
def tensorEquiv (j : ℕ) : (L[m] ⊗[V[m]] ((D).ring j)) ≃ₐ[L[m]] O[j] :=
  (quotientTensorEquiv (projection_surjective prime m) t[m]
    Ideal.mk_ker (stageTangentEquiv prime A W m j) (stageTangentEquiv_scalar prime A W m j)).choose

theorem tensorEquiv_tmul (j : ℕ) (x : (D).ring j) :
    tensorEquiv prime A W m j ((1 : L[m]) ⊗ₜ[V[m]] x) = stageTangentEquiv prime A W m j (red[j] x) :=
  (quotientTensorEquiv (projection_surjective prime m) t[m]
    Ideal.mk_ker (stageTangentEquiv prime A W m j) (stageTangentEquiv_scalar prime A W m j)).choose_spec x

end Tensor
end Masullo.ADII.Hab.PowerDescent.NormalCone.LineCone

namespace Masullo.Complete.Globalisation.LineDescent
open scoped TensorProduct
open MvPolynomial

section
variable {R S B D : Type} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra R S] [Algebra R B] [Algebra S D] (e : (S ⊗[R] B) ≃ₐ[S] D) (σ : Type)

/-- Base change of an ordinary polynomial algebra along a given coefficient equivalence. -/
def tensorPolyEquiv : (S ⊗[R] MvPolynomial σ B) ≃ₐ[S] MvPolynomial σ D :=
  MvPolynomial.rTensorAlgEquiv.trans (MvPolynomial.mapAlgEquiv σ e)

theorem tensorPolyEquiv_C (b : B) : tensorPolyEquiv e σ ((1 : S) ⊗ₜ[R] C b) = C (e (1 ⊗ₜ[R] b)) := by
  classical
  rw [tensorPolyEquiv, AlgEquiv.trans_apply, MvPolynomial.mapAlgEquiv_apply]
  have h : MvPolynomial.rTensorAlgEquiv ((1 : S) ⊗ₜ[R] (C b : MvPolynomial σ B)) = C ((1 : S) ⊗ₜ[R] b) := by
    ext d
    rw [coeff_rTensorAlgEquiv_tmul, coeff_C, coeff_C]
    split <;> simp only [TensorProduct.tmul_zero]
  rw [h, map_C]
  rfl

theorem tensorPolyEquiv_X (i : σ) : tensorPolyEquiv e σ ((1 : S) ⊗ₜ[R] (MvPolynomial.X i : MvPolynomial σ B)) = MvPolynomial.X i := by
  rw [tensorPolyEquiv, AlgEquiv.trans_apply, MvPolynomial.mapAlgEquiv_apply]
  have h : MvPolynomial.rTensorAlgEquiv ((1 : S) ⊗ₜ[R] (MvPolynomial.X i : MvPolynomial σ B)) = MvPolynomial.X i := by
    classical
    ext d
    rw [coeff_rTensorAlgEquiv_tmul, coeff_X, coeff_X]
    split
    · rfl
    · rw [TensorProduct.tmul_zero]
  rw [h, map_X]

end

section
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (M : Type) [AddCommMonoid M]

/-- Scalar extension for the coefficient polynomial or Laurent polynomial algebra. -/
def tensorMonoidEquiv : (S ⊗[R] AddMonoidAlgebra R M) ≃ₐ[S] AddMonoidAlgebra S M :=
  AddMonoidAlgebra.scalarTensorEquiv R S

theorem tensorMonoidEquiv_single (m : M) : tensorMonoidEquiv R S M ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single m 1) =
    AddMonoidAlgebra.single m 1 := by
  apply (tensorMonoidEquiv R S M).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  exact (AddMonoidAlgebra.scalarTensorEquiv_symm_single (R := R) (A := S) m 1).symm

end
section DoubleTensor
open Masullo.ADII.Hab.PowerDescent.NormalCone
open Masullo.ADII.Hab.PowerDescent.NormalCone.LineCone
variable (prime m : ℕ) [Fact prime.Prime] [NeZero m]
variable (k : Type) [CommRing k] [Algebra (ResidueRing prime m) k]
local notation "U" => (completeBase prime m)
local notation "L" => (ResidueRing prime m)
variable {B C : Type} [CommRing B] [CommRing C]
  [Algebra (completeBase prime m) B] [Algebra (completeBase prime m) C]
local notation "F[" A "]" => (k ⊗[L] (L ⊗[U] A))

/-- A map of normal algebras, extended through the two ordinary coefficient rings. -/
def doubleMap (f : B →ₐ[U] C) : F[B] →ₐ[k] F[C] :=
  Algebra.TensorProduct.map (AlgHom.id k k) (Algebra.TensorProduct.map (AlgHom.id L L) f)

/-- The pure inclusion of an integral chart in its ordinary scalar extension. -/
@[expose] def doublePure (x : B) : F[B] := (1 : k) ⊗ₜ[L] ((1 : L) ⊗ₜ[U] x)

theorem doubleMap_pure (f : B →ₐ[U] C) (x : B) :
    doubleMap prime m k f (doublePure prime m k x) = doublePure prime m k (f x) := by
  simp only [doubleMap, doublePure, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- Inclusion of the unreduced normal algebra in its two scalar extensions. -/
def doublePureHom : B →+* F[B] :=
  Algebra.TensorProduct.includeRight.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

theorem doublePureHom_apply (x : B) : doublePureHom prime m k x = doublePure prime m k x := by rfl

theorem doublePure_zero : doublePure prime m k (0 : B) = 0 := by
  rw [← doublePureHom_apply, map_zero]

theorem doublePure_add (x y : B) : doublePure prime m k (x + y) = doublePure prime m k x + doublePure prime m k y := by
  rw [← doublePureHom_apply, map_add, doublePureHom_apply, doublePureHom_apply]

theorem doubleMap_tmul (f : B →ₐ[U] C) (c : k) (l : L) (x : B) :
    doubleMap prime m k f (c ⊗ₜ[L] (l ⊗ₜ[U] x)) = c ⊗ₜ[L] (l ⊗ₜ[U] f x) := by
  simp only [doubleMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

end DoubleTensor

end Masullo.Complete.Globalisation.LineDescent
