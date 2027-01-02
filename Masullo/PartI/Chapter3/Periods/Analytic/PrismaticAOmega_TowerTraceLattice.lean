module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Retract
public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffine
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Finite
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Completing a lattice with a bounded trace dual system

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10, pp. 36–37,
and SchPS Theorem 7.9(iii), p. 42. We work algebraically with the given
dual identity before completion. The same bound controls approximation
in the completed lattice and the inverse to generic base change.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open KummerTorus TensorProduct
open scoped nonZeroDivisors

namespace Lattice

section Tensor

variable {R B T D : Type} [CommRing R] [CommRing B] [CommRing T] [CommRing D]
    [Algebra R B] [Algebra R T] [Algebra T D]

private theorem tensor_dual (p N : ℕ) (j : B →+* D) (l : D →ₗ[T] T) (r : B →+ R)
    (hl : ∀ b, l (j b) = algebraMap R T (r b)) {n : ℕ} (u v : Fin n → B)
    (h : ∀ b, ∑ i, algebraMap R B (r (v i * b)) * u i = (p : B) ^ N * b) (b : B) :
    (∑ i, l (j (v i) * j b) ⊗ₜ[R] u i) = (p : T) ^ N • (1 ⊗ₜ[R] b) := by
  have move (a : R) (x : B) :
      algebraMap R T a ⊗ₜ[R] x = (1 : T) ⊗ₜ[R] (algebraMap R B a * x) := by
    simpa only [Algebra.smul_def, mul_one] using smul_tmul (R := R) a (1 : T) x
  simp only [← map_mul j, hl, move, ← tmul_sum, h, smul_tmul', smul_eq_mul, mul_one]
  simpa only [map_pow, map_natCast] using (move ((p : R) ^ N) b).symm

private theorem tensor_iso (p N : ℕ) (hp : IsUnit ((p : T) ^ N)) (j : B →+* D)
    (hj : ∀ a, j (algebraMap R B a) = algebraMap T D (algebraMap R T a))
    (l : D →ₗ[T] T) {n : ℕ} (u v : Fin n → B)
    (left : ∀ b, (∑ i, l (j (v i) * j b) ⊗ₜ[R] u i) = (p : T) ^ N • (1 ⊗ₜ[R] b))
    (right : ∀ z, ∑ i, algebraMap T D (l (j (v i) * z)) * j (u i) = (p : D) ^ N * z) :
    ∃ e : T ⊗[R] B ≃ₐ[T] D, (∀ a b, e (a ⊗ₜ[R] b) = algebraMap T D a * j b) ∧
      ∀ z, e.symm z = Ring.inverse ((p : T) ^ N) • ∑ i, l (j (v i) * z) ⊗ₜ[R] u i := by
  let := ((algebraMap T D).comp (algebraMap R T)).toAlgebra
  have : IsScalarTower R T D := IsScalarTower.of_algebraMap_eq' rfl
  let g : B →ₐ[R] D := { j with commutes' := hj }
  let F : T ⊗[R] B →ₐ[T] D := Algebra.TensorProduct.lift (Algebra.ofId T D) g
    (fun _ _ ↦ Commute.all _ _)
  have Fpure (a : T) (b : B) : F (a ⊗ₜ[R] b) = algebraMap T D a * j b :=
    Algebra.TensorProduct.lift_tmul ..
  let G (z : D) := Ring.inverse ((p : T) ^ N) • ∑ i, l (j (v i) * z) ⊗ₜ[R] u i
  have hGF : Function.LeftInverse G F := by
    intro x
    induction x with
    | add x y hx hy =>
      simp only [G, map_add, mul_add, add_tmul, Finset.sum_add_distrib, smul_add] at hx hy ⊢
      rw [hx, hy]
    | tmul a b =>
      have aux (i : Fin n) : l (j (v i) * (algebraMap T D a * j b)) ⊗ₜ[R] u i =
          a • (l (j (v i) * j b) ⊗ₜ[R] u i) := by
        rw [mul_left_comm, ← Algebra.smul_def, map_smul, smul_tmul']
      simp only [G, Fpure, aux, ← Finset.smul_sum, left]
      rw [smul_comm, ← mul_smul (Ring.inverse ((p : T) ^ N)), Ring.inverse_mul_cancel _ hp,
        one_smul, smul_tmul', smul_eq_mul, mul_one]
  have hFG : Function.RightInverse G F := by
    intro z
    simp only [G, map_smul, map_sum, Fpure, right]
    rw [← map_natCast (algebraMap T D) p, ← map_pow, ← Algebra.smul_def,
      ← mul_smul, Ring.inverse_mul_cancel _ hp, one_smul]
  let e := AlgEquiv.ofBijective F ⟨hGF.injective, hFG.surjective⟩
  exact ⟨e, Fpure, fun z ↦ e.injective ((e.apply_symm_apply z).trans (hFG z).symm)⟩

private theorem transfer (e : T ⊗[R] B ≃ₐ[T] D) [Module.Finite R B] [Algebra.Etale R B] :
    Module.Finite T D ∧ Algebra.Etale T D ∧ (FaithfulSMul R B → FaithfulSMul T D) := by
  refine ⟨Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e, fun hf ↦ ?_⟩
  have : Module.FaithfullyFlat R B :=
    Module.FaithfullyFlat.of_comap_surjective (Algebra.IsIntegral.comap_surjective R B)
  have : Module.FaithfullyFlat T D :=
    Module.FaithfullyFlat.of_linearEquiv T (T ⊗[R] B) e.symm.toLinearEquiv
  infer_instance

private theorem agree (e : T ⊗[R] B ≃ₐ[T] D) (l m : D →ₗ[T] T)
    (h : ∀ b, l (e (1 ⊗ₜ[R] b)) = m (e (1 ⊗ₜ[R] b))) : l = m := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  induction x with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    have ha : a ⊗ₜ[R] b = a • ((1 : T) ⊗ₜ[R] b) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, map_smul, map_smul, h]

end Tensor

variable (p : ℕ) {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) (t : S →+ A)

local notation "Â" => PComp(p, A)
local notation "Ŝ" => PComp(p, S)
local notation "ιA" => algebraMap A Â
local notation "ιS" => algebraMap S Ŝ

/-- The completed structure map, using the canonical integer algebra structures. -/
def completedMap : Â →+* Ŝ := (extend p f.toIntAlgHom).toRingHom

theorem completedMap_of (a : A) : completedMap p f (ιA a) = ιS (f a) :=
  extend_of p f.toIntAlgHom a

theorem completedAdd_mul (ht : ∀ a b, t (f a * b) = a * t b) (a : Â) (x : Ŝ) :
    extendAdd p t (completedMap p f a * x) = a * extendAdd p t x :=
  extendAdd_mul p t f _ (completedMap_of p f) ht a x

section Density

private theorem add_pow {X Y : Type} [CommRing X] [CommRing Y] (g : X →+ Y) (k : ℕ) (x : X) :
    g ((p : X) ^ k * x) = (p : Y) ^ k * g x := by
  rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]

private theorem dense_eq (g : Ŝ →+ Ŝ) (h : ∀ s, g (ιS s) = 0) (x : Ŝ) : g x = 0 := by
  refine (complete p S).toIsHausdorff.haus (g x) fun k ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨s, y, hy⟩ := approx p k x
  have e := congrArg g hy
  rw [map_sub, h, sub_zero, add_pow] at e
  exact ⟨_, e⟩

end Density

/-- The same vectors and exponent give the dual identity at every point of the completion. -/
theorem completed_dual {N n : ℕ} (u v : Fin n → S)
    (h : ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) (x : Ŝ) :
    ∑ i, completedMap p f (extendAdd p t (ιS (v i) * x)) * ιS (u i) = (p : Ŝ) ^ N * x := by
  let g : Ŝ →+ Ŝ := AddMonoidHom.mk' (fun y ↦
    (∑ i, completedMap p f (extendAdd p t (ιS (v i) * y)) * ιS (u i)) - (p : Ŝ) ^ N * y)
    (by intros; simp only [mul_add, map_add, add_mul, Finset.sum_add_distrib, add_sub_add_comm])
  apply sub_eq_zero.mp
  refine dense_eq p g (fun s ↦ ?_) x
  apply sub_eq_zero.mpr
  simp only [← map_mul ιS, extendAdd_of, completedMap_of, ← map_sum]
  rw [h, map_mul, map_pow, map_natCast]

/-- Integral lattices remain integral after completion. Only precision N is required. -/
theorem completed_integral (hint : f.IsIntegral)
    (dual : ∃ N n : ℕ, ∃ u v : Fin n → S,
      ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) :
    (completedMap p f).IsIntegral := by
  let := f.toAlgebra
  let := (completedMap p f).toAlgebra
  have hi (s : S) : IsIntegral Â (ιS s) :=
    IsIntegral.map_of_comp_eq ιA ιS (RingHom.ext (completedMap_of p f)) (hint s)
  obtain ⟨N, n, u, v, h⟩ := dual
  intro x
  obtain ⟨s, y, hy⟩ := approx p N x
  rw [← completed_dual p f t u v h y] at hy
  rw [sub_eq_iff_eq_add.mp hy]
  refine IsIntegral.add (IsIntegral.sum _ fun i _ ↦ ?_) (hi s)
  exact (isIntegral_algebraMap (R := Â) (A := Ŝ)).mul (hi (u i))

theorem completed_regular (h : (p : A) ∈ A⁰) : (p : Â) ∈ (Â)⁰ := by
  simpa only [map_natCast] using
    isRegular_iff_mem_nonZeroDivisors.mp (isRegular_iff_mem_nonZeroDivisors.mpr h).adicCompletion

-- The horizontal maps σ and τ are induced by f. The vertical maps α and β
-- are induced by completion. All algebra structures below use these maps.
local notation "R" => GenericRing p A
local notation "B" => GenericRing p S
local notation "T" => GenericRing p Â
local notation "D" => GenericRing p Ŝ
local notation "jA" => algebraMap A R
local notation "jS" => algebraMap S B
local notation "jÂ" => algebraMap Â T
local notation "jŜ" => algebraMap Ŝ D
local notation "σ" => localMap p R B f
local notation "τ" => localMap p T D (completedMap p f)
local notation "α" => localMap p R T ιA
local notation "β" => localMap p B D ιS

section Away

private theorem unit_pow (X : Type) [CommRing X] (k : ℕ) :
    IsUnit ((p : GenericRing p X) ^ k) := by
  rw [← map_natCast (algebraMap X (GenericRing p X))]
  exact (IsLocalization.Away.algebraMap_isUnit (p : X)).pow k

private theorem clear {X Y : Type} [CommRing X] [CommRing Y]
    (g h : GenericRing p X →+ GenericRing p Y)
    (he : ∀ x, g (algebraMap X _ x) = h (algebraMap X _ x)) (b : GenericRing p X) :
    g b = h b := by
  obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj (p : X) b
  rw [map_natCast, mul_comm] at hx
  have e := he x
  rw [← hx, add_pow, add_pow] at e
  exact (unit_pow p Y k).mul_right_inj.mp e

/-- Clearing a single denominator carries a dual system to the generic fibre. -/
theorem generic_dual (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰) {N n : ℕ}
    (u v : Fin n → S) (h : ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z)
    (b : B) :
    ∑ i, σ (localAdd p R B hA hS t (jS (v i) * b)) * jS (u i) = (p : B) ^ N * b := by
  let g : B →+ B := AddMonoidHom.mk' (fun z ↦
    ∑ i, σ (localAdd p R B hA hS t (jS (v i) * z)) * jS (u i))
    (by intros; simp only [mul_add, map_add, add_mul, Finset.sum_add_distrib])
  refine clear (X := S) (Y := S) p g (AddMonoidHom.mulLeft ((p : B) ^ N)) (fun s ↦ ?_) b
  change (∑ i, σ (localAdd p R B hA hS t (jS (v i) * jS s)) * jS (u i)) = (p : B) ^ N * jS s
  simp only [← map_mul jS, localAdd_apply, localMap_apply, ← map_sum]
  rw [h, map_mul, map_pow, map_natCast]

theorem generic_square (r : R) : β (σ r) = τ (α r) :=
  clear (X := A) (Y := Ŝ) p ((β).comp σ).toAddMonoidHom ((τ).comp α).toAddMonoidHom
    (fun a ↦ by
      change β (σ (jA a)) = τ (α (jA a))
      rw [localMap_apply, localMap_apply, localMap_apply, localMap_apply, completedMap_of]) r

/-- The extension of the functional to the completed generic fibre. -/
def traceLinear (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b) :
    letI := (τ).toAlgebra
    D →ₗ[T] T :=
  letI := (τ).toAlgebra
  { localAdd p T D (completed_regular p hA) (completed_regular p hS) (extendAdd p t) with
    map_smul' := localAdd_mul p T D (completed_regular p hA) (completed_regular p hS)
      (extendAdd p t) (completedMap p f) (completedAdd_mul p f t ht) }

theorem traceLinear_completed (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b) (x : Ŝ) :
    traceLinear p f t hA hS ht (jŜ x) = jÂ (extendAdd p t x) :=
  localAdd_apply p T D (completed_regular p hA) (completed_regular p hS) (extendAdd p t) x

theorem traceLinear_of (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b) (s : S) :
    traceLinear p f t hA hS ht (jŜ (ιS s)) = jÂ (ιA (t s)) := by
  rw [traceLinear_completed, extendAdd_of]

theorem traceLinear_generic (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b) (b : B) :
    traceLinear p f t hA hS ht (β b) = α (localAdd p R B hA hS t b) := by
  refine clear (X := S) (Y := Â) p ((traceLinear p f t hA hS ht).toAddMonoidHom.comp
    (β).toAddMonoidHom) ((α).toAddMonoidHom.comp (localAdd p R B hA hS t)) (fun s ↦ ?_) b
  change traceLinear p f t hA hS ht (β (jS s)) = α (localAdd p R B hA hS t (jS s))
  rw [localMap_apply, traceLinear_of, localAdd_apply, localMap_apply]

theorem traceLinear_dual (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b) {N n : ℕ} (u v : Fin n → S)
    (h : ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) (z : D) :
    ∑ i, τ (traceLinear p f t hA hS ht (β (jS (v i)) * z)) * β (jS (u i)) =
      (p : D) ^ N * z := by
  simp only [localMap_apply]
  exact generic_dual p (completedMap p f) (extendAdd p t)
    (completed_regular p hA) (completed_regular p hS) (ιS ∘ u) (ιS ∘ v)
    (completed_dual p f t u v h) z

end Away

/-- On the right tensor factor the trace coefficients recover the original tensor
after scaling by the same power of p. -/
theorem tensor_one (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b) {N n : ℕ} (u v : Fin n → S)
    (h : ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) (b : B) :
    letI := (σ).toAlgebra
    letI := (α).toAlgebra
    (∑ i, traceLinear p f t hA hS ht (β (jS (v i)) * β b) ⊗ₜ[R] jS (u i)) =
      (p : T) ^ N • (1 ⊗ₜ[R] b) := by
  let := (σ).toAlgebra
  let := (α).toAlgebra
  let := (τ).toAlgebra
  exact tensor_dual p N β (traceLinear p f t hA hS ht) (localAdd p R B hA hS t)
    (traceLinear_generic p f t hA hS ht) (jS ∘ u) (jS ∘ v) (generic_dual p f t hA hS u v h) b

/-- Generic base change to the completion is an algebra isomorphism.
The inverse uses the specified vectors and their original denominator. -/
theorem baseChange_iso (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b) {N n : ℕ} (u v : Fin n → S)
    (h : ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) :
    letI := (σ).toAlgebra
    letI := (α).toAlgebra
    letI := (τ).toAlgebra
    ∃ e : T ⊗[R] B ≃ₐ[T] D, (∀ a b, e (a ⊗ₜ[R] b) = τ a * β b) ∧
      ∀ z, e.symm z = Ring.inverse ((p : T) ^ N) •
        ∑ i, traceLinear p f t hA hS ht (β (jS (v i)) * z) ⊗ₜ[R] jS (u i) := by
  let := (σ).toAlgebra
  let := (α).toAlgebra
  let := (τ).toAlgebra
  exact tensor_iso («R» := R) p N (unit_pow p Â N) β (generic_square p f)
    (traceLinear p f t hA hS ht) (jS ∘ u) (jS ∘ v) (tensor_one p f t hA hS ht u v h)
    (traceLinear_dual p f t hA hS ht u v h)

/-- With an existential dual system, retain the equivalence and its effect on the
right factor without making a choice of vectors part of the interface. -/
theorem baseChange (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b)
    (dual : ∃ N n : ℕ, ∃ u v : Fin n → S,
      ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) :
    letI := (σ).toAlgebra
    letI := (α).toAlgebra
    letI := (τ).toAlgebra
    ∃ e : T ⊗[R] B ≃ₐ[T] D, ∀ b, e (1 ⊗ₜ[R] b) = β b := by
  obtain ⟨N, n, u, v, h⟩ := dual
  obtain ⟨e, he, _⟩ := baseChange_iso p f t hA hS ht u v h
  exact ⟨e, fun b ↦ by rw [he, map_one, one_mul]⟩

/-- Finiteness and étaleness pass to the completed generic fibre, as does
faithfulness when the starting algebra is faithful. -/
theorem completed_finite_etale (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b)
    (dual : ∃ N n : ℕ, ∃ u v : Fin n → S,
      ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) :
    letI := (σ).toAlgebra
    letI := (τ).toAlgebra
    Module.Finite R B → Algebra.Etale R B →
      Module.Finite T D ∧ Algebra.Etale T D ∧ (FaithfulSMul R B → FaithfulSMul T D) := by
  let := (σ).toAlgebra
  let := (α).toAlgebra
  let := (τ).toAlgebra
  intro fin et
  exact transfer (baseChange p f t hA hS ht dual).choose

/-- Trace commutes with the map of generic fibres induced by completion. -/
theorem completed_finiteTrace_change (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b)
    (dual : ∃ N n : ℕ, ∃ u v : Fin n → S,
      ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) :
    letI := (σ).toAlgebra
    letI := (τ).toAlgebra
    ∀ [Module.Finite R B] [Algebra.Etale R B] [Module.Finite T D] [Algebra.Etale T D]
      (b : B), α (finiteTrace R B b) = finiteTrace T D (β b) := by
  let := (σ).toAlgebra
  let := (α).toAlgebra
  let := (τ).toAlgebra
  intro fin et finD etD b
  obtain ⟨e, he⟩ := baseChange p f t hA hS ht dual
  rw [← he]
  exact finiteTrace_change e b

/-- The exact trace comparison criterion. It suffices to compare on the original
lattice after mapping the values into the completed generic base. -/
theorem traceLinear_eq_finiteTrace_iff (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b)
    (dual : ∃ N n : ℕ, ∃ u v : Fin n → S,
      ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) :
    letI := (σ).toAlgebra
    letI := (τ).toAlgebra
    ∀ [Module.Finite R B] [Algebra.Etale R B] [Module.Finite T D] [Algebra.Etale T D],
      traceLinear p f t hA hS ht = finiteTrace T D ↔
        ∀ s : S, jÂ (ιA (t s)) = α (finiteTrace R B (jS s)) := by
  let := (σ).toAlgebra
  let := (α).toAlgebra
  let := (τ).toAlgebra
  intro fin et finD etD
  have changeTrace := completed_finiteTrace_change p f t hA hS ht dual
  constructor
  · intro h s
    rw [changeTrace, localMap_apply, ← h, traceLinear_of]
  intro htr
  obtain ⟨e, he⟩ := baseChange p f t hA hS ht dual
  refine agree e _ _ fun b ↦ ?_
  rw [he, traceLinear_generic, ← changeTrace]
  refine clear (X := S) (Y := Â) p
    ((α).toAddMonoidHom.comp (localAdd p R B hA hS t))
    ((α).toAddMonoidHom.comp (finiteTrace R B).toAddMonoidHom) (fun s ↦ ?_) b
  change α (localAdd p R B hA hS t (jS s)) = α (finiteTrace R B (jS s))
  rw [localAdd_apply, localMap_apply, htr]

/-- If the original functional computes the generic trace on lattice elements,
its linear extension is the finite étale trace on the completed generic fibre. -/
theorem traceLinear_eq_finiteTrace (hA : (p : A) ∈ A⁰) (hS : (p : S) ∈ S⁰)
    (ht : ∀ a b, t (f a * b) = a * t b)
    (dual : ∃ N n : ℕ, ∃ u v : Fin n → S,
      ∀ z : S, ∑ i, f (t (v i * z)) * u i = (p : S) ^ N * z) :
    letI := (σ).toAlgebra
    letI := (τ).toAlgebra
    ∀ [Module.Finite R B] [Algebra.Etale R B] [Module.Finite T D] [Algebra.Etale T D],
      (∀ s : S, jA (t s) = finiteTrace R B (jS s)) →
      traceLinear p f t hA hS ht = finiteTrace T D := by
  let := (σ).toAlgebra
  let := (α).toAlgebra
  let := (τ).toAlgebra
  intro fin et finD etD htr
  apply (traceLinear_eq_finiteTrace_iff p f t hA hS ht dual).mpr
  intro s
  rw [← htr, localMap_apply]

end Lattice

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
