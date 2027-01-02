module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Descent of integrality along a retraction

Paper: Complete I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `L → L' → S` be maps of rings such that
`L'` is a retract of `S`, by an `L`-linear map which is linear over `L'`. For an `L`-algebra `B` the
ring `L' ⊗ B` is then a retract of `S ⊗ B`. If the retraction carries a subring `A` of `S` to
a subring `A'` of `L'`, an element of `L' ⊗ B` which becomes integral over `A` in `S ⊗ B` is
integral over `A'`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open Polynomial
open scoped TensorProduct

section Integral
variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]

/-- Integrality is transitive, for ring homomorphisms. -/
theorem integral_trans (f : R →+* A) (g : A →+* B) (hf : ∀ a, f.IsIntegralElem a) {b : B}
    (h : g.IsIntegralElem b) : (g.comp f).IsIntegralElem b := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral R A := ⟨hf⟩
  exact isIntegral_trans (R := R) (A := A) b h

/-- Integrality only weakens for a larger ring of coefficients. -/
theorem integral_of_comp (f : R →+* A) (g : A →+* B) {b : B}
    (h : (g.comp f).IsIntegralElem b) : g.IsIntegralElem b := by
  obtain ⟨P, hP, h⟩ := h
  exact ⟨P.map f, hP.map f, by rwa [eval₂_map]⟩

/-- Ring homomorphisms preserve integral elements. -/
theorem integral_map (f : R →+* A) (g : A →+* B) {a : A} (h : f.IsIntegralElem a) :
    (g.comp f).IsIntegralElem (g a) := by
  obtain ⟨P, hP, h⟩ := h
  exact ⟨P, hP, by rw [← hom_eval₂, h, _root_.map_zero]⟩

/-- An injective ring homomorphism reflects integral elements. -/
theorem integral_of_map (f : R →+* A) (g : A →+* B) (hg : Function.Injective g) {a : A}
    (h : (g.comp f).IsIntegralElem (g a)) : f.IsIntegralElem a := by
  obtain ⟨P, hP, h⟩ := h
  exact ⟨P, hP, hg (by rw [hom_eval₂, h, _root_.map_zero])⟩

/-- Integrality over the image of a subring. -/
theorem integral_image (φ : R →+* B) (P : Subring R) (b : B) :
    IsIntegral (P.map φ) b ↔ (φ.comp P.subtype).IsIntegralElem b := by
  let q : P →+* P.map φ := φ.restrict P (P.map φ) fun x hx ↦ ⟨x, hx, rfl⟩
  have hq : ∀ y, q.IsIntegralElem y := by
    rintro ⟨_, x, hx, rfl⟩
    exact q.isIntegralElem_map (x := ⟨x, hx⟩)
  exact ⟨integral_trans q (algebraMap (P.map φ) B) hq, integral_of_comp q (algebraMap (P.map φ) B)⟩

/-- If a multiple of every coefficient is integral, a multiple of every integral element is
integral. -/
theorem integral_multiple (f : R →+* A) (g : A →+* B) (s : R)
    (hs : ∀ a, ∃ n : ℕ, f.IsIntegralElem (f s ^ n * a)) {b : B} (h : g.IsIntegralElem b) :
    ∃ n : ℕ, (g.comp f).IsIntegralElem (g (f s) ^ n * b) := by
  obtain ⟨P, hP, h⟩ := h
  choose k hk using hs
  let N := ∑ i ∈ Finset.range (P.natDegree + 1), k (P.coeff i)
  let I : Subring A := @Subalgebra.toSubring R A _ _ f.toAlgebra (@integralClosure R A _ _ f.toAlgebra)
  have hI : ∀ {a}, a ∈ I ↔ f.IsIntegralElem a := Iff.rfl
  have hN : ∀ i, f s ^ N * P.coeff i ∈ I := by
    intro i
    by_cases hi : i ∈ Finset.range (P.natDegree + 1)
    · have e : N = (N - k (P.coeff i)) + k (P.coeff i) :=
        (Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)).symm
      rw [e, pow_add, mul_assoc]
      exact I.mul_mem (I.pow_mem (hI.mpr f.isIntegralElem_map) _) (hI.mpr (hk _))
    · rw [Finset.mem_range, not_lt] at hi
      rw [coeff_eq_zero_of_natDegree_lt hi, mul_zero]
      exact I.zero_mem
  refine ⟨N, ?_⟩
  have hroot : eval₂ g (g (f s) ^ N * b) (P.scaleRoots (f s ^ N)) = 0 := by
    rw [← map_pow]
    exact scaleRoots_eval₂_eq_zero g h
  have hc : ∀ i, (P.scaleRoots (f s ^ N)).coeff i ∈ I := by
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i P.natDegree with hi | rfl | hi
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hi
      rw [show P.natDegree - i = j + 1 by omega, pow_succ, mul_left_comm, mul_comm (P.coeff i)]
      exact I.mul_mem (I.pow_mem (I.pow_mem (hI.mpr f.isIntegralElem_map) _) _) (hN i)
    · rw [Nat.sub_self, pow_zero, mul_one, hP.coeff_natDegree]
      exact I.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact I.zero_mem
  have hm : (P.scaleRoots (f s ^ N)).Monic := (monic_scaleRoots_iff _).mpr hP
  have hs : ((P.scaleRoots (f s ^ N)).coeffs : Set A) ⊆ I := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.mp hr
    exact hc i
  have hlift : (g.comp I.subtype).IsIntegralElem (g (f s) ^ N * b) :=
    ⟨(P.scaleRoots (f s ^ N)).toSubring I hs, (monic_toSubring _ I hs).mpr hm, by
      rw [← eval₂_map, map_toSubring]
      exact hroot⟩
  let f' : R →+* I := f.codRestrict I fun r ↦ hI.mpr f.isIntegralElem_map
  exact integral_trans f' (g.comp I.subtype)
    (fun a ↦ integral_of_map f' I.subtype Subtype.val_injective a.property) hlift

end Integral

section Retraction
variable {L L' S B : Type*} [CommRing L] [CommRing L'] [CommRing S] [CommRing B]
  [Algebra L L'] [Algebra L S] [Algebra L B] (j : L' →ₐ[L] S) (π : S →ₗ[L] L')

/-- The base change of a retraction. -/
@[expose] def retract : S ⊗[L] B →ₗ[L] L' ⊗[L] B := LinearMap.rTensor B π

theorem retract_tmul (s : S) (b : B) : retract (B := B) π (s ⊗ₜ b) = π s ⊗ₜ b := rfl

theorem retract_mul (h : ∀ a s, π (j a * s) = a * π s) (x : L' ⊗[L] B) (y : S ⊗[L] B) :
    retract π (Algebra.TensorProduct.map j (AlgHom.id L B) x * y) = x * retract π y := by
  induction x with
  | add _ _ hx hx' => rw [map_add, add_mul, map_add, hx, hx', add_mul]
  | tmul a b =>
    induction y with
    | add _ _ hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | tmul s b' =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, retract_tmul, h,
        retract_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rfl

theorem retract_map (h : ∀ a s, π (j a * s) = a * π s) (h₁ : π 1 = 1) (x : L' ⊗[L] B) :
    retract π (Algebra.TensorProduct.map j (AlgHom.id L B) x) = x := by
  have e := retract_mul (B := B) j π h x 1
  rwa [mul_one, Algebra.TensorProduct.one_def, retract_tmul, h₁, ← Algebra.TensorProduct.one_def,
    mul_one] at e

/-- Paper: Complete I.3.5.3.2, p. 103. **Descent of integrality.** An element of `L' ⊗ B` which is
integral over `A ⊆ S` in `S ⊗ B` is integral over `A' ⊆ L'`, if the retraction maps `A` to `A'`. -/
theorem integral_descent (h : ∀ a s, π (j a * s) = a * π s) (h₁ : π 1 = 1)
    (A : Subring S) (A' : Subring L') (hA : ∀ s ∈ A, π s ∈ A') (x : L' ⊗[L] B)
    (hx : ((algebraMap S (S ⊗[L] B)).comp A.subtype).IsIntegralElem
      (Algebra.TensorProduct.map j (AlgHom.id L B) x)) :
    ((algebraMap L' (L' ⊗[L] B)).comp A'.subtype).IsIntegralElem x := by
  obtain ⟨P, hP, he⟩ := hx
  let c : ℕ → A' := fun i ↦ ⟨π (P.coeff i).val, hA _ (P.coeff i).property⟩
  let Q : A'[X] := X ^ P.natDegree + ∑ i : Fin P.natDegree, C (c i) * X ^ (i : ℕ)
  refine ⟨Q, monic_X_pow_add (degree_sum_fin_lt fun i : Fin P.natDegree ↦ c i), ?_⟩
  have hc : ∀ i, retract (B := B) π ((algebraMap S (S ⊗[L] B)) (P.coeff i).val) =
      algebraMap L' (L' ⊗[L] B) (c i).val := fun i ↦ rfl
  have e := congrArg (retract (B := B) π) he
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_add, map_one, one_mul,
    ← map_pow, retract_map j π h h₁, map_sum, _root_.map_zero, Finset.sum_range] at e
  rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, add_comm, ← e]
  refine congrArg (· + x ^ P.natDegree) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, ← map_pow, mul_comm,
    mul_comm _ (Algebra.TensorProduct.map j (AlgHom.id L B) (x ^ (i : ℕ))), retract_mul j π h]
  exact congrArg _ (hc i).symm

end Retraction

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
