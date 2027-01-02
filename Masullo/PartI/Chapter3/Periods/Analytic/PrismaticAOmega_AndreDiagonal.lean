module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Unramified.Finite

/-!
# Fixed coefficients for the finite étale diagonal

Paper: Complete I.3.5.3.1, pp. 102–103. This is the auxiliary calculation of
Diagonal §1 for André descent. We expand the diagonal before choosing a point
or a splitting. After contracting its first factor against a point, we recover
the images of the coordinate idempotents by multiplication and evaluation.
-/

public section

open TensorProduct
open Algebra.FormallyUnramified

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre.Diagonal

section Coefficients

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {m : ℕ}

/-- A spanning family in both factors gives one finite family of coefficients. -/
private theorem tensor_expansion (b : Fin m → B) (hb : Submodule.span R (Set.range b) = ⊤)
    (z : B ⊗[R] B) :
    ∃ c : Fin m × Fin m → R, ∑ i, c i • (b i.1 ⊗ₜ[R] b i.2) = z := by
  have h := Submodule.map₂_span_span R (TensorProduct.mk R B B) (Set.range b) (Set.range b)
  rw [hb, TensorProduct.map₂_mk_top_top_eq_top, Set.image2_range] at h
  rw [← Submodule.mem_span_range_iff_exists_fun]
  exact h ▸ (Submodule.mem_top : z ∈ (⊤ : Submodule R (B ⊗[R] B)))

/-- Clear the denominators for all pairs of generators with one power of `p`. -/
private theorem clear_tensor_denominators (A : Type) [CommRing A] [Algebra A R]
    (p : ℕ) [IsLocalization.Away (p : A) R] (b : Fin m → B)
    (hb : Submodule.span R (Set.range b) = ⊤) (z : B ⊗[R] B) :
    ∃ (M : ℕ) (a : Fin m → Fin m → A),
      (p : R) ^ M • z = ∑ k, ∑ l, algebraMap A R (a k l) • (b k ⊗ₜ[R] b l) := by
  obtain ⟨c, hc⟩ := tensor_expansion b hb z
  obtain ⟨⟨_, M, rfl⟩, hM⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (p : A)) c
  have ha : ∀ i, ∃ a : A, algebraMap A R a = (p : R) ^ M * c i := by
    intro i
    obtain ⟨a, ha⟩ := hM i
    exact ⟨a, by simpa only [Algebra.smul_def, map_pow, map_natCast] using ha⟩
  choose a ha using ha
  refine ⟨M, fun k l ↦ a (k, l), ?_⟩
  rw [← hc, Finset.smul_sum, Fintype.sum_prod_type]
  simp only [ha, mul_smul]

end Coefficients

section Coordinates

variable {U : Type} [CommRing U] {r : ℕ}

/-- The coordinates sum to one because each `E j` equals the image of the
corresponding coordinate idempotent under `f`. -/
private theorem sum_coordinates (f : (Fin r → U) →ₐ[U] U) (E : Fin r → U)
    (hf : f E = 1) (h : ∀ g, g * E = f g • E) : ∑ j, E j = 1 := by
  have he (j : Fin r) : E j = f (Pi.single j 1) := by
    have h₁ := congrFun (h (Pi.single j 1)) j
    simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.smul_apply, smul_eq_mul] at h₁
    have h₂ : Pi.single j 1 * E = E j • Pi.single j (1 : U) := by
      rw [← Pi.single_mul_left, ← Pi.single_smul, smul_eq_mul, mul_one, one_mul]
    have h₃ := congrArg f h₂
    rw [map_mul, hf, mul_one, map_smul, smul_eq_mul] at h₃
    exact h₁.trans ((mul_comm _ _).trans h₃.symm)
  have hone : ∑ j : Fin r, Pi.single j (1 : U) = (1 : Fin r → U) := by
    funext i
    simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Pi.one_apply]
  simp_rw [he, ← map_sum, hone, map_one]

end Coordinates

section BaseChange

variable {R B U : Type} [CommRing R] [CommRing B] [CommRing U]
  [Algebra R B] [Algebra R U] [Algebra.Etale R B] {r : ℕ}

/-- Contract the first factor of the diagonal against the point. Evaluation
at the same point gives one, and multiplication on this element is scalar. -/
private theorem point_diagonal (φ : B →ₐ[R] U) :
    let t := Algebra.TensorProduct.map φ (AlgHom.id R B) (elem R B)
    let F := AlgHom.liftEquiv R U B U φ
    F t = 1 ∧ ∀ y : U ⊗[R] B, y * t = F y • t := by
  intro t F
  constructor
  · have h : (F.restrictScalars R).comp (Algebra.TensorProduct.map φ (AlgHom.id R B)) =
        φ.comp (Algebra.TensorProduct.lmul' R) := by
      refine Algebra.TensorProduct.ext' fun x y ↦ ?_
      simp only [F, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.liftEquiv_tmul, smul_eq_mul,
        Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
    exact (DFunLike.congr_fun h (elem R B)).trans (by rw [AlgHom.comp_apply, lmul_elem, map_one])
  · intro y
    induction y using TensorProduct.inductionOn with
    | tmul u x =>
      have h := congrArg (Algebra.TensorProduct.map φ (AlgHom.id R B))
        (one_tmul_mul_elem (R := R) x)
      simp only [map_mul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at h
      calc
        (u ⊗ₜ[R] x) * t = u • ((1 ⊗ₜ[R] x) * t) := by
          rw [← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        _ = u • ((φ x ⊗ₜ[R] (1 : B)) * t) := congrArg (u • ·) h
        _ = F (u ⊗ₜ[R] x) • t := by
          rw [← smul_mul_assoc, TensorProduct.smul_tmul', Algebra.smul_def (F _),
            Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
          rfl
    | add y z hy hz => rw [add_mul, map_add, add_smul, hy, hz]

/-- After splitting, the contracted diagonal is a family of idempotents
summing to one and supported where the respective points agree. -/
private theorem split_diagonal (φ : B →ₐ[R] U) (s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U)) :
    let E := s (Algebra.TensorProduct.map φ (AlgHom.id R B) (elem R B))
    (∀ j, E j ^ 2 = E j) ∧ (∑ j, E j = 1) ∧
      ∀ j (x : B), E j * (s (1 ⊗ₜ[R] x) j - φ x) = 0 := by
  let t := Algebra.TensorProduct.map φ (AlgHom.id R B) (elem R B)
  let F := AlgHom.liftEquiv R U B U φ
  obtain ⟨ht, h⟩ := point_diagonal φ
  have hmul (y : U ⊗[R] B) : s y * s t = F y • s t := by
    rw [← map_mul, h, map_smul]
  refine ⟨fun j ↦ ?_, ?_, fun j x ↦ ?_⟩
  · have he := hmul t
    rw [show F t = 1 from ht, one_smul] at he
    rw [sq]
    exact congrFun he j
  · apply sum_coordinates (F.comp s.symm.toAlgHom)
    · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, s.symm_apply_apply]
      exact ht
    · intro g
      have hg := hmul (s.symm g)
      rw [s.apply_symm_apply] at hg
      exact hg
  · have hx := congrFun (hmul (1 ⊗ₜ[R] x)) j
    simp only [Pi.mul_apply, F, AlgHom.liftEquiv_tmul, Pi.smul_apply, smul_eq_mul, one_mul] at hx
    rw [mul_comm, sub_mul, sub_eq_zero]
    exact hx

end BaseChange

section Evaluation

variable {A R B U : Type} [CommRing A] [CommRing R] [CommRing B] [CommRing U]
  [Algebra A R] [Algebra R B] [Algebra R U] [Algebra A U] [IsScalarTower A R U] {m r : ℕ}

/-- The same matrix computes the scaled coordinates after an arbitrary splitting. -/
private theorem evaluate_matrix (b : Fin m → B) (a : Fin m → Fin m → A)
    (p M : ℕ) (z : B ⊗[R] B)
    (hz : (p : R) ^ M • z = ∑ k, ∑ l, algebraMap A R (a k l) • (b k ⊗ₜ[R] b l))
    (φ : B →ₐ[R] U) (s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U)) (j : Fin r) :
    ∑ k, ∑ l, algebraMap A U (a k l) * φ (b k) * s (1 ⊗ₜ[R] b l) j =
      (p : U) ^ M * s (Algebra.TensorProduct.map φ (AlgHom.id R B) z) j := by
  have h := congrFun (congrArg ((s.toAlgHom.restrictScalars R).comp
    (Algebra.TensorProduct.map φ (AlgHom.id R B))) hz) j
  have hs (x y : B) : s (φ x ⊗ₜ[R] y) j = φ x * s (1 ⊗ₜ[R] y) j := by
    rw [← smul_eq_mul, ← Pi.smul_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [map_smul, Pi.smul_apply, map_sum, Finset.sum_apply] at h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hs, Algebra.smul_def, map_pow, map_natCast,
    ← IsScalarTower.algebraMap_apply A R U, ← mul_assoc] at h
  exact h.symm

end Evaluation

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for André descent.
A single power of `p` and a single coefficient matrix over `A` represent the
scaled diagonal of the finite étale algebra. For every point and every
splitting over the same ring, the resulting weights are scaled idempotents,
sum to that power of `p`, and annihilate the differences of the two values.
The tower records the composite scalar map from `A` through `R` to `U`.
The splitting ring may have zero divisors. -/
theorem exists_diagonal_matrix (A R : Type) {B : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (p : ℕ) [IsLocalization.Away (p : A) R] {m : ℕ} (b : Fin m → B)
    (hb : Submodule.span R (Set.range b) = ⊤) :
    ∃ (M : ℕ) (a : Fin m → Fin m → A),
      (p : R) ^ M • elem R B = ∑ k, ∑ l, algebraMap A R (a k l) • (b k ⊗ₜ[R] b l) ∧
      ∀ (U : Type) [CommRing U] [Algebra R U] [Algebra A U] [IsScalarTower A R U]
        (φ : B →ₐ[R] U) (r : ℕ) (s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U)),
        let ψ := fun (j : Fin r) (x : B) ↦ s (1 ⊗ₜ[R] x) j
        let D := fun j ↦ ∑ k, ∑ l, algebraMap A U (a k l) * φ (b k) * ψ j (b l)
        (∀ j, D j ^ 2 = (p : U) ^ M * D j) ∧ (∑ j, D j = (p : U) ^ M) ∧
          ∀ j (x : B), D j * (ψ j x - φ x) = 0 := by
  obtain ⟨M, a, ha⟩ := clear_tensor_denominators A p b hb (elem R B)
  refine ⟨M, a, ha, ?_⟩
  intro U _ _ _ _ φ r s ψ D
  let E := s (Algebra.TensorProduct.map φ (AlgHom.id R B) (elem R B))
  have hD (j : Fin r) : D j = (p : U) ^ M * E j :=
    evaluate_matrix b a p M _ ha φ s j
  obtain ⟨hsq, hsum, hdiff⟩ := split_diagonal φ s
  refine ⟨fun j ↦ ?_, ?_, fun j x ↦ ?_⟩
  · rw [hD, mul_pow, hsq, sq, mul_assoc]
  · rw [Finset.sum_congr rfl (fun j _ ↦ hD j), ← Finset.mul_sum, hsum, mul_one]
  · rw [hD, mul_assoc, hdiff, mul_zero]

end Masullo.Foundations.PrismaticSite.AOmega.Andre.Diagonal
