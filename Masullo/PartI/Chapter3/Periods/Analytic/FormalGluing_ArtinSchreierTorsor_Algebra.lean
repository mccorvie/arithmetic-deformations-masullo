module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Cover
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Etale.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.FieldTheory.Finite.Basic

/-!
# Separated families of automorphisms and cyclic torsors

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Algebraic input for the
`ℤ/p`-torsor structure of the Artin–Schreier untilt.

* `familyMap σ`: the map `T ⊗[S] T → ∏ T`, `u ⊗ v ↦ (u σ_j(v))_j`, for a finite family `σ` of
  `S`-algebra endomorphisms of `T`.
* `familyMap_bijective`: if for `j ≠ k` some `σ_j(v) - σ_k(v)` is a unit, and `T` is free over `S` of
  rank the number of indices, then `familyMap σ` is bijective.
* `Cover.shift`: the translation `x ↦ x + j` of `R[X]/(X ^ p - X - a)` for `j ∈ ℤ/p`.
* `exists_adjoinRoot_equiv`: an étale algebra with a power basis is `S[X]/(Q)` for a monic separable
  polynomial `Q`.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open Polynomial
open scoped TensorProduct

section Family

variable {S T ι : Type*} [CommRing S] [CommRing T] [Algebra S T] (σ : ι → T →ₐ[S] T)

/-- The `T`-algebra map `T ⊗[S] T → ∏ T`, `u ⊗ v ↦ (u σ_j(v))_j`, of a family of endomorphisms. -/
def familyMap : T ⊗[S] T →ₐ[T] (ι → T) :=
  Algebra.TensorProduct.lift (Algebra.ofId T (ι → T)) (AlgHom.pi σ)
    fun _ _ => Commute.all _ _

@[simp]
theorem familyMap_tmul (u v : T) (j : ι) : familyMap σ (u ⊗ₜ v) j = u * σ j v := by
  rw [familyMap, Algebra.TensorProduct.lift_tmul, Pi.mul_apply]
  rfl

variable [Fintype ι]

/-- A family which is separated by units gives a surjection: the elements
`∏_{j ≠ k} (1 ⊗ v_j - σ_j(v_j) ⊗ 1)` map to unit multiples of the standard idempotents. -/
theorem familyMap_surjective (h : ∀ j k, j ≠ k → ∃ v, IsUnit (σ j v - σ k v)) :
    Function.Surjective (familyMap σ) := by
  classical
  have key (k : ι) : ∃ t, familyMap σ t = Pi.single k 1 := by
    have h' (j : ι) : ∃ v, j ≠ k → IsUnit (σ k v - σ j v) := by
      by_cases hj : j = k
      · exact ⟨0, fun h => (h hj).elim⟩
      · obtain ⟨v, hv⟩ := h k j (Ne.symm hj)
        exact ⟨v, fun _ => hv⟩
    choose v hv using h'
    let t : T ⊗[S] T := ∏ j ∈ Finset.univ.erase k, (1 ⊗ₜ v j - σ j (v j) ⊗ₜ 1)
    have ht (i : ι) : familyMap σ t i = ∏ j ∈ Finset.univ.erase k, (σ i (v j) - σ j (v j)) := by
      rw [map_prod, Finset.prod_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_sub, Pi.sub_apply, familyMap_tmul, familyMap_tmul, one_mul, map_one, mul_one]
    have hu : IsUnit (familyMap σ t k) := by
      rw [ht, IsUnit.prod_iff]
      exact fun j hj => hv j (Finset.ne_of_mem_erase hj)
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    refine ⟨w • t, funext fun i => ?_⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = k
    · subst hi
      rw [hw, Pi.single_eq_same]
    · rw [ht, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (sub_self _),
        mul_zero, Pi.single_eq_of_ne hi]
  choose t ht using key
  intro f
  refine ⟨∑ k, f k • t k, funext fun i => ?_⟩
  simp only [map_sum, map_smul, ht, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Paper: Sch1 Theorem 9.3. **The torsor criterion.** If `T` is free over `S` of rank the number of
indices, and the family is separated by units, then `T ⊗[S] T → ∏ T` is bijective. -/
theorem familyMap_bijective [Nontrivial T] [Module.Finite S T] [Module.Free S T]
    (hr : Module.finrank S T = Fintype.card ι)
    (h : ∀ j k, j ≠ k → ∃ v, IsUnit (σ j v - σ k v)) : Function.Bijective (familyMap σ) := by
  have : Nontrivial S := (algebraMap S T).domain_nontrivial
  refine OrzechProperty.bijective_of_surjective_of_finrank_le (familyMap σ).toLinearMap
    (familyMap_surjective σ h) ?_
  rw [Module.finrank_baseChange, Module.finrank_pi, hr]

omit [Fintype ι] in
/-- If `T ⊗[S] T → ∏ T` is injective and `T` is finite free and nonzero over `S`, an element fixed by
all members of the family comes from `S`. -/
theorem mem_range_of_familyMap_injective [Nontrivial T] [Module.Finite S T] [Module.Free S T]
    (h : Function.Injective (familyMap σ)) {x : T} (hx : ∀ j, σ j x = x) :
    x ∈ Set.range (algebraMap S T) := by
  have : Nontrivial S := (algebraMap S T).domain_nontrivial
  have h1 : x ⊗ₜ[S] (1 : T) = 1 ⊗ₜ x := h <| funext fun j => by
    rw [familyMap_tmul, familyMap_tmul, map_one, mul_one, one_mul, hx]
  rw [← (Algebra.IsEffective.of_faithfullyFlat S T).eqLocus_includeLeft_includeRight]
  exact h1

end Family

section Shift

variable (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] (a : R)

theorem cast_pow_sub_self (j : ZMod p) : (j.cast : R) ^ p - j.cast = 0 := by
  rw [← ZMod.castHom_apply (h := dvd_rfl) (R := R) j, ← map_pow, ZMod.pow_card, sub_self]

private theorem shift_equation (j : ZMod p) [CharP (Cover p a) p] :
    (Cover.root p a + algebraMap R _ (j.cast : R)) ^ p -
      (Cover.root p a + algebraMap R _ (j.cast : R)) = algebraMap R (Cover p a) a := by
  rw [add_pow_char, add_sub_add_comm, Cover.root_equation, ← map_pow, ← map_sub,
    cast_pow_sub_self, map_zero, add_zero]

variable [Nontrivial R]

private def shiftHom (j : ZMod p) : Cover p a →ₐ[R] Cover p a :=
  Cover.lift p a (Cover.root p a + algebraMap R _ (j.cast : R)) (shift_equation p a j)

private theorem shiftHom_root (j : ZMod p) :
    shiftHom p a j (Cover.root p a) = Cover.root p a + algebraMap R _ (j.cast : R) :=
  Cover.lift_root ..

private theorem shiftHom_add (j k : ZMod p) :
    (shiftHom p a j).comp (shiftHom p a k) = shiftHom p a (j + k) := by
  refine Cover.hom_ext ?_
  rw [AlgHom.comp_apply, shiftHom_root, map_add, shiftHom_root, AlgHom.commutes, shiftHom_root,
    ZMod.cast_add', map_add, add_assoc]

private theorem shiftHom_zero : shiftHom p a 0 = AlgHom.id R _ := by
  refine Cover.hom_ext ?_
  rw [shiftHom_root, ZMod.cast_zero, map_zero, add_zero]
  rfl

/-- Paper: Sch1 Theorem 9.3. The translation `x ↦ x + j` of `R[X]/(X ^ p - X - a)`, for
`j ∈ ℤ/p`. -/
def Cover.shift (j : ZMod p) : Cover p a ≃ₐ[R] Cover p a :=
  AlgEquiv.ofAlgHom (shiftHom p a j) (shiftHom p a (-j))
    (by rw [shiftHom_add, add_neg_cancel, shiftHom_zero])
    (by rw [shiftHom_add, neg_add_cancel, shiftHom_zero])

theorem Cover.shift_root (j : ZMod p) :
    shift p a j (root p a) = root p a + algebraMap R _ (j.cast : R) :=
  shiftHom_root p a j

/-- The translation `x ↦ x + j` agrees on the root with `Cover.translate` for `s = -j`. The source of
`Cover.translate` is the cover of `a - (s ^ p - s)`, and `s ^ p - s = 0` here. -/
theorem Cover.shift_root_eq_translate (j : ZMod p) :
    shift p a j (root p a) = translate p a (-(j.cast : R)) (root p _) := by
  rw [shift_root, translate_root, map_neg, sub_neg_eq_add]

theorem Cover.shift_zero : shift p a 0 = AlgEquiv.refl :=
  AlgEquiv.ext fun x => DFunLike.congr_fun (shiftHom_zero p a) x

theorem Cover.shift_add (j k : ZMod p) (x : Cover p a) :
    shift p a (j + k) x = shift p a j (shift p a k x) :=
  (DFunLike.congr_fun (shiftHom_add p a j k) x).symm

end Shift

section PowerBasis

variable {S T : Type*} [CommRing S] [Nontrivial S] [CommRing T] [Algebra S T] {n : ℕ} {z : T}

/-- An étale algebra with basis the powers of `z` is `S[X]/(Q)` for a monic separable `Q` of the
same degree, with `X` mapping to `z`. -/
theorem exists_adjoinRoot_equiv [Algebra.Etale S T] (e : Module.Basis (Fin n) S T)
    (he : ∀ i, e i = z ^ (i : ℕ)) : ∃ Q : S[X], Q.Monic ∧ Q.Separable ∧ Q.natDegree = n ∧
      ∃ f : AdjoinRoot Q ≃ₐ[S] T, f (AdjoinRoot.root Q) = z := by
  let c := e.repr (z ^ n)
  let Q₀ : S[X] := ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  let Q : S[X] := X ^ n - Q₀
  have hd : Q₀.degree < n := (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ =>
      (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr i.isLt))
  have hQ : Q.Monic := monic_X_pow_sub hd
  have hdeg : Q.natDegree = n := by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rwa [degree_X_pow]
  have hz : aeval z Q = 0 := by
    simp only [Q, Q₀, map_sub, map_sum, map_mul, aeval_C, aeval_X_pow]
    simp only [← he, ← Algebra.smul_def]
    rw [e.sum_repr, sub_self]
  let φ : AdjoinRoot Q →ₐ[S] T := AdjoinRoot.liftAlgHom Q (Algebra.ofId S T) z hz
  have hφ : φ (AdjoinRoot.root Q) = z := AdjoinRoot.liftAlgHom_root ..
  let e' : Module.Basis (Fin n) S (AdjoinRoot Q) := (AdjoinRoot.powerBasis' hQ).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim hQ).trans hdeg))
  have hφe : φ.toLinearMap = (e'.equiv e (Equiv.refl _)).toLinearMap := by
    refine e'.ext fun i => ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply, he,
      Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
      AlgHom.toLinearMap_apply, map_pow]
    congr 1
  have hbij : Function.Bijective φ := by
    have h' : (φ : AdjoinRoot Q → T) = e'.equiv e (Equiv.refl _) :=
      funext fun x => LinearMap.congr_fun hφe x
    rw [h']
    exact (e'.equiv e (Equiv.refl _)).bijective
  let E : AdjoinRoot Q ≃ₐ[S] T := .ofBijective φ hbij
  have : Algebra.Etale S (AdjoinRoot Q) := .of_equiv E.symm
  exact ⟨Q, hQ, hQ.etale_adjoinRoot_iff.mp this, hdeg, E, hφ⟩

end PowerBasis

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
