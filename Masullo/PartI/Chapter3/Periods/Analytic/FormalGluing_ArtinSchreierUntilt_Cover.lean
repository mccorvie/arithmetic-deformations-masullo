module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.Algebra.CharP.ArtinSchreier
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Artin–Schreier algebras over perfect rings

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. For an element `a` of a ring
`R` of characteristic `p` we study `Cover p a = R[X]/(X ^ p - X - a)`. It is finite étale and free
with basis the powers of the root, and it is perfect when `R` is perfect.

The covers of `a` and of its `p`-power roots agree: replacing the root `x` by `x - s` with
`s ^ p ^ k = a + a ^ p + ⋯` changes `a` into `a ^ (1 / p ^ k)` (`Cover.exists_root_basis`). This is
how a pole of `a` is made arbitrarily small.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open Polynomial

universe u

section Definition

variable (p : ℕ) {R : Type u} [CommRing R] (a : R)

/-- The Artin–Schreier polynomial `X ^ p - X - a`. -/
@[expose] def poly : R[X] := X ^ p - X - C a

/-- The Artin–Schreier algebra `R[X]/(X ^ p - X - a)`. -/
@[expose] def Cover : Type u := AdjoinRoot (poly p a)

instance Cover.instCommRing : CommRing (Cover p a) :=
  inferInstanceAs (CommRing (AdjoinRoot (poly p a)))

instance Cover.instAlgebra : Algebra R (Cover p a) :=
  inferInstanceAs (Algebra R (AdjoinRoot (poly p a)))

/-- The tautological root of the Artin–Schreier equation. -/
def Cover.root : Cover p a := AdjoinRoot.root (poly p a)

/-- Paper: Sch1 Theorem 9.3. The equation `X ^ p - X = a` has a solution in `Cover p a`. -/
theorem Cover.root_equation : root p a ^ p - root p a = algebraMap R (Cover p a) a := by
  have h : aeval (AdjoinRoot.root (poly p a)) (poly p a) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [poly, map_sub, map_sub, map_pow, aeval_X, aeval_C] at h
  exact sub_eq_zero.mp h

/-- A solution of the equation in an algebra defines a map out of the cover. -/
def Cover.lift {B : Type*} [CommRing B] [Algebra R B] (y : B)
    (hy : y ^ p - y = algebraMap R B a) : Cover p a →ₐ[R] B :=
  AdjoinRoot.liftAlgHom (poly p a) (Algebra.ofId R B) y (by
    rw [poly, eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hy]
    exact sub_self _)

@[simp]
theorem Cover.lift_root {B : Type*} [CommRing B] [Algebra R B] (y : B)
    (hy : y ^ p - y = algebraMap R B a) : lift p a y hy (root p a) = y :=
  AdjoinRoot.liftAlgHom_root ..

variable {p a} in
theorem Cover.hom_ext {B : Type*} [CommRing B] [Algebra R B] {f g : Cover p a →ₐ[R] B}
    (h : f (root p a) = g (root p a)) : f = g :=
  AdjoinRoot.algHom_ext h

end Definition

section Basis

variable (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] (a : R)

private theorem degree_tail [Nontrivial R] : (X + C a : R[X]).degree < (X ^ p : R[X]).degree := by
  rw [degree_X_add_C, degree_X_pow]
  exact_mod_cast hp.out.one_lt

theorem poly_monic : (poly p a).Monic := by
  nontriviality R
  rw [poly, sub_sub]
  exact (monic_X_pow p).sub_of_left (degree_tail p a)

theorem poly_natDegree [Nontrivial R] : (poly p a).natDegree = p := by
  rw [poly, sub_sub, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt (degree_tail p a)),
    natDegree_X_pow]

instance Cover.instFinite : Module.Finite R (Cover p a) :=
  (poly_monic p a).finite_adjoinRoot

instance Cover.instFree : Module.Free R (Cover p a) :=
  (poly_monic p a).free_adjoinRoot

/-- Paper: Sch1 Theorem 9.3. The Artin–Schreier algebra is étale: the derivative of
`X ^ p - X - a` is `-1`. -/
instance Cover.instEtale [CharP R p] : Algebra.Etale R (Cover p a) := by
  refine (poly_monic p a).etale_adjoinRoot_iff.mpr ?_
  refine (separable_def' _).mpr ⟨0, -1, ?_⟩
  rw [poly, derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
    CharP.cast_eq_zero, map_zero]
  ring

private def adjoinBasis [Nontrivial R] : Module.Basis (Fin p) R (AdjoinRoot (poly p a)) :=
  (AdjoinRoot.powerBasis' (poly_monic p a)).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim (poly_monic p a)).trans (poly_natDegree p a)))

private theorem adjoinBasis_apply [Nontrivial R] (i : Fin p) :
    adjoinBasis p a i = AdjoinRoot.root (poly p a) ^ (i : ℕ) := by
  rw [adjoinBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

/-- The basis of powers of the root. -/
def Cover.basis [Nontrivial R] : Module.Basis (Fin p) R (Cover p a) := adjoinBasis p a

theorem Cover.basis_apply [Nontrivial R] (i : Fin p) : basis p a i = root p a ^ (i : ℕ) :=
  adjoinBasis_apply p a i

instance Cover.instNontrivial [Nontrivial R] : Nontrivial (Cover p a) :=
  ⟨⟨basis p a ⟨0, hp.out.pos⟩, 0, (basis p a).ne_zero _⟩⟩

theorem Cover.algebraMap_injective [Nontrivial R] :
    Function.Injective (algebraMap R (Cover p a)) :=
  FaithfulSMul.algebraMap_injective R (Cover p a)

instance Cover.instCharP [Nontrivial R] [CharP R p] : CharP (Cover p a) p :=
  charP_of_injective_algebraMap (algebraMap_injective p a) p

end Basis

section Translate

variable (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [Nontrivial R] [CharP R p]

/-- Translating the root by `s` identifies the covers of `a - (s ^ p - s)` and of `a`. -/
def Cover.translate (a s : R) : Cover p (a - (s ^ p - s)) ≃ₐ[R] Cover p a :=
  AlgEquiv.ofAlgHom
    (lift p _ (root p a - algebraMap R _ s) (by
      rw [TauCeti.sub_algebraMap_pow_sub_self_eq, root_equation, ← map_sub]))
    (lift p a (root p _ + algebraMap R _ s) (by
      have h := root_equation p (a - (s ^ p - s))
      rw [add_pow_char, ← map_pow, add_sub_add_comm, h, ← map_sub, ← map_add, sub_add_cancel]))
    (hom_ext (by
      rw [AlgHom.comp_apply, lift_root, map_add, lift_root, AlgHom.commutes, sub_add_cancel]
      rfl))
    (hom_ext (by
      rw [AlgHom.comp_apply, lift_root, map_sub, lift_root, AlgHom.commutes, add_sub_cancel_right]
      rfl))

theorem Cover.translate_root (a s : R) :
    translate p a s (root p _) = root p a - algebraMap R _ s := by
  rw [translate, AlgEquiv.ofAlgHom_apply, lift_root]

variable [PerfectRing R p]

/-- Paper: Sch1 Theorem 9.3. The pole of `a` can be made small. For every `k` the cover of `a` is
also generated by a solution `y` of `y ^ p - y = a ^ (1 / p ^ k)`, and the powers of `y` are a
basis. -/
theorem Cover.exists_root_basis (a : R) (k : ℕ) :
    ∃ (y : Cover p a) (e : Module.Basis (Fin p) R (Cover p a)),
      y ^ p - y = algebraMap R _ ((iterateFrobeniusEquiv R p k).symm a) ∧
        (∀ i, e i = y ^ (i : ℕ)) ∧ ∃ s : R, y = root p a - algebraMap R _ s := by
  let s : R := (iterateFrobeniusEquiv R p k).symm (∑ j ∈ Finset.range k, a ^ p ^ j)
  have hs : s ^ p ^ k = ∑ j ∈ Finset.range k, a ^ p ^ j := by
    rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  have hb : (iterateFrobeniusEquiv R p k).symm a = a - (s ^ p - s) := by
    rw [RingEquiv.symm_apply_eq, map_sub, map_sub, map_pow, iterateFrobeniusEquiv_def,
      iterateFrobeniusEquiv_def, hs, sum_pow_char]
    have h1 := Finset.sum_range_succ (fun j => a ^ p ^ j) k
    have h2 := Finset.sum_range_succ' (fun j => a ^ p ^ j) k
    simp only [← pow_mul, ← pow_succ]
    rw [pow_zero, pow_one] at h2
    linear_combination h1 - h2
  refine ⟨root p a - algebraMap R _ s,
    (basis p (a - (s ^ p - s))).map (translate p a s).toLinearEquiv, ?_, ?_, s, rfl⟩
  · rw [TauCeti.sub_algebraMap_pow_sub_self_eq, root_equation, ← map_sub, hb]
  · intro i
    rw [Module.Basis.map_apply, basis_apply, AlgEquiv.toLinearEquiv_apply, map_pow,
      translate_root]

end Translate

section Perfect

variable (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [Nontrivial R] [CharP R p]
  [PerfectRing R p] {D : Type*} [CommRing D] [Algebra R D] [CharP D p] {b : R} {y : D}
  (e : Module.Basis (Fin p) R D)

/-- An Artin–Schreier algebra over a perfect ring is perfect. Frobenius is onto because the root
is the `p`-th power of `y - b ^ (1 / p)`. It is a surjective semilinear endomorphism of a finite
module, hence injective. -/
theorem perfect_of_basis (he : ∀ i, e i = y ^ (i : ℕ)) (hy : y ^ p - y = algebraMap R D b) :
    PerfectRing D p := by
  let r := frobeniusEquiv R p
  have hr (x : R) : (r.symm x) ^ p = x := frobeniusEquiv_symm_pow_p R p x
  have hroot : (y - algebraMap R D (r.symm b)) ^ p = y := by
    rw [sub_pow_char, ← map_pow, hr, ← hy, sub_sub_cancel]
  -- The linear map with the same values as Frobenius on the basis.
  let g : D →ₗ[R] D := e.constr ℕ fun i => e i ^ p
  have hg (x : D) : g (e.equivFun.symm fun i => (e.equivFun x i) ^ p) = x ^ p := by
    conv_rhs => rw [← e.sum_equivFun x, sum_pow_char]
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Module.Basis.constr_basis, smul_pow]
  have hsurj : Function.Surjective fun x : D => x ^ p := by
    intro x
    refine ⟨∑ i, algebraMap R D (r.symm (e.equivFun x i)) *
      (y - algebraMap R D (r.symm b)) ^ (i : ℕ), ?_⟩
    simp only
    conv_rhs => rw [← e.sum_equivFun x]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow, hr, ← pow_mul, mul_comm (i : ℕ), pow_mul, hroot, Algebra.smul_def,
      he]
  have hgs : Function.Surjective g := fun x => by
    obtain ⟨z, hz⟩ := hsurj x
    exact ⟨_, (hg z).trans hz⟩
  have : Module.Finite R D := .of_basis e
  have hgi := OrzechProperty.injective_of_surjective_endomorphism g hgs
  have hinj : Function.Injective (frobenius D p) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h0 : g (e.equivFun.symm fun i => (e.equivFun x i) ^ p) = g 0 := by
      rw [hg, map_zero]; exact hx
    have h1 := (LinearEquiv.symm_apply_eq _).mp (hgi h0)
    rw [map_zero] at h1
    refine e.equivFun.map_eq_zero_iff.mp (funext fun i => ?_)
    have h2 : r (e.equivFun x i) = r 0 := by
      rw [frobeniusEquiv_apply, map_zero]; exact congrFun h1 i
    exact r.injective h2
  exact ⟨⟨hinj, hsurj⟩⟩

instance Cover.instPerfectRing (a : R) : PerfectRing (Cover p a) p :=
  perfect_of_basis p (basis p a) (basis_apply p a) (root_equation p a)

end Perfect

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
