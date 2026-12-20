module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.Pi

/-!
# Transport differential operators by finite projective base change

Lift the operators and the primitives by a finite dual basis. The formula
on scalar extensions determines the operators independently of this choice.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open scoped TensorProduct
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

section
variable [Algebra R S] [Module.Finite R M] [Module.Projective R M]

/-- Dual coordinates of the base changed generators are defined over the source. -/
public theorem coordinates (t : M → N) (e : S ⊗[R] M ≃ₗ[S] N)
    (ht : ∀ s x, e (s ⊗ₜ[R] x) = s • t x) :
    ∃ (n : ℕ) (v : Fin n → M) (u : Fin n → N →ₗ[S] S),
      (∀ y, ∑ j, u j y • t (v j) = y) ∧
      ∀ j x, ∃ r, u j (t x) = algebraMap R S r := by
  classical
  obtain ⟨n,p,i,_,_,hi⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let a (j : Fin n) := (LinearMap.proj j).comp i
  let v (j : Fin n) := p (Pi.single j 1)
  let u (j : Fin n) := (((Algebra.linearMap R S).comp (a j)).liftBaseChange S).comp
    e.symm.toLinearMap
  have hu (j : Fin n) (s : S) (x : M) :
      u j (e (s ⊗ₜ[R] x)) = s * algebraMap R S (a j x) := by
    simp only [u, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.liftBaseChange_tmul, Algebra.linearMap_apply, smul_eq_mul]
  refine ⟨n,v,u,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
    | tmul s x =>
      have hd : ∑ j, a j x • v j = x := by
        rw [show (∑ j, a j x • v j) = p (∑ j, a j x • Pi.single j (1 : R)) by
          simp only [map_sum, map_smul, v]]
        have eq : ∑ j, a j x • Pi.single j (1 : R) = i x := by
          ext k
          rw [Finset.sum_apply, Finset.sum_eq_single k]
          · simp [a]
          · intro j _ h; simp [Pi.single_eq_of_ne (Ne.symm h)]
          · simp
        rw [eq]
        exact LinearMap.congr_fun hi x
      conv => rhs; rw [← hd]
      rw [TensorProduct.tmul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hu, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm, ht]
  · intro j x
    refine ⟨a j x, ?_⟩
    simpa only [ht, one_smul, one_mul] using hu j 1 x
end

section
variable [Module A N] {ι : Type u} (ρ : R →+* S) (α : A →+* S) (t : M → N)
  (D : ι → S →+ S)

/-- Lift commuting derivatives, commuting primitives and the test for constants. -/
public theorem liftOperators
    (hα : ∀ (a : A) (x : N), a • x = α a • x)
    (hm : ∀ i s r, D i (s * ρ r) = D i s * ρ r)
    (hl : ∀ i a s, D i (α a * s) = α a * D i s)
    (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (hp : ∀ i, ∃ H : S →+ S,
      (∀ a s, H (α a * s) = α a * H s) ∧ (∀ x, D i (H x) = x) ∧
      ∀ j, i ≠ j → ∀ x, D j (H x) = H (D j x))
    (q : S →+* S) (Q : N →+ N)
    (hf : ∀ x, (∀ i, D i x = 0) → q x = x)
    (hQ : ∀ s x, Q (s • t x) = q s • t x)
    {n : ℕ} (v : Fin n → M) (u : Fin n → N →ₗ[S] S)
    (hd : ∀ y, ∑ j, u j y • t (v j) = y)
    (hb : ∀ j x, ∃ r, u j (t x) = ρ r) :
    ∃ E : ι → N →ₗ[A] N,
      (∀ i s x, E i (s • t x) = D i s • t x) ∧
      (∀ i j x, E i (E j x) = E j (E i x)) ∧
      (∀ i, ∃ H : N →ₗ[A] N, (∀ x, E i (H x) = x) ∧
        ∀ j, i ≠ j → ∀ x, E j (H x) = H (E j x)) ∧
      (∀ x, (∀ i, E i x = 0) → Q x = x) := by
  let lift (F : S →+ S) (h : ∀ a s, F (α a * s) = α a * F s) : N →ₗ[A] N :=
    { toFun := fun x => ∑ k, F (u k x) • t (v k)
      map_add' := by
        intros
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [RingHom.id_apply, hα, map_smul, smul_eq_mul, h, Finset.smul_sum, mul_smul] }
  let E (i : ι) := lift (D i) (hl i)
  have hbase (i : ι) (s : S) (x : M) : E i (s • t x) = D i s • t x := by
    change ∑ k, D i (u k (s • t x)) • t (v k) = _
    conv => rhs; rw [← hd (t x), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨r,hr⟩ := hb k x
    rw [map_smul, smul_eq_mul, hr, hm, mul_smul]
  have he (i : ι) (j : Fin n) (x : N) : u j (E i x) = D i (u j x) := by
    conv => rhs; rw [← hd x, map_sum, map_sum]
    change u j (∑ k, D i (u k x) • t (v k)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨r,hr⟩ := hb j (v k)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hr, hm]
  refine ⟨E,hbase,?_,?_,?_⟩
  · intro i j x
    change ∑ k, D i (u k (E j x)) • t (v k) = ∑ k, D j (u k (E i x)) • t (v k)
    simp only [he, hc i j]
  · intro i
    obtain ⟨H,hL,hH,h⟩ := hp i
    refine ⟨lift H hL, ?_, ?_⟩
    · intro x
      change E i (∑ k, H (u k x) • t (v k)) = _
      simp only [map_sum, hbase, hH, hd]
    · intro j hj x
      change E j (∑ k, H (u k x) • t (v k)) = ∑ k, H (u k (E j x)) • t (v k)
      simp only [map_sum, hbase, h j hj, he]
  · intro x hx
    have h (k : Fin n) : q (u k x) = u k x :=
      hf _ fun i => (he i k x).symm.trans (by rw [hx, map_zero])
    conv => lhs; rw [← hd x, map_sum]
    simp only [hQ, h, hd]

end

end Masullo.ADIV.UncompletedCoefficientComparison.First
