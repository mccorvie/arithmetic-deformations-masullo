module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffine
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# The rings of the closed disc and of the circle are domains

Paper: Complete Theorem I.3.5.3.1, p. 102, for the rings; Sch1 Theorem 9.3 for their use. Let `A`
be a smooth ring which is free over the integers and whose fibre over the residue field is a
domain. The `p`-completion of the scalar extension of `A` to the ring of integers, with `p`
inverted, is a domain. This applies to the polynomials and to the Laurent polynomials in one
variable, which give the closed unit disc and the circle.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open Masullo.Foundations.PrismaticSite
open scoped TensorProduct NormedField Valued nonZeroDivisors

section Gauss
variable {O A k : Type} [CommRing O] [IsDomain O] [ValuationRing O] [CommRing A] [Field k]
  (π : O →+* k)

local notation "B" => O ⊗[ℤ] A

/-- Reduction of the coefficients. -/
private def reduce : B →ₐ[ℤ] k ⊗[ℤ] A :=
  Algebra.TensorProduct.map π.toIntAlgHom (AlgHom.id ℤ A)

private theorem reduce_smul (a : O) (x : B) :
    reduce π (a • x) = π a • reduce π x := by
  induction x with
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul b y =>
    rw [TensorProduct.smul_tmul', reduce, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
    exact congrArg (· ⊗ₜ[ℤ] y) (map_mul π a b)

private theorem reduce_repr {ι : Type} (b : Module.Basis ι ℤ A) (x : B) (i : ι) :
    (b.baseChange k).repr (reduce π x) i =
      π ((b.baseChange O).repr x i) := by
  induction x with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul r y =>
    rw [reduce, Algebra.TensorProduct.map_tmul, Module.Basis.baseChange_repr_tmul,
      Module.Basis.baseChange_repr_tmul, map_zsmul]
    rfl

/-- A nonzero element is a scalar times an element with nonzero reduction. -/
private theorem primitive [Module.Free ℤ A] {x : B} (hx : x ≠ 0) :
    ∃ (a : O) (y : B), x = a • y ∧ reduce π y ≠ 0 := by
  classical
  let b := (Module.Free.chooseBasis ℤ A)
  let e := b.baseChange O
  have hs : (e.repr x).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h ↦ hx (e.repr.map_eq_zero_iff.mp h)
  obtain ⟨i, hi, hm⟩ : ∃ i ∈ (e.repr x).support, ∀ j ∈ (e.repr x).support,
      e.repr x i ∣ e.repr x j := by
    generalize (e.repr x).support = s at hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => exact ⟨i, Finset.mem_singleton_self i, fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj]⟩
    | cons i s his hs ih =>
      obtain ⟨j, hj, hm⟩ := ih
      rcases ValuationRing.dvd_total (e.repr x i) (e.repr x j) with h | h
      · refine ⟨i, Finset.mem_cons_self _ _, fun k hk ↦ ?_⟩
        rcases Finset.mem_cons.mp hk with rfl | hk
        · exact dvd_rfl
        · exact h.trans (hm k hk)
      · refine ⟨j, Finset.mem_cons_of_mem hj, fun k hk ↦ ?_⟩
        rcases Finset.mem_cons.mp hk with rfl | hk
        · exact h
        · exact hm k hk
  have hd (j) : ∃ t, e.repr x j = e.repr x i * t := by
    by_cases h : j ∈ (e.repr x).support
    · exact hm j h
    · exact ⟨0, by rw [mul_zero, Finsupp.notMem_support_iff.mp h]⟩
  choose t ht using hd
  have h0 : e.repr x i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let f : _ →₀ O := Finsupp.onFinset (e.repr x).support t fun j hj ↦ by
    rw [Finsupp.mem_support_iff, ht j]
    exact mul_ne_zero h0 hj
  refine ⟨e.repr x i, e.repr.symm f, ?_, fun h ↦ ?_⟩
  · apply e.repr.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    ext j
    exact ht j
  · have h1 := reduce_repr π b (e.repr.symm f) i
    rw [h, map_zero, Finsupp.zero_apply, LinearEquiv.apply_symm_apply] at h1
    have h2 : t i = 1 := mul_left_cancel₀ h0 (by rw [← ht i, mul_one])
    change 0 = π (t i) at h1
    rw [h2, map_one] at h1
    exact zero_ne_one h1

/-- The order of divisibility by a scalar is additive in products. -/
private theorem dvd_mul_pow [Module.Free ℤ A] [IsDomain (k ⊗[ℤ] A)]
    (hπ : ∀ a, ¬ IsUnit a → π a = 0) (p : ℕ) {x y : B} {m n : ℕ}
    (hx : ¬ (p : B) ^ m ∣ x) (hy : ¬ (p : B) ^ n ∣ y) : ¬ (p : B) ^ (m + n) ∣ x * y := by
  have hp (k : ℕ) : (p : B) ^ k = algebraMap O B ((p : O) ^ k) := by
    rw [map_pow, map_natCast]
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ dvd_zero _)
  have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ dvd_zero _)
  obtain ⟨a, u, rfl, hu⟩ := primitive π hx0
  obtain ⟨b, v, rfl, hv⟩ := primitive π hy0
  have key {c : O} {w : B} {k : ℕ} (h : ¬ (p : B) ^ k ∣ c • w) :
      ∃ d, (p : O) ^ k = c * d ∧ π d = 0 := by
    have hc : ¬ (p : O) ^ k ∣ c := fun ⟨d, hd⟩ ↦ h ⟨algebraMap O B d * w, by
      rw [hp, ← mul_assoc, ← map_mul, ← hd, Algebra.smul_def]⟩
    obtain ⟨d, hd⟩ := (ValuationRing.dvd_total ((p : O) ^ k) c).resolve_left hc
    refine ⟨d, hd, hπ d fun hu ↦ hc ?_⟩
    exact hd ▸ (hu.mul_right_dvd.mpr dvd_rfl)
  obtain ⟨d, hd, -⟩ := key hx
  obtain ⟨d', hd', h0⟩ := key hy
  rintro ⟨z, hz⟩
  have ha : a ≠ 0 := fun h ↦ hx0 (by rw [h, zero_smul])
  have hb : b ≠ 0 := fun h ↦ hy0 (by rw [h, zero_smul])
  have h1 : (a * b) • (u * v) = (a * b) • ((d * d') • z) := by
    rw [← smul_mul_smul_comm, hz, hp, ← Algebra.smul_def, smul_smul, pow_add, hd, hd']
    congr 1
    ring
  have h2 : u * v = (d * d') • z :=
    (Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (mul_ne_zero ha hb))) h1
  have h3 := congrArg (reduce π) h2
  rw [reduce_smul, map_mul, map_mul, h0, mul_zero, zero_smul] at h3
  exact (mul_ne_zero hu hv) h3

/-- The completion of the scalar extension is a domain. -/
theorem completion_isDomain [Module.Free ℤ A] [IsDomain (k ⊗[ℤ] A)]
    (hπ : ∀ a, ¬ IsUnit a → π a = 0) (p : ℕ)
    (hp : ¬ IsUnit (p : O)) :
    IsDomain (AdicCompletion (Ideal.span {(p : B)}) B) := by
  have hs {x : AdicCompletion (Ideal.span {(p : B)}) B} (hx : x ≠ 0) :
      ∃ m, AdicCompletion.evalₐ _ m x ≠ 0 := by
    by_contra! h
    exact hx (AdicCompletion.ext_evalₐ fun n ↦ by rw [h n, map_zero])
  have hz (r : B) (m : ℕ) :
      Ideal.Quotient.mk (Ideal.span {(p : B)} ^ m) r = 0 ↔ (p : B) ^ m ∣ r := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hq (x : AdicCompletion (Ideal.span {(p : B)}) B) (n : ℕ) : ∃ r : B,
      ∀ m ≤ n, AdicCompletion.evalₐ _ m x = Ideal.Quotient.mk _ r := by
    obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (Submodule.fg_span_singleton (p : B)) n x
    refine ⟨r, fun m hm ↦ ?_⟩
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
      Ideal.mem_span_singleton] at hr
    obtain ⟨d, hd⟩ := hr
    have h := congrArg (AdicCompletion.evalₐ (Ideal.span {(p : B)}) m) hd
    have h0 : (p : B ⧸ Ideal.span {(p : B)} ^ m) ^ n = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, hz]
      exact pow_dvd_pow _ hm
    rw [map_sub, map_mul, map_pow, map_natCast, h0, zero_mul, sub_eq_zero] at h
    exact h.trans (AdicCompletion.evalₐ_of _ m r)
  have : NoZeroDivisors (AdicCompletion (Ideal.span {(p : B)}) B) := ⟨fun {x y} h ↦ by
    by_contra! hn
    obtain ⟨m, hm⟩ := hs hn.1
    obtain ⟨n, hn⟩ := hs hn.2
    obtain ⟨r, hr⟩ := hq x (m + n)
    obtain ⟨s, hs⟩ := hq y (m + n)
    rw [hr m (Nat.le_add_right m n), Ne, hz] at hm
    rw [hs n (Nat.le_add_left n m), Ne, hz] at hn
    refine dvd_mul_pow π hπ p hm hn ((hz _ _).mp ?_)
    rw [map_mul, ← hr _ le_rfl, ← hs _ le_rfl, ← map_mul, h, map_zero]⟩
  have : Nontrivial (AdicCompletion (Ideal.span {(p : B)}) B) := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have h1 := congrArg (AdicCompletion.evalₐ _ 1) h
    rw [map_zero, map_one, ← map_one (Ideal.Quotient.mk _), eq_comm, hz, pow_one] at h1
    obtain ⟨z, h1⟩ := h1
    have h2 := congrArg (reduce π) h1
    rw [map_one, map_mul, map_natCast, ← map_natCast (algebraMap k (k ⊗[ℤ] A)),
      ← map_natCast π,
      hπ _ hp, map_zero, zero_mul] at h2
    exact one_ne_zero h2
  exact NoZeroDivisors.to_isDomain _

end Gauss

section Rings
open CategoryTheory
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

private theorem polynomial_smooth : Algebra.Smooth ℤ (Polynomial ℤ) :=
  ⟨inferInstance, inferInstance⟩

/-- The integral polynomial ring in one variable, the coordinate ring of the affine line. -/
@[expose] def discRing : smoothZ.FullSubcategory :=
  ⟨CommRingCat.of (Polynomial ℤ), by exact polynomial_smooth⟩

/-- The integral Laurent polynomial ring in one variable, the coordinate ring of the
multiplicative group. -/
@[expose] def circleRing : smoothZ.FullSubcategory :=
  ⟨CommRingCat.of (LaurentPolynomial ℤ), by
    have : Algebra.Smooth (Polynomial ℤ) (LaurentPolynomial ℤ) :=
      Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial ℤ)
    have := polynomial_smooth
    exact Algebra.Smooth.comp ℤ (Polynomial ℤ) (LaurentPolynomial ℤ)⟩

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "Fibre" A:max =>
  GenericRing p.val (CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The ring of the affine generic fibre is a domain
when the integral algebra is free and its base change to fields is a domain. -/
theorem fibre_isDomain (A : smoothZ.FullSubcategory) [Module.Free ℤ A.obj]
    (hA : ∀ (k : Type) [Field k], IsDomain (k ⊗[ℤ] A.obj)) : IsDomain (Fibre A) := by
  have := hA (IsLocalRing.ResidueField 𝒪[c.C])
  have h : IsDomain (AdicCompletion (Ideal.span {(p.val : 𝒪[c.C] ⊗[ℤ] A.obj)})
      (𝒪[c.C] ⊗[ℤ] A.obj)) :=
    completion_isDomain (IsLocalRing.residue 𝒪[c.C])
      (fun a ha ↦ (IsLocalRing.residue_eq_zero_iff a).mpr ha) p.val c.nonunit.out
  have h1 : IsDomain (CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)) := h
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (Fibre A) (M := Submonoid.powers
    (p.val : CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)))
    (by rintro _ ⟨n, rfl⟩; exact pow_mem (affineModel_regular c A) n)

private theorem monoidAlgebra_isDomain (G : Type) [AddCommMonoid G] [UniqueSums G] (k : Type)
    [Field k] : IsDomain (k ⊗[ℤ] AddMonoidAlgebra ℤ G) := by
  have : IsDomain (AddMonoidAlgebra k G) := NoZeroDivisors.to_isDomain _
  exact (AddMonoidAlgebra.scalarTensorEquiv (M := G) ℤ k).toRingEquiv.toMulEquiv.isDomain _

/-- The ring of the closed unit disc is a domain. -/
theorem disc_isDomain : IsDomain (Fibre discRing) := by
  have : Module.Free ℤ discRing.obj := inferInstanceAs (Module.Free ℤ (Polynomial ℤ))
  exact fibre_isDomain c discRing fun k _ ↦ monoidAlgebra_isDomain ℕ k

/-- The ring of the circle is a domain. -/
theorem circle_isDomain : IsDomain (Fibre circleRing) := by
  have : Module.Free ℤ circleRing.obj := inferInstanceAs (Module.Free ℤ (LaurentPolynomial ℤ))
  exact fibre_isDomain c circleRing fun k _ ↦ monoidAlgebra_isDomain ℤ k

end Rings
end Masullo.Complete.BettiLattices.FormalGluing
