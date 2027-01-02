module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.ConstantRank
import TauCeti.RingTheory.Norm.Projective
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Uniform descent of ideal membership through the integral closure

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for a finite étale
step of the tower. We pad to constant rank and specialize a norm polynomial
one summand at a time. We take the exponent to be the padded rank plus one.
-/

public section

open Polynomial TensorProduct

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTraceNorm

universe u v

section Splitting

variable {R : Type u} {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S] [Algebra.Etale R S] {n : ℕ}

private theorem split_norm (hn : Module.rankAtStalk (R := R) S = n) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : FaithfulSMul R T)
      (f : Fin n → S →ₐ[R] T), ∀ x : S,
        algebraMap R T (Algebra.projectiveNormTC R x) = ∏ i, f i x := by
  obtain ⟨T, _, _, _, _, _, ⟨e⟩⟩ :=
    TauCeti.Algebra.exists_faithfullyFlat_etale_algEquiv_pi
      (R := R) (S := S) (ι := Fin n) (by simpa only [Nat.card_fin] using hn)
  let f (i : Fin n) : S →ₐ[R] T :=
    (((Pi.evalAlgHom T (fun _ : Fin n => T) i).comp e.toAlgHom).restrictScalars R).comp
      Algebra.TensorProduct.includeRight
  refine ⟨T, _, _, inferInstance, f, fun x => ?_⟩
  rw [← Algebra.projectiveNorm_baseChange_tmul, ← Algebra.projectiveNorm_eq_of_algEquiv e,
    Algebra.projectiveNorm_eq_norm, TauCeti.Algebra.norm_pi, Algebra.norm_self]
  rfl

private theorem norm_scalar (hn : Module.rankAtStalk (R := R) S = n) (r : R) :
    Algebra.projectiveNormTC R (algebraMap R S r) = r ^ n := by
  obtain ⟨T, _, _, _, f, hf⟩ := split_norm hn
  apply FaithfulSMul.algebraMap_injective R T
  rw [hf, map_pow]
  simp only [AlgHom.commutes, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem norm_integral (hn : Module.rankAtStalk (R := R) S = n)
    {A : Type*} [CommRing A] [Algebra A R] [Algebra A S] [IsScalarTower A R S]
    {x : S} (hx : IsIntegral A x) : IsIntegral A (Algebra.projectiveNormTC R x) := by
  obtain ⟨T, _, _, _, f, hf⟩ := split_norm hn
  let : Algebra A T := ((algebraMap R T).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A R T)
    (FaithfulSMul.algebraMap_injective R T)).mp
  rw [IsScalarTower.toAlgHom_apply, hf]
  exact IsIntegral.prod _ fun i _ => hx.map (f i)

end Splitting

section Specialization

attribute [local instance] Polynomial.algebra

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra R S] [Algebra A S] [IsScalarTower A R S]
  [Module.Finite R S] [Module.Projective R S] {n : ℕ}

private theorem eval_norm_line (x y : S) (r : R) :
    (Algebra.projectiveNormTC R[X] ((1 : R[X]) ⊗ₜ[R] x + X ⊗ₜ[R] y)).eval r =
      Algebra.projectiveNormTC R (x + r • y) := by
  rw [← coe_aeval_eq_eval, ← Algebra.projectiveNorm_rTensor,
    ← Algebra.projectiveNorm_eq_of_algEquiv (Algebra.TensorProduct.lid R S)]
  simp only [map_add, Algebra.TensorProduct.rTensor, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one, aeval_X, Algebra.TensorProduct.lid_tmul, one_smul]

private theorem line_integral {x y : S} (hx : IsIntegral A x) (hy : IsIntegral A y) :
    IsIntegral A[X] ((1 : R[X]) ⊗ₜ[R] x + X ⊗ₜ[R] y) := by
  have h (z : S) (hz : IsIntegral A z) : IsIntegral A[X] ((1 : R[X]) ⊗ₜ[R] z) :=
    (hz.map (Algebra.TensorProduct.includeRight (R := R) (A := R[X]))).tower_top
  apply (h x hx).add
  have he : X ⊗ₜ[R] y = algebraMap A[X] (R[X] ⊗[R] S) X * ((1 : R[X]) ⊗ₜ[R] y) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Polynomial.algebraMap_def,
      coe_mapRingHom, map_X, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [he]
  exact isIntegral_algebraMap.mul (h y hy)

/-- Split over the polynomial base to descend the coefficients before specializing. -/
private theorem norm_line_lifts [Algebra.Etale R S] [IsIntegrallyClosedIn A R]
    (hn : Module.rankAtStalk (R := R) S = n) {x y : S}
    (hx : IsIntegral A x) (hy : IsIntegral A y) :
    ∃ p : A[X], ∀ a : A, algebraMap A R (p.eval a) =
      Algebra.projectiveNormTC R (x + algebraMap A R a • y) := by
  have hr : Module.rankAtStalk (R := R[X]) (R[X] ⊗[R] S) = n := by
    funext q
    rw [Module.rankAtStalk_baseChange, hn, Pi.natCast_apply, Pi.natCast_apply]
  have hi := norm_integral hr (line_integral (R := R) hx hy)
  obtain ⟨p, hp⟩ := (mem_lifts (f := algebraMap A R)
    (Algebra.projectiveNormTC R[X] ((1 : R[X]) ⊗ₜ[R] x + X ⊗ₜ[R] y))).mp
    ((lifts_iff_coeff_lifts _).mpr fun i =>
      (IsIntegrallyClosedIn.isIntegral_iff (R := A)).mp (hi.coeff i))
  refine ⟨p, fun a => ?_⟩
  rw [← eval₂_at_apply, ← eval_map, hp, eval_norm_line]

private theorem norm_step [Algebra.Etale R S] [IsIntegrallyClosedIn A R]
    (hn : Module.rankAtStalk (R := R) S = n) {x y : S}
    (hx : IsIntegral A x) (hy : IsIntegral A y) {I : Ideal A} {a : A} (ha : a ∈ I)
    (h : Algebra.projectiveNormTC R x ∈ algebraMap A R '' (I : Set A)) :
    Algebra.projectiveNormTC R (x + algebraMap A R a • y) ∈ algebraMap A R '' (I : Set A) := by
  obtain ⟨p, hp⟩ := norm_line_lifts hn hx hy
  obtain ⟨b, hb, he⟩ := h
  have hzero := hp 0
  rw [map_zero, zero_smul, add_zero] at hzero
  have hmem : p.eval 0 ∈ I := by
    rw [IsIntegralClosure.algebraMap_injective A A R (hzero.trans he.symm)]
    exact hb
  refine ⟨p.eval a, ?_, hp a⟩
  exact (I.sub_mem_iff_left hmem).mp
    (I.mem_of_dvd (sub_dvd_eval_sub a 0 p) (by rwa [sub_zero]))

end Specialization

section Padding

variable {R B E : Type*} [CommRing R] [CommRing B] [CommRing E]
  [Algebra R B] [Algebra R E] [Module.Finite R B] [FaithfulSMul R B]
  [Module.Finite R (B × E)] [Module.Projective R (B × E)]

/-- Every prime has a lift through the first factor, so the complementary idempotent
has nilpotent norm. Its norm is also idempotent and hence vanishes. -/
private theorem norm_complement (z : E) :
    Algebra.projectiveNormTC R ((0 : B), z) = 0 := by
  have hi : IsIdempotentElem ((0 : B), (1 : E)) := by
    simp only [IsIdempotentElem, Prod.mk_mul_mk, mul_zero, mul_one]
  have he : Algebra.projectiveNormTC R ((0 : B), (1 : E)) = 0 := by
    apply (hi.map _).eq_zero_of_isNilpotent
    refine nilpotent_iff_mem_prime.mpr fun p hp => Algebra.projectiveNorm_mem_iff.mpr ?_
    obtain ⟨q, hq, ho⟩ := Ideal.nonempty_primesOver (S := B) p
    exact ⟨q.comap (AlgHom.fst R B E), ⟨inferInstance, inferInstance⟩, q.zero_mem⟩
  have hmul : ((0 : B), z) = ((0 : B), (1 : E)) * ((0 : B), z) := by
    rw [Prod.mk_mul_mk, mul_zero, one_mul]
  rw [hmul, map_mul, he, zero_mul]

end Padding

section Descent

variable {A R B E : Type*} [CommRing A] [CommRing R] [CommRing B] [CommRing E]
  [Algebra A R] [IsIntegrallyClosedIn A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
  [Algebra R E] [Module.Finite R (B × E)] [Algebra.Etale R (B × E)] {n : ℕ}

/-- Translating the first coordinate by any element of the extended ideal preserves
membership of the norm in the image of the original ideal. Quantifying over the
starting point lets us compose translations in the addition case. -/
private theorem norm_translate [Algebra A E] [IsScalarTower A R E]
    [Module.Projective R (B × E)] (hn : Module.rankAtStalk (R := R) (B × E) = n)
    {I : Ideal A} {z : integralClosure A B}
    (hz : z ∈ I.map (algebraMap A (integralClosure A B))) {w : E} (hw : IsIntegral A w) :
    ∀ x : B, IsIntegral A x →
      Algebra.projectiveNormTC R (x, w) ∈ algebraMap A R '' (I : Set A) →
      Algebra.projectiveNormTC R (x + (z : B), w) ∈ algebraMap A R '' (I : Set A) := by
  change z ∈ Submodule.span (integralClosure A B)
    (algebraMap A (integralClosure A B) '' (I : Set A)) at hz
  induction hz using Submodule.closure_induction with
  | zero =>
    intro x _ h
    simpa only [Subalgebra.coe_zero, add_zero] using h
  | add b c _ _ hb hc =>
    intro x hx h
    rw [Subalgebra.coe_add, ← add_assoc]
    exact hc _ (hx.add b.property) (hb x hx h)
  | smul_mem b r hr =>
    obtain ⟨a, ha, rfl⟩ := hr
    intro x hx h
    have hi : IsIntegral A (x, w) := .pair hx hw
    have hj : IsIntegral A ((b : B), (0 : E)) := .pair b.property isIntegral_zero
    have he := norm_step hn hi hj ha h
    rw [IsScalarTower.algebraMap_smul, Algebra.smul_def, Prod.algebraMap_apply,
      Prod.mk_mul_mk, mul_zero, Prod.mk_add_mk, add_zero] at he
    rw [smul_eq_mul, mul_comm]
    exact he

private theorem padded_descent [Module.Finite R B] [FaithfulSMul R B]
    (hn : Module.rankAtStalk (R := R) (B × E) = n) (I : Ideal A) (a : A)
    (ha : algebraMap A (integralClosure A B) a ∈ I.map (algebraMap A (integralClosure A B))) :
    a ^ n ∈ I := by
  have : Module.FinitePresentation R (B × E) :=
    .of_finite_of_finitePresentation R (B × E)
  have : Module.Projective R (B × E) := Module.Flat.projective_of_finitePresentation
  let : Algebra A E := ((algebraMap R E).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hzero : Algebra.projectiveNormTC R ((0 : B), algebraMap A E a) ∈
      algebraMap A R '' (I : Set A) :=
    ⟨0, I.zero_mem, (map_zero _).trans (norm_complement _).symm⟩
  have h := norm_translate hn ha isIntegral_algebraMap 0 isIntegral_zero hzero
  rw [zero_add] at h
  change Algebra.projectiveNormTC R (algebraMap A (B × E) a) ∈ _ at h
  rw [IsScalarTower.algebraMap_apply A R (B × E), norm_scalar hn, ← map_pow] at h
  obtain ⟨b, hb, he⟩ := h
  exact IsIntegralClosure.algebraMap_injective A A R he ▸ hb

end Descent

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary ideal descent for finite étale towers.
For a faithful finite étale algebra `B` over `R`, one positive exponent works for every
integrally closed subring `A` of `R`. If the image of `a` belongs to the extension of `I`
to the integral closure of `A` in `B`, then the corresponding power of `a` belongs to `I`. -/
theorem exists_pow_mem_of_mem_map_integralClosure (R B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] [Module.Finite R B] [Algebra.Etale R B] [FaithfulSMul R B] :
    ∃ n : ℕ, 0 < n ∧ ∀ (A : Type v) [CommRing A] [Algebra A R] [IsIntegrallyClosedIn A R]
      [Algebra A B] [IsScalarTower A R B] (I : Ideal A) (a : A),
      algebraMap A (integralClosure A B) a ∈ I.map (algebraMap A (integralClosure A B)) →
      a ^ n ∈ I := by
  obtain ⟨n, e, _, _, hn⟩ :=
    TauCeti.Algebra.exists_etale_rankAtStalk_prod_pi_quotient_eq R B
  -- The extra factor covers rank zero, including the zero ring.
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  intro A _ _ _ _ _ I a ha
  rw [pow_succ]
  exact I.mul_mem_right a (padded_descent hn I a ha)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTraceNorm
