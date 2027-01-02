module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Finite
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceDivisibility
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceFactor
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceNorm
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integral

/-!
# Integral trace weights on a finite étale cover

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the Čech argument in
Sch1, Lemma 4.10, pp. 36–37, in the setting of SchPS, Theorem 7.9(iii), p. 42.

The diagonal idempotent has trace one over the left factor. Multiplying it by a
nonunit gives an integral tensor. Taking its trace puts the nonunit in the extension
of the trace ideal to the integral closure. Uniform power descent applied to a root
of the nonunit then produces a weight in the chosen integral model.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open TensorProduct Algebra.FormallyUnramified TauCeti.Perfectoid
open scoped NormedField Valued

section Diagonal

variable (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B]

private theorem diagonal_mul (z : B ⊗[R] B) :
    Algebra.TensorProduct.lmul' R z • elem R B = elem R B * z := by
  rw [mul_comm]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, add_smul, add_mul, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.smul_def,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    calc
      _ = (a ⊗ₜ[R] 1) * (b ⊗ₜ[R] 1) * elem R B := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      _ = (a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b) * elem R B := by
        rw [mul_assoc, mul_assoc, one_tmul_mul_elem]
      _ = _ := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The single vector e and the multiplication functional compute the trace of e. -/
private theorem trace_diagonal : finiteTrace B (B ⊗[R] B) (elem R B) = 1 := by
  let v : B ⊗[R] B →ₗ[B] B := (Algebra.TensorProduct.lmul'' R).toLinearMap
  rw [finiteTrace_formula (elem R B) (fun _ : Fin 1 => elem R B) (fun _ => v)]
  · rw [Fin.sum_univ_one]
    exact lmul_elem
  · intro z
    rw [Fin.sum_univ_one]
    exact diagonal_mul R B z

private theorem trace_tensor (a b : B) :
    finiteTrace B (B ⊗[R] B) (a ⊗ₜ[R] b) = a * algebraMap R B (finiteTrace R B b) := by
  have h := finiteTrace_change (AlgEquiv.refl : B ⊗[R] B ≃ₐ[B] B ⊗[R] B) b
  change _ = finiteTrace B (B ⊗[R] B) (1 ⊗ₜ[R] b) at h
  rw [show a ⊗ₜ[R] b = a • ((1 : B) ⊗ₜ[R] b) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, ← h, smul_eq_mul]

end Diagonal

section Localization

variable (p : ℕ) (A S : Type*) (R B : Type) [CommRing A] [CommRing S] [CommRing R]
    [CommRing B] [Algebra A S] [Algebra A R] [Algebra R B] [Algebra A B] [Algebra S B]
    [IsScalarTower A R B] [IsScalarTower A S B] [IsLocalization.Away (p : A) R]
    [IsLocalization.Away (p : S) B]

/-- Localize the left factor first, then identify the right factor by base change. -/
private theorem tensor_localization :
    ∃ _ : Algebra (S ⊗[A] S) (B ⊗[R] B),
      IsLocalization.Away (p : S ⊗[A] S) (B ⊗[R] B) ∧
      ∀ a b : S, algebraMap (S ⊗[A] S) (B ⊗[R] B) (a ⊗ₜ[A] b) =
        algebraMap S B a ⊗ₜ[R] algebraMap S B b := by
  let f : S ⊗[A] S →ₐ[S] B ⊗[A] S :=
    Algebra.TensorProduct.map (Algebra.ofId S B) (AlgHom.id A S)
  let tensorAlg := f.toAlgebra
  have hl : IsLocalization.Away (p : S ⊗[A] S) (B ⊗[A] S) := by
    have he : Algebra.algebraMapSubmonoid (S ⊗[A] S) (.powers (p : S)) =
        .powers (p : S ⊗[A] S) := by rw [Algebra.algebraMapSubmonoid_powers, map_natCast]
    rw [IsLocalization.Away, ← he]
    refine IsLocalization.tensorProduct_tensorProduct _ _ _ _ ?_
    ext b
    change f (1 ⊗ₜ[A] b) = 1 ⊗ₜ[A] b
    simp only [f, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid S (.powers (p : A))) B := by
    rw [Algebra.algebraMapSubmonoid_powers, map_natCast]
    infer_instance
  have hpush : Algebra.IsPushout A R S B :=
    (Algebra.isPushout_of_isLocalization (.powers (p : A)) R S B).symm
  let e : B ⊗[A] S ≃ₐ[B] B ⊗[R] B :=
    (Algebra.TensorProduct.cancelBaseChange A R B B S).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.IsPushout.equiv A R S B))
  refine ⟨(e.toRingEquiv.toRingHom.comp f.toRingHom).toAlgebra,
    (IsLocalization.isLocalization_iff_of_ringEquiv _ e.toRingEquiv).mp hl, ?_⟩
  intro a b
  change e (f (a ⊗ₜ[A] b)) = _
  change (algebraMap S B a ⊗ₜ[R] Algebra.IsPushout.equiv A R S B (1 ⊗ₜ[A] b)) = _
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]

end Localization

section Traces

variable (A : Type) (S : Type*) (R B : Type) [CommRing A] [CommRing S] [CommRing R] [CommRing B]
    [Algebra A S] [Algebra A R] [Algebra R B] [Algebra A B] [Algebra S B]
    [IsScalarTower A R B] [IsScalarTower A S B] [Module.Finite R B] [Algebra.Etale R B]

private theorem exists_trace_ideal :
    ∃ I : Ideal A, ∀ a : A, a ∈ I ↔
      ∃ b : S, finiteTrace R B (algebraMap S B b) = algebraMap A R a := by
  let t : S →ₗ[A] R :=
    ((finiteTrace R B).restrictScalars A).comp (IsScalarTower.toAlgHom A S B).toLinearMap
  exact ⟨(LinearMap.range t).comap (Algebra.linearMap A R), fun _ => Iff.rfl⟩

variable [IsIntegrallyClosedIn A R] [Algebra.IsIntegral A S]

/-- On pure tensors the left factor supplies an integral multiplier and the right
factor supplies a generator of the trace ideal. -/
private theorem trace_in_map (I : Ideal A)
    (hI : ∀ a : A, a ∈ I ↔ ∃ b : S, finiteTrace R B (algebraMap S B b) = algebraMap A R a)
    (f : S ⊗[A] S →+* B ⊗[R] B)
    (hf : ∀ a b : S, f (a ⊗ₜ[A] b) = algebraMap S B a ⊗ₜ[R] algebraMap S B b)
    (z : S ⊗[A] S) :
    ∃ w : integralClosure A B, w ∈ I.map (algebraMap A (integralClosure A B)) ∧
      (w : B) = finiteTrace B (B ⊗[R] B) (f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨u, hu, eu⟩ := hx
    obtain ⟨v, hv, ev⟩ := hy
    exact ⟨u + v, Ideal.add_mem _ hu hv, by rw [map_add, map_add, ← eu, ← ev]; rfl⟩
  | tmul a b =>
    have hi : IsIntegral A (algebraMap S B b) := (Algebra.IsIntegral.isIntegral b).algebraMap
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
      (finiteTrace_integral (R := R) hi)
    have hci := (hI c).mpr ⟨b, hc.symm⟩
    let u : integralClosure A B :=
      ⟨algebraMap S B a, (Algebra.IsIntegral.isIntegral (R := A) a).algebraMap⟩
    refine ⟨u * algebraMap A (integralClosure A B) c,
      Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem _ hci), ?_⟩
    rw [hf, trace_tensor, ← hc, ← IsScalarTower.algebraMap_apply A R B]
    rfl

end Traces

section Coefficients

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C]

private theorem nonunit_root {x : 𝒪[C]} (hx : ¬IsUnit x) {n : ℕ} (hn : 0 < n) :
    ∃ t : 𝒪[C], ¬IsUnit t ∧ t ^ n = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : C) hn
  have hmem : NormedField.valuation y ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg zero_le hn.ne').mp
    rw [← map_pow, hy]
    exact x.property
  let t : 𝒪[C] := ⟨y, hmem⟩
  have ht : t ^ n = x := Subtype.ext hy
  exact ⟨t, fun h => hx (ht ▸ h.pow n), ht⟩

variable (p : ℕ) [Fact p.Prime] (A : Type) (S : Type*) (R B : Type)
    [CommRing A] [CommRing S] [CommRing R] [CommRing B]
    [Algebra A S] [Algebra A R] [Algebra R B] [Algebra A B] [Algebra S B]
    [IsScalarTower A R B] [IsScalarTower A S B] [Module.Finite R B] [Algebra.Etale R B]
    [IsIntegrallyClosedIn A R] [Algebra.IsIntegral A S]
    [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : S) B]
    [IsIntegralPerfectoid p A] [IsIntegralPerfectoid p S]

private theorem coefficient_in_map (i : 𝒪[C] →+* A) (hpC : (p : C) ≠ 0)
    {x : 𝒪[C]} (hx : ¬IsUnit x) (I : Ideal A)
    (hI : ∀ a : A, a ∈ I ↔ ∃ b : S, finiteTrace R B (algebraMap S B b) = algebraMap A R a) :
    algebraMap A (integralClosure A B) (i x) ∈ I.map (algebraMap A (integralClosure A B)) := by
  obtain ⟨alg, hl, hf⟩ := tensor_localization p A S R B
  let f := algebraMap (S ⊗[A] S) (B ⊗[R] B)
  let j := (algebraMap A (S ⊗[A] S)).comp i
  obtain ⟨z, hz⟩ := nonunit_mul_idempotent_mem_range j hpC hx
    (fun N => exists_perfectoid_factor p A S S (Nat.succ_pos N)) (isIdempotentElem_elem R B)
  obtain ⟨w, hw, ew⟩ := trace_in_map A S R B I hI f hf z
  have he : f (j x) = algebraMap B (B ⊗[R] B) (algebraMap A B (i x)) := by
    change f (algebraMap A S (i x) ⊗ₜ[A] (1 : S)) = _
    rw [hf, map_one, ← IsScalarTower.algebraMap_apply A S B]
    rfl
  have eq : w = algebraMap A (integralClosure A B) (i x) := by
    apply Subtype.ext
    rw [ew]
    change f z = f (j x) * elem R B at hz
    rw [hz, he, ← Algebra.smul_def, map_smul, trace_diagonal, smul_eq_mul, mul_one]
    rfl
  exact eq ▸ hw

end Coefficients

section Closure

variable (p : ℕ) (A R B : Type) [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [IsLocalization.Away (p : A) R] [Module.Finite R B]

include R in
/-- Clearing denominators in a monic equation gives a numerator in the integral closure. -/
private theorem localization_closure :
    IsLocalization.Away (p : integralClosure A B) B := by
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · have hu := (IsLocalization.Away.algebraMap_isUnit (S := R) (p : A)).map (algebraMap R B)
    rw [map_natCast]
    rwa [map_natCast, map_natCast] at hu
  · intro b
    obtain ⟨⟨m, n, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (.powers (p : A)) b (Algebra.IsIntegral.isIntegral (R := R) b)
    refine ⟨n, ⟨_, hm⟩, ?_⟩
    change b * _ = ((p : A) ^ n) • b
    rw [Algebra.smul_def, map_pow, map_natCast, map_natCast, mul_comm]
  · intro a b h
    exact ⟨0, by rw [Subtype.ext h]⟩

end Closure

section Weight

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C]
    (p : ℕ) [Fact p.Prime] (A R B : Type) [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [IsLocalization.Away (p : A) R] [IsIntegrallyClosedIn A R] [IsIntegralPerfectoid p A]
    [Module.Finite R B] [Algebra.Etale R B] [FaithfulSMul R B]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. For an integral perfectoid model S of the
finite étale cover, every nonunit of the coefficient ring occurs as the trace of a weight
from S. The model need not be the entire integral closure. -/
theorem exists_trace_weight_of_integral (S : Type*) [CommRing S] [Algebra A S] [Algebra S B]
    [IsScalarTower A S B] [Algebra.IsIntegral A S] [IsLocalization.Away (p : S) B]
    [IsIntegralPerfectoid p S] (i : 𝒪[C] →+* A) {x : 𝒪[C]} (hx : ¬IsUnit x) :
    ∃ y : S, finiteTrace R B (algebraMap S B y) = algebraMap A R (i x) := by
  by_cases hpC : (p : C) = 0
  · have hz : (p : 𝒪[C]) = 0 := Subtype.ext hpC
    have hu := IsLocalization.Away.algebraMap_isUnit (S := R) (p : A)
    rw [← map_natCast i, hz, map_zero, map_zero, isUnit_zero_iff] at hu
    have hR := subsingleton_of_zero_eq_one hu
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨I, hI⟩ := exists_trace_ideal A S R B
  obtain ⟨n, hn, hpow⟩ := TowerTraceNorm.exists_pow_mem_of_mem_map_integralClosure.{0} R B
  obtain ⟨t, ht, htx⟩ := nonunit_root hx hn
  apply (hI (i x)).mp
  rw [← htx, map_pow]
  exact hpow A I (i t) (coefficient_in_map p A S R B i hpC ht I hI)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. If the integral closure in a faithful finite
étale algebra is integral perfectoid, each nonunit of the valuation ring is the trace of
an element integral over the base. -/
theorem exists_trace_weight [IsIntegralPerfectoid p (integralClosure A B)]
    (i : 𝒪[C] →+* A) {x : 𝒪[C]} (hx : ¬IsUnit x) :
    ∃ y : B, IsIntegral A y ∧ finiteTrace R B y = algebraMap A R (i x) := by
  have hloc := localization_closure p A R B
  obtain ⟨y, hy⟩ := exists_trace_weight_of_integral p A R B (integralClosure A B) i hx
  exact ⟨y, y.property, hy⟩

end Weight

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
