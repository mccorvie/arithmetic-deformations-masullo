module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.ConstantRank
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Finite projective trace and integral elements

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10.
Use a finite dual system. To check integrality we pad by a complementary
algebra and split only after faithfully flat base change.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open TensorProduct

section Algebra

variable {R B T D : Type} [CommRing R] [CommRing B] [CommRing T] [CommRing D]
    [Algebra R B] [Algebra R T] [Algebra T D]

private theorem units_sum {n : ℕ} (x : Fin n → R) :
    ∑ i, x i • (Pi.single i 1 : Fin n → R) = x := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem dual (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B] :
    ∃ (n : ℕ) (u : Fin n → B) (v : Fin n → B →ₗ[R] R), ∀ z : B, ∑ i, v i z • u i = z := by
  have : Module.FinitePresentation R B := .of_finite_of_finitePresentation R B
  have : Module.Projective R B := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R B
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨n, fun i => f (Pi.single i 1), fun i => (LinearMap.proj i).comp g, fun z => ?_⟩
  have e := congrArg f (units_sum (g z))
  simp only [map_sum, map_smul] at e
  exact e.trans (DFunLike.congr_fun hg z)

private theorem extend_sum {n : ℕ} (u : Fin n → B) (v : Fin n → B →ₗ[R] R)
    (x : B) (h : ∀ z, ∑ i, v i z • u i = x * z) (T : Type) [CommRing T] [Algebra R T]
    (z : T ⊗[R] B) :
    (∑ i, (((Algebra.linearMap R T).comp (v i)).liftBaseChange T) z •
      (1 ⊗ₜ[R] u i : T ⊗[R] B)) = (1 ⊗ₜ[R] x) * z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [mul_add, ← ha, ← hb, ← Finset.sum_add_distrib]
                     exact Finset.sum_congr rfl fun i _ => by rw [map_add, add_smul]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, Algebra.linearMap_apply,
      smul_eq_mul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]

private theorem compare {n m : ℕ} (u : Fin n → B) (v : Fin n → B →ₗ[R] R)
    (x : B) (h : ∀ z, ∑ i, v i z • u i = x * z)
    (e : T ⊗[R] B ≃ₐ[T] D) (w : Fin m → D) (r : Fin m → D →ₗ[T] T)
    (k : ∀ z, ∑ j, r j z • w j = z) :
    algebraMap R T (∑ i, v i (u i)) = ∑ j, r j (e (1 ⊗ₜ[R] x) * w j) := by
  let a (i : Fin n) := e (1 ⊗ₜ[R] u i)
  let l (i : Fin n) := (((Algebra.linearMap R T).comp (v i)).liftBaseChange T).comp
    e.symm.toLinearEquiv.toLinearMap
  have ha (i : Fin n) : algebraMap R T (v i (u i)) = l i (a i) := by
    change _ = (((Algebra.linearMap R T).comp (v i)).liftBaseChange T)
      (e.symm (e (1 ⊗ₜ[R] u i)))
    rw [e.symm_apply_apply, LinearMap.liftBaseChange_one_tmul]
    rfl
  have hl (y : D) : e (1 ⊗ₜ[R] x) * y = ∑ i, l i y • a i := by
    have hh := congrArg e (extend_sum u v x h T (e.symm y))
    simp only [map_sum, map_smul, map_mul, AlgEquiv.apply_symm_apply] at hh
    exact hh.symm
  rw [map_sum]
  calc
    _ = ∑ i, ∑ j, r j (a i) * l i (w j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha, ← congrArg (l i) (k (a i)), map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul (l i) _ _
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hl, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- The trace of multiplication on a finite étale algebra. -/
def finiteTrace (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B] : B →ₗ[R] R :=
  let h := (dual R B).choose_spec
  ∑ i, h.choose_spec.choose i ∘ₗ (LinearMap.mul R B (h.choose i))

variable [Module.Finite R B] [Algebra.Etale R B]

private theorem formula (x : B) :
    ∃ (n : ℕ) (u : Fin n → B) (v : Fin n → B →ₗ[R] R),
      (∀ z, ∑ i, v i z • u i = z) ∧ finiteTrace R B x = ∑ i, v i (u i * x) := by
  let h := (dual R B).choose_spec
  exact ⟨_, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec,
    by
      unfold finiteTrace
      rw [LinearMap.sum_apply]
      rfl⟩

/-- Compute the trace using any finite rank-one decomposition of multiplication.
In particular, one can multiply the vectors of a dual system by the input. -/
theorem finiteTrace_formula (x : B) {n : ℕ} (u : Fin n → B) (v : Fin n → B →ₗ[R] R)
    (h : ∀ z, ∑ i, v i z • u i = x * z) : finiteTrace R B x = ∑ i, v i (u i) := by
  obtain ⟨m, w, r, k, e⟩ := formula (R := R) x
  have a := compare u v x h (Algebra.TensorProduct.lid R B) w r k
  rw [Algebra.TensorProduct.lid_tmul, one_smul, Algebra.algebraMap_self_apply] at a
  exact e.trans ((Finset.sum_congr rfl fun i _ => by rw [mul_comm (w i) x]).trans a.symm)

theorem finiteTrace_change [Module.Finite T D] [Algebra.Etale T D]
    (e : T ⊗[R] B ≃ₐ[T] D) (x : B) :
    algebraMap R T (finiteTrace R B x) = finiteTrace T D (e (1 ⊗ₜ[R] x)) := by
  obtain ⟨n, u, v, h, hv⟩ := formula (R := R) x
  obtain ⟨m, w, r, k, hr⟩ := formula (R := T) (e (1 ⊗ₜ[R] x))
  rw [hv, hr]
  have hs (z : B) : ∑ i, v i z • (u i * x) = x * z := by
    simp only [← smul_mul_assoc, ← Finset.sum_mul, h, mul_comm z]
  exact (compare (fun i => u i * x) v x hs e w r k).trans
    (Finset.sum_congr rfl fun i _ => by rw [mul_comm])

private theorem split_formula {n : ℕ} (e : T ⊗[R] B ≃ₐ[T] (Fin n → T)) (x : B) :
    algebraMap R T (finiteTrace R B x) = ∑ j, e (1 ⊗ₜ[R] x) j := by
  obtain ⟨m, u, v, h, hv⟩ := formula (R := R) x
  rw [hv]
  have hs (z : B) : ∑ i, v i z • (u i * x) = x * z := by
    simp only [← smul_mul_assoc, ← Finset.sum_mul, h, mul_comm z]
  refine (compare (fun i => u i * x) v x hs e (fun j => Pi.single j 1)
    (fun j => LinearMap.proj j) units_sum).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.proj_apply, Pi.mul_apply, Pi.single_eq_same, mul_one]

/-- The unweighted trace on a fixed-rank cover, without any freeness hypothesis. -/
theorem finiteTrace_one {n : ℕ} (h : Module.rankAtStalk (R := R) B = n) :
    finiteTrace R B 1 = n := by
  obtain ⟨T, _, _, _, _, _, ⟨e⟩⟩ :=
    TauCeti.Algebra.exists_faithfullyFlat_etale_algEquiv_pi (ι := Fin n) (R := R) (S := B)
      (by simpa only [Nat.card_fin] using h)
  apply FaithfulSMul.algebraMap_injective R T
  rw [split_formula e, map_natCast]
  change ∑ j, e 1 j = (n : T)
  simp only [map_one, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_one]

private theorem split_integral {P : Type} [CommRing P] [Algebra P R] [Algebra P B]
    [IsScalarTower P R B] {n : ℕ} (e : T ⊗[R] B ≃ₐ[T] (Fin n → T))
    [FaithfulSMul R T] {x : B} (hx : IsIntegral P x) :
    IsIntegral P (finiteTrace R B x) := by
  let : Algebra P T := ((algebraMap R T).comp (algebraMap P R)).toAlgebra
  have : IsScalarTower P R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← isIntegral_algebraMap_iff (B := T), split_formula e]
  refine IsIntegral.sum _ fun j _ => ?_
  let f : B →ₐ[R] T := ((Pi.evalAlgHom T (fun _ : Fin n => T) j).comp e.toAlgHom
    |>.restrictScalars R).comp Algebra.TensorProduct.includeRight
  exact hx.map (f.restrictScalars P)

private theorem padded {P : Type} [CommRing P] [Algebra P R] [Algebra P B]
    [IsScalarTower P R B] (D : Type) [CommRing D] [Algebra R D] [Module.Finite R D]
    [Algebra.Etale R D] {n : ℕ} (h : Module.rankAtStalk (R := R) (B × D) = n)
    {x : B} (hx : IsIntegral P x) : IsIntegral P (finiteTrace R B x) := by
  let : Algebra P D := ((algebraMap R D).comp (algebraMap P R)).toAlgebra
  have : IsScalarTower P R D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨T, _, _, _, _, _, ⟨e⟩⟩ :=
    TauCeti.Algebra.exists_faithfullyFlat_etale_algEquiv_pi (ι := Fin n) (R := R) (S := B × D)
      (by simpa only [Nat.card_fin] using h)
  have he : finiteTrace R B x = finiteTrace R (B × D) (x, 0) := by
    obtain ⟨m, u, v, k, hv⟩ := formula (R := R) x
    apply FaithfulSMul.algebraMap_injective R T
    rw [hv, split_formula e]
    have hs (z : B × D) :
        ∑ i, v i z.1 • (u i * x, (0 : D)) = (x, 0) * z := by
      ext
      · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_mul, ← smul_mul_assoc,
          ← Finset.sum_mul, k, mul_comm z.1]
      · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_mul, smul_zero, Finset.sum_const_zero,
          zero_mul]
    refine (compare (fun i => (u i * x, (0 : D))) (fun i => (v i).comp (LinearMap.fst R B D))
      (x, 0) hs e (fun j => Pi.single j 1) (fun j => LinearMap.proj j) units_sum).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.proj_apply, Pi.mul_apply, Pi.single_eq_same, mul_one]
  rw [he]
  exact split_integral e (IsIntegral.pair hx isIntegral_zero)

/-- The trace preserves integrality over a subring, also for varying rank. -/
theorem finiteTrace_integral {P : Type} [CommRing P] [Algebra P R] [Algebra P B]
    [IsScalarTower P R B] {x : B} (hx : IsIntegral P x) : IsIntegral P (finiteTrace R B x) := by
  obtain ⟨n, e, he, het, h⟩ := TauCeti.Algebra.exists_etale_rankAtStalk_prod_pi_quotient_eq R B
  have (i : Fin n) : Algebra.Etale R (R ⧸ Ideal.span {1 - e i}) :=
    TauCeti.Algebra.Etale.quotient_span_singleton (he i).one_sub
  exact padded (R := R) (Π i, R ⧸ Ideal.span {1 - e i}) h hx

end Algebra

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
