module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Topology.Algebra.Ring.Basic
import Masullo.PartIV.Chapter1.LocalCompletionComparison_GenericAlgebra_Imports

/-! Finite Galois expansions for Complete IV.1.6.3, p. 392.
The trace-dual coordinates recover the arithmetic coefficients even when
the idempotent is moved by the coefficient group. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent

open scoped TensorProduct
open Algebra.TensorProduct

variable {K L A B : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- The two commuting maps on the arithmetic and coefficient factors. -/
def combine (i : A →ₐ[K] B) (j : L →ₐ[K] B) : A ⊗[K] L →ₐ[K] B :=
  lift i j (fun _ _ ↦ Commute.all _ _)

/-- Evaluation of one pure tensor. -/
theorem combine_tmul (i : A →ₐ[K] B) (j : L →ₐ[K] B) (a : A) (b : L) :
    combine i j (a ⊗ₜ[K] b) = i a * j b := lift_tmul _ _ _ _ _

/-- Apply a K-linear functional to the coefficient factor. -/
def slice (A : Type*) [CommRing A] [Algebra K A] (f : L →ₗ[K] K) : A ⊗[K] L →ₗ[K] A :=
  (TensorProduct.rid K A).toLinearMap.comp (f.lTensor A)

/-- Coefficient extraction on a pure tensor. -/
theorem slice_tmul (f : L →ₗ[K] K) (a : A) (b : L) :
    slice A f (a ⊗ₜ[K] b) = f b • a := by
  simp only [slice, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul]

section Expansion

private theorem expand {ι : Type*} [Fintype ι] (b : Module.Basis ι K L)
    (z : A ⊗[K] L) : ∃ a : ι → A, z = ∑ t, a t ⊗ₜ[K] b t := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨fun t ↦ b.repr y t • x, ?_⟩
    simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, b.sum_repr]
  | add _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := hy
    exact ⟨fun t ↦ a t + c t, by simp only [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩

variable [IsGalois K L]

private theorem finite_stage (z : A ⊗[K] L) :
    ∃ J : FiniteGaloisIntermediateField K L, ∀ J' : FiniteGaloisIntermediateField K L,
      J ≤ J' → ∃ w : A ⊗[K] J', map (AlgHom.id K A) J'.toIntermediateField.val w = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨FiniteGaloisIntermediateField.adjoin K {y}, fun J h ↦
      ⟨x ⊗ₜ[K] (⟨y, h (FiniteGaloisIntermediateField.subset_adjoin _ _ rfl)⟩ : J), ?_⟩⟩
    rw [map_tmul]
    rfl
  | add _ _ hx hy =>
    obtain ⟨I, hi⟩ := hx
    obtain ⟨J, hj⟩ := hy
    refine ⟨I ⊔ J, fun T h ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hi T (le_sup_left.trans h)
    obtain ⟨y, rfl⟩ := hj T (le_sup_right.trans h)
    exact ⟨x + y, map_add _ _ _⟩

variable (i : A →ₐ[K] B) (j : L →ₐ[K] B)
  (s : Gal(L/K) → B →+* B)

private theorem stage_actions
    (hj : ∀ σ x, s σ (j x) = j (σ x)) (J : FiniteGaloisIntermediateField K L) :
    ∃ r : Gal(J/K) → Gal(L/K), ∀ σ x, s (r σ) (j (x : J)) = j (σ x : J) := by
  choose r hr using (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := J) L)
  refine ⟨r, fun σ x ↦ ?_⟩
  rw [hj]
  have h : (r σ).restrictNormal J = σ := hr σ
  exact congrArg j (((r σ).restrictNormal_commutes J x).symm.trans
    (congrArg (algebraMap J L) (DFunLike.congr_fun h x)))

end Expansion

section Trace

variable [FiniteDimensional K L] [IsGalois K L]
  (i : A →ₐ[K] B) (j : L →ₐ[K] B) (s : Gal(L/K) → B →+* B)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L)

private def project (t : ι) (z : B) : B :=
  ∑ σ : Gal(L/K), s σ (j (b.traceDual t) * z)

private theorem project_sum (hi : ∀ σ a, s σ (i a) = i a)
    (hj : ∀ σ x, s σ (j x) = j (σ x)) (a : ι → A) (t : ι) :
    project j s b t (∑ k, i (a k) * j (b k)) = i (a t) := by
  classical
  have h (k : ι) : (∑ σ : Gal(L/K), s σ (j (b.traceDual t) * (i (a k) * j (b k)))) =
      if k = t then i (a k) else 0 := by
    simp only [mul_left_comm (j (b.traceDual t)), map_mul, hi, hj, ← Finset.mul_sum]
    simp only [← map_mul, ← map_sum, ← trace_eq_sum_automorphisms,
      b.trace_traceDual_mul, apply_ite (algebraMap K L), apply_ite j, map_zero, map_one,
      mul_ite, mul_one, mul_zero]
  simp only [project, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem project_integral (hi : ∀ σ a, s σ (i a) = i a)
    (hj : ∀ σ x, s σ (j x) = j (σ x)) (a : ι → A)
    (h : IsIdempotentElem (∑ k, i (a k) * j (b k))) (t : ι) : IsIntegral K (i (a t)) := by
  rw [← project_sum i j s b hi hj a t]
  refine IsIntegral.sum _ fun σ _ ↦ ?_
  rw [map_mul, hj]
  refine ((Algebra.IsIntegral.isIntegral (R := K) (σ (b.traceDual t))).map j).mul ?_
  have hid := h.map (s σ)
  refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1), Polynomial.monic_X.mul
    (Polynomial.monic_X_sub_C 1), ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_one,
    mul_sub, hid.eq, mul_one, sub_self]

variable [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]

private theorem stage_closed (hi : ∀ σ a, s σ (i a) = i a)
    (hj : ∀ σ x, s σ (j x) = j (σ x)) (hs : ∀ σ, Continuous (s σ))
    (hc : IsClosed (Set.range i)) :
    IsClosed (Set.range (combine i j)) := by
  let b := Module.finBasis K L
  let p := project j s b
  have hp (t) : Continuous (p t) :=
    continuous_finsetSum Finset.univ fun σ _ ↦ (hs σ).comp
      (continuous_const (y := j (b.traceDual t)) |>.mul continuous_id)
  have he : Set.range (combine i j) =
      {z | (∑ t, p t z * j (b t)) = z} ∩ ⋂ t, p t ⁻¹' Set.range i := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨a, rfl⟩ := expand b w
      simp only [map_sum, combine_tmul]
      have h := project_sum i j s b hi hj a
      refine ⟨Finset.sum_congr rfl fun t _ ↦ congrArg (· * j (b t)) (h t),
        Set.mem_iInter.mpr fun t ↦ ⟨a t, (h t).symm⟩⟩
    · rintro ⟨hz, h⟩
      choose a ha using fun t ↦ (show p t z ∈ Set.range i from Set.mem_iInter.mp h t)
      refine ⟨∑ t, a t ⊗ₜ[K] b t, ?_⟩
      simp only [map_sum, combine_tmul, ha]
      exact hz
  rw [he]
  exact (isClosed_eq (continuous_finsetSum _ fun t _ ↦ (hp t).mul continuous_const)
    continuous_id).inter (isClosed_iInter fun t ↦ hc.preimage (hp t))

end Trace

section Descent

variable [IsGalois K L] (i : A →ₐ[K] B) (j : L →ₐ[K] B)
  (s : Gal(L/K) → B →+* B)

private theorem restrict_combine (J : FiniteGaloisIntermediateField K L) (w : A ⊗[K] J) :
    combine i j (map (AlgHom.id K A) J.toIntermediateField.val w) =
      combine i (j.comp J.toIntermediateField.val) w := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => rw [map_tmul, combine_tmul, combine_tmul]; rfl
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- A finite Galois expansion is unique and the coefficients of an
idempotent are integral over K. -/
theorem independent (hinj : Function.Injective i) (hi : ∀ σ a, s σ (i a) = i a)
    (hj : ∀ σ x, s σ (j x) = j (σ x)) :
    Function.Injective (combine i j) ∧
      ∀ z, IsIdempotentElem (combine i j z) → ∀ f : L →ₗ[K] K, IsIntegral K (slice A f z) := by
  suffices h : ∀ z, IsIdempotentElem (combine i j z) →
      (combine i j z = 0 → z = 0) ∧ ∀ f : L →ₗ[K] K, IsIntegral K (slice A f z) from
    ⟨(injective_iff_map_eq_zero _).mpr (fun z hz ↦
      (h z (hz.symm ▸ IsIdempotentElem.zero)).1 hz), fun z hz ↦ (h z hz).2⟩
  intro z hz
  obtain ⟨J, hJ⟩ := finite_stage z
  obtain ⟨w, rfl⟩ := hJ J le_rfl
  let b := Module.finBasis K J
  obtain ⟨a, rfl⟩ := expand b w
  let k := j.comp J.toIntermediateField.val
  obtain ⟨r, hr⟩ := stage_actions j s hj J
  have hr' (σ : Gal(J/K)) (x : J) : s (r σ) (k x) = k (σ x) := hr σ x
  rw [restrict_combine, map_sum] at hz ⊢
  simp only [combine_tmul] at hz ⊢
  constructor
  · intro he
    have ha (t) : a t = 0 := by
      apply hinj
      rw [← project_sum i k (s ∘ r) b (fun σ ↦ hi _) hr' a t]
      change ∑ σ, s (r σ) (k (b.traceDual t) * ∑ t, i (a t) * k (b t)) = _
      rw [show ∑ t, i (a t) * k (b t) = 0 from he]
      simp only [mul_zero, map_zero, Finset.sum_const_zero]
    simp only [ha, TensorProduct.zero_tmul, Finset.sum_const_zero, map_zero]
  · intro f
    rw [map_sum, map_sum]
    refine IsIntegral.sum _ fun t _ ↦ ?_
    rw [map_tmul, slice_tmul, Algebra.smul_def, AlgHom.id_apply]
    exact (isIntegral_algebraMap).mul ((isIntegral_algHom_iff i hinj).mp
      (project_integral i k (s ∘ r) b (fun σ ↦ hi _) hr' a hz t))

/-- Each element of the algebraic tensor image belongs to a closed
subring still inside that image. -/
theorem closed_stage [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    (hi : ∀ σ a, s σ (i a) = i a) (hj : ∀ σ x, s σ (j x) = j (σ x))
    (hs : ∀ σ, Continuous (s σ)) (hc : IsClosed (Set.range i)) (z : A ⊗[K] L) :
    ∃ P : Subring B, IsClosed (P : Set B) ∧ combine i j z ∈ P ∧
      (P : Set B) ⊆ Set.range (combine i j) := by
  obtain ⟨J, hJ⟩ := finite_stage z
  obtain ⟨w, rfl⟩ := hJ J le_rfl
  obtain ⟨r, hr⟩ := stage_actions j s hj J
  let k := j.comp J.toIntermediateField.val
  refine ⟨(combine i k).range.toSubring,
    stage_closed i k (s ∘ r) (fun σ ↦ hi _) hr (fun σ ↦ hs _) hc,
    ⟨w, (restrict_combine i j J w).symm⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨_, restrict_combine i j J t⟩

end Descent

end Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent
