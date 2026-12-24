module

public import Masullo.PartIV.Chapter1.LocalCompletionComparison_GenericAlgebra
public import Masullo.PartIV.Chapter1.PerfectedDisc
import Masullo.PartIV.Chapter1.LocalCompletionComparison_GenericApproximation_Imports

/-! Descent of idempotents through a completed algebraic extension.
After a single approximation the cubic iteration takes place in a closed
finite coefficient stage. No uniformity in the test is needed here. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent

open Masullo.ADIII TauCeti Huber Filter Topology LocalChart
open scoped TensorProduct

universe u

section Approximation

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

private theorem improve {e x : B} (he : IsIdempotentElem e) :
    (3 : B) * (e + x)^2 - 2 * (e + x)^3 =
      e + x^2 * ((3 - 6 * e) - 2 * x) := by
  linear_combination (1 - 2 * e - 6 * x) * he.eq

private theorem near_idempotent {e : B} (he : IsIdempotentElem e)
    (P : Subring B) (hb : Huber.IsBounded (P : Set B)) {q : B} (hq : q ∈ P)
    (hn : IsTopologicallyNilpotent q) {m : ℕ} (hm : q^m * (3 - 6 * e) ∈ P)
    (S : Subring B) (hc : IsClosed (S : Set B))
    (h : ∃ a ∈ P, e + q^(m+1) * a ∈ S) : e ∈ S := by
  have step (n : ℕ) : ∃ a ∈ P, e + q^n * q^(m+1) * a ∈ S := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using h
    | succ n ih =>
      obtain ⟨a, ha, hy⟩ := ih
      let x := q^n * q^(m+1) * a
      have hx : x ∈ P := P.mul_mem (P.mul_mem (P.pow_mem hq _) (P.pow_mem hq _)) ha
      have hb' : q^m * ((3 - 6 * e) - 2 * x) ∈ P := by
        rw [mul_sub]
        exact P.sub_mem hm (P.mul_mem (P.pow_mem hq _) (P.mul_mem (ofNat_mem P 2) hx))
      refine ⟨_, P.mul_mem (P.mul_mem (P.pow_mem hq n) (P.pow_mem ha 2)) hb', ?_⟩
      have hS := S.sub_mem (S.mul_mem (ofNat_mem S 3) (S.pow_mem hy 2))
        (S.mul_mem (ofNat_mem S 2) (S.pow_mem hy 3))
      rw [improve he] at hS
      convert hS using 1
      dsimp only [x]
      ring
  rw [← SetLike.mem_coe, ← hc.closure_eq, mem_closure_iff_nhds]
  intro V hV
  have ht : Continuous (fun y : B ↦ e + y * q^(m+1)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hv : (fun y : B ↦ e + y * q^(m+1)) ⁻¹' V ∈ 𝓝 0 :=
    ht.continuousAt.preimage_mem_nhds (by simpa only [zero_mul, add_zero] using hV)
  obtain ⟨n, hl⟩ := hb.exists_pow_mul_subset hn hv
  obtain ⟨a, ha, hs⟩ := step n
  exact ⟨_, hl ⟨_, rfl, _, ha, rfl⟩, by dsimp only; rw [mul_right_comm]; exact hs⟩

private theorem approx {e : B} (he : IsIdempotentElem e)
    (P : Subring B) (ho : IsOpen (P : Set B)) (hb : Huber.IsBounded (P : Set B))
    {q : B} (hq : q ∈ P) (hu : IsUnit q) (hn : IsTopologicallyNilpotent q)
    {T : Set B} (hd : Dense T)
    (h : ∀ b ∈ T, ∃ S : Subring B, IsClosed (S : Set B) ∧ b ∈ S ∧ (S : Set B) ⊆ T) :
    e ∈ T := by
  have ht : Tendsto (fun n : ℕ ↦ q^n * (3 - 6 * e)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hn.mul_const (3 - 6 * e)
  obtain ⟨m, hm⟩ := (ht.eventually_mem (ho.mem_nhds P.zero_mem)).exists
  obtain ⟨v, hv⟩ := (hu.pow (m+1)).exists_right_inv
  have openV : IsOpen {y | v * (y - e) ∈ P} :=
    ho.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  obtain ⟨y, hy, hp⟩ := hd.exists_mem_open openV ⟨e, by
    show v * (e - e) ∈ P
    rw [sub_self, mul_zero]
    exact P.zero_mem⟩
  obtain ⟨S, hc, hs, hl⟩ := h y hy
  exact hl (near_idempotent he P hb hq hn hm S hc ⟨_, hp, by
    rw [← mul_assoc, hv, one_mul, add_sub_cancel]; exact hs⟩)

end Approximation

section Coordinates

variable {R S A B : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra S B]

private def coord (ℓ : A →ₗ[R] R) : S ⊗[R] A →ₗ[S] S :=
  (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp (ℓ.baseChange S)

private theorem coord_tmul (ℓ : A →ₗ[R] R) (r : S) (x : A) :
    coord ℓ (r ⊗ₜ[R] x) = r * algebraMap R S (ℓ x) := by
  change Algebra.TensorProduct.rid R S S (ℓ.baseChange S (r ⊗ₜ[R] x)) = _
  rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]

private theorem reconstruct (P : Frame R A) (x : S ⊗[R] A) :
    ∑ i, coord (P.coord i) x • ((1 : S) ⊗ₜ[R] P.vec i) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp only [coord_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      mul_comm r, ← Algebra.smul_def]
    simp_rw [TensorProduct.smul_tmul (R := R) (R' := R)]
    rw [← TensorProduct.tmul_sum, P.reconstruct]
  | add a b ha hb => simp only [map_add, add_smul, Finset.sum_add_distrib, ha, hb]

private theorem closed_pull [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing S]
    [TopologicalSpace B] [IsModuleTopology S B]
    (P : Frame R A) (i : A →+* B) (e : (S ⊗[R] A) ≃ₐ[S] B)
    (he : ∀ a, e (1 ⊗ₜ[R] a) = i a) (hi : IsClosedEmbedding (algebraMap R S)) :
    Function.Injective i ∧ IsClosed (Set.range i) := by
  let c (t) := (coord (S := S) (P.coord t)).comp e.symm.toLinearMap
  have hc (t) (a) : c t (i a) = algebraMap R S (P.coord t a) := by
    change coord (P.coord t) (e.symm (i a)) = _
    rw [← he, e.symm_apply_apply, coord_tmul, one_mul]
  have hr (y : B) : ∑ t, c t y • i (P.vec t) = y := by
    have h := congrArg e (reconstruct P (e.symm y))
    rw [map_sum, e.apply_symm_apply] at h
    simp only [map_smul, he] at h
    exact h
  constructor
  · intro x y h
    have hxy (t) : P.coord t x = P.coord t y :=
      hi.injective (by rw [← hc, h, hc])
    rw [← P.reconstruct x, ← P.reconstruct y]
    simp only [hxy]
  have eq : Set.range i = ⋂ t, c t ⁻¹' Set.range (algebraMap R S) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact Set.mem_iInter.mpr fun t ↦ ⟨P.coord t x, (hc t x).symm⟩
    intro hy
    choose x hx using fun t ↦ (show c t y ∈ Set.range (algebraMap R S) from Set.mem_iInter.mp hy t)
    refine ⟨∑ t, x t • P.vec t, ?_⟩
    rw [map_sum]
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans (hr y)
    rw [← he, ← he, ← hx, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
      ← Algebra.smul_def, TensorProduct.smul_tmul]
  rw [eq]
  exact isClosed_iInter fun t ↦ hi.isClosed_range.preimage (IsModuleTopology.continuous_of_linearMap (c t))

end Coordinates

section FiniteAlgebraTopology

open Filter Topology Pointwise TauCeti.Huber

/-
Adapted from TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra, lines 85–188.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {B : Type*} [CommRing B] [Algebra A B] [TopologicalSpace B] [IsModuleTopology A B]
  [Module.Finite A B]

-- The multiplier ring of a finite spanning lattice contains a neighbourhood
-- of zero and preserves every member of the lattice neighbourhood basis.
private theorem bounded_order [IsTopologicalRing B] (P : PairOfDefinition A) :
    ∃ Q : Subring B, IsOpen (Q : Set B) ∧ Huber.IsBounded (Q : Set B) ∧
      ∀ a ∈ P.ringOfDefinition, algebraMap A B a ∈ Q := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  let M := Submodule.span P.ringOfDefinition (s : Set B)
  have hspan : Submodule.span A (M : Set B) = ⊤ := by
    rw [Submodule.span_span_of_tower, hs]
  have hb := P.hasBasis_nhds_zero_idealOfDefinition_pow_smul (Submodule.fg_span s.finite_toSet) hspan
  have hfg : (M * M).FG := by
    rw [Submodule.span_mul_span]
    exact Submodule.fg_span (s.finite_toSet.mul s.finite_toSet)
  obtain ⟨j, hj⟩ := P.exists_pow_smul_le M hfg (by rw [hspan]; exact Set.subset_univ _)
  refine ⟨M.leftOrder.toSubring, ?_, ?_, fun a ha ↦ M.leftOrder.algebraMap_mem ⟨a, ha⟩⟩
  · exact M.leftOrder.toSubring.toAddSubgroup.isOpen_of_mem_nhds
      (mem_of_superset (hb.mem_of_mem (i := j) trivial) (Submodule.smul_subset_leftOrder hj))
  rw [Huber.isBounded_iff]
  intro U hU
  obtain ⟨n, -, hn⟩ := hb.mem_iff.mp hU
  refine ⟨_, hb.mem_of_mem (i := n) trivial, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  apply hn
  change x * y ∈ P.idealOfDefinition ^ n • M
  rw [mul_comm]
  refine Submodule.smul_induction_on hx (fun r hr z hz ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (Submodule.mem_leftOrder_iff.mp hy z hz)
  · rw [mul_add]
    exact Submodule.add_mem _ ha hb

end FiniteAlgebraTopology

section Finite

variable {K L R A B T : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [CommRing R] [TopologicalSpace R] [CommRing T]
  (Z : UniformTateTest T) [Algebra R Z.carrier]
  [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A] [Algebra K A]
  [CommRing B] [Algebra Z.carrier B] [Module.Finite Z.carrier B] [Algebra.Etale Z.carrier B]
  [Algebra K B] (i : A →ₐ[K] B) (j : L →ₐ[K] B) (k : L →+* Z.carrier)

private theorem dense_pull [TopologicalSpace B] [IsTopologicalRing B] [IsModuleTopology Z.carrier B]
    (hj : ∀ x, j x = algebraMap Z.carrier B (k x))
    (hd : ∀ P : Subring Z.carrier, IsClosed (P : Set Z.carrier) →
      (∀ x, algebraMap R Z.carrier x ∈ P) → (∀ y, k y ∈ P) → ∀ z, z ∈ P)
    (e : (Z.carrier ⊗[R] A) ≃ₐ[Z.carrier] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = i a) :
    Dense (Set.range (combine i j)) := by
  let P := (combine i j).range.toSubring.topologicalClosure
  have hi (x) : i x ∈ P := Subring.le_topologicalClosure _ ⟨x ⊗ₜ[K] 1, by
    change combine i j (x ⊗ₜ[K] 1) = _
    rw [combine_tmul, map_one, mul_one]⟩
  have hc : Continuous (algebraMap Z.carrier B) := continuous_algebraMap _ _
  have hz (x) : algebraMap Z.carrier B x ∈ P := by
    apply hd (P.comap (algebraMap Z.carrier B)) (Subring.isClosed_topologicalClosure _ |>.preimage hc)
    · intro r
      change algebraMap Z.carrier B (algebraMap R Z.carrier r) ∈ P
      have eq : algebraMap Z.carrier B (algebraMap R Z.carrier r) = i (algebraMap R A r) := by
        rw [← he, ← e.commutes]
        change e ((algebraMap R Z.carrier r) ⊗ₜ[R] 1) = _
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      rw [eq]
      exact hi _
    · intro y
      change algebraMap Z.carrier B (k y) ∈ P
      rw [← hj]
      exact Subring.le_topologicalClosure _ ⟨1 ⊗ₜ[K] y, by
        change combine i j (1 ⊗ₜ[K] y) = _
        rw [combine_tmul, map_one, one_mul]⟩
  intro b
  obtain ⟨z, rfl⟩ := e.surjective b
  change e z ∈ P
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have h : x ⊗ₜ[R] y = x • ((1 : Z.carrier) ⊗ₜ[R] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, Algebra.smul_def, he]
    exact P.mul_mem (hz x) (hi y)
  | add _ _ h l => rw [map_add]; exact P.add_mem h l

private theorem finite_approx [TopologicalSpace B] [IsTopologicalRing B] [IsModuleTopology Z.carrier B]
    (d : B) (hd : IsIdempotentElem d)
    (h : Dense (Set.range (combine i j)))
    (hc : ∀ z, ∃ P : Subring B, IsClosed (P : Set B) ∧ combine i j z ∈ P ∧
      (P : Set B) ⊆ Set.range (combine i j)) :
    d ∈ Set.range (combine i j) := by
  obtain ⟨q, hq⟩ := IsTateRing.exists_isPseudoUniformizer (A := Z.carrier)
  have hq' := hq.map (continuous_algebraMap Z.carrier B)
  have hb : Huber.IsBounded (Z.plus : Set Z.carrier) :=
    (IsUniform.isBounded_powerBoundedSubring (A := Z.carrier)).subset Z.le_powerBounded
  obtain ⟨P, hP⟩ := exists_pairOfDefinition_ringOfDefinition_eq Z.plus Z.isOpen_plus hb
  obtain ⟨Q, ho, hbound, hQ⟩ := bounded_order (B := B) P
  rw [hP] at hQ
  refine approx hd Q ho hbound
    (hQ _ (Z.mem_plus_of_isTopologicallyNilpotent hq.isTopologicallyNilpotent)) hq'.isUnit
    hq'.isTopologicallyNilpotent h ?_
  rintro _ ⟨z, rfl⟩
  exact hc z

/-- Paper: Complete IV.1.6.3, p. 392. A single idempotent on the completed
base change of a finite étale algebra comes from the algebraic tensor product.
This uses only the closed embedding, density and individual lifts of Galois
automorphisms, without a choice of a uniform finite field of definition. -/
theorem algebraic_lift (hj : ∀ x, j x = algebraMap Z.carrier B (k x))
    (hd : ∀ P : Subring Z.carrier, IsClosed (P : Set Z.carrier) →
      (∀ x, algebraMap R Z.carrier x ∈ P) → (∀ y, k y ∈ P) → ∀ z, z ∈ P)
    (e : (Z.carrier ⊗[R] A) ≃ₐ[Z.carrier] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = i a)
    (hc : IsClosedEmbedding (algebraMap R Z.carrier))
    (hs : ∀ σ : Gal(L/K), ∃ (r : Z.carrier →+* Z.carrier) (s : B →+* B), Continuous r ∧
      (∀ z, s (algebraMap Z.carrier B z) = algebraMap Z.carrier B (r z)) ∧
      (∀ a, s (i a) = i a) ∧ (∀ x, s (j x) = j (σ x))) :
    Function.Injective (combine i j) ∧
      ∀ d : B, IsIdempotentElem d →
        ∃ z, combine i j z = d ∧ ∀ f : L →ₗ[K] K, IsIntegral K (slice A f z) := by
  let _ := moduleTopology Z.carrier B
  have : IsModuleTopology Z.carrier B := inferInstance
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing Z.carrier B
  have : ContinuousSMul Z.carrier B := ModuleTopology.continuousSMul Z.carrier B
  have : T2Space B := by
    have : Module.FinitePresentation Z.carrier B := .of_finite_of_finitePresentation Z.carrier B
    have : Module.Projective Z.carrier B := Module.Flat.projective_of_finitePresentation
    obtain ⟨_, -, g, -, hg, -⟩ := Module.Finite.exists_comp_eq_id_of_projective Z.carrier B
    exact .of_injective_continuous hg (IsModuleTopology.continuous_of_linearMap g)
  obtain ⟨P⟩ := frame_nonempty R A
  obtain ⟨hi, hclosed⟩ := closed_pull P i.toRingHom e he hc
  choose r s hr hbase hsi hsj using hs
  have hcs (σ) : Continuous (s σ) := by
    let f : B →ₛₗ[r σ] B :=
      { (s σ).toAddMonoidHom with
        map_smul' := fun a b ↦ by
          change s σ (a • b) = r σ a • s σ b
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, hbase] }
    exact IsModuleTopology.continuous_of_linearMapₛₗ (hr σ) f
  obtain ⟨hi', hi''⟩ := independent i j s hi hsi hsj
  refine ⟨hi', fun d h ↦ ?_⟩
  obtain ⟨z, rfl⟩ := finite_approx Z i j d h (dense_pull Z i j k hj hd e he)
    (closed_stage i j s hsi hsj hcs hclosed)
  exact ⟨z, rfl, hi'' z h⟩

end Finite

end Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent
