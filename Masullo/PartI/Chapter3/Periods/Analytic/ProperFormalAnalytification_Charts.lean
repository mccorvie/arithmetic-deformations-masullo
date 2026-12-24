module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Huber.Restricted.Noetherian
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Pair.Completion
public import TauCeti.RingTheory.Huber.WeightedEval.Completion
public import Mathlib.RingTheory.FiniteType

/-!
# Coordinate-bounded algebraic charts

Complete I.3.5.3.2, p. 103, and Sch1 9.3, p. 75. We use a unit Tate variable
for each scaled coordinate πⁿXᵢ, and impose the original relations after
substituting π⁻ⁿTᵢ. The quotient pair retains its ring of integral elements.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti Huber ValuationSpectrum CategoryTheory Topology Filter
open scoped NormedField Valued

/-- Complete separated sheafy pairs. No finiteness condition is imposed on tests. -/
structure Test where
  R : Type
  [comm : CommRing R]
  [uniform : UniformSpace R]
  [add : IsUniformAddGroup R]
  [top : IsTopologicalRing R]
  [complete : CompleteSpace R]
  [sep : T0Space R]
  [huber : IsHuberRing R]
  pair : Pair R
  sheaf : IsSheafyForEveryPresentation pair.plus

attribute [instance] Test.comm Test.uniform Test.add Test.top Test.complete Test.sep Test.huber

/-- The adic space of a test pair. -/
@[expose] def Test.space (B : Test) := AdicSpace.ofPair B.pair B.sheaf

/-- The complete sheafy pair of a strongly noetherian Tate ring. -/
@[expose] def Test.ofStrong {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T0Space D]
    [IsStronglyNoetherian D] (S : Pair D) : Test where
  R := D
  pair := S
  sheaf := isSheafyForEveryPresentation_of_isStronglyNoetherian S.isRingOfIntegralElements

/-- The complete sheafy pair obtained by dividing by a closed ideal. -/
@[expose] def Test.quotient {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T0Space D]
    [IsStronglyNoetherian D] (S : Pair D) (J : Ideal D) (h : IsClosed (J : Set D)) : Test :=
  let _ := IsTopologicalAddGroup.rightUniformSpace (D ⧸ J)
  have _ : IsUniformAddGroup (D ⧸ J) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (D ⧸ J) := QuotientAddGroup.completeSpace_right _ J.toAddSubgroup
  have _ : T1Space (D ⧸ J) := (Ideal.Quotient.t1Space_iff J).mpr h
  have _ := IsStronglyNoetherian.quotient J h
  Test.ofStrong (S.quotient J)

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A]

/-- The base field with plus ring its valuation ring. -/
@[expose] def base (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : Pair K :=
  Pair.powerBounded K

theorem base_plus : (base K).plus = 𝒪[K] := by
  rw [base, Pair.powerBounded_plus, powerBoundedSubring_eq_integer]

/-- An algebraic map with a continuous integral restriction to the base field. -/
@[expose] def OverField {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra K A]
    (B : Test) (φ : A →+* B.R) : Prop :=
  ∃ c : Pair.Hom (base K) B.pair, ∀ k : K, φ (algebraMap K A k) = c.toRingHom k

/-- A finite polynomial presentation together with a choice of radii. -/
structure Presentation (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CommRing A] [Algebra K A] where
  π : K
  pseudo : IsPseudoUniformizer π
  d : ℕ
  q : MvPolynomial (Fin d) K →ₐ[K] A
  onto : Function.Surjective q

namespace Presentation

open MvPolynomial

/-- Every finite type algebra admits such a presentation. -/
theorem exists_of_finiteType (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {π : K} (h : IsPseudoUniformizer π) :
    ∃ P : Presentation K A, P.π = π := by
  obtain ⟨d, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K A)
  exact ⟨⟨π, h, d, q, hq⟩, rfl⟩

variable (P : Presentation K A) (n : ℕ)

/-- The functions which must be integral on the nth chart. -/
@[expose] def coord (i : Fin P.d) := algebraMap K A (P.π ^ n) * P.q (X i)

/-- The radius condition with respect to the given (possibly nonmaximal) plus ring. -/
@[expose] def Bounded (B : Test) (φ : A →+* B.R) : Prop :=
  ∀ i, φ (P.coord n i) ∈ B.pair.plus

theorem bounded_mono {n m : ℕ} (hn : n ≤ m) {B : Test} {φ : A →+* B.R}
    (hφ : OverField (K := K) B φ) (h : P.Bounded n B φ) : P.Bounded m B φ := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hp : P.π ∈ (base K).plus := by
    rw [base, Pair.powerBounded_plus, mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one]
    exact (isPseudoUniformizer_iff_norm_lt_one.mp P.pseudo).2.le
  intro i
  rw [coord, add_comm n k, pow_add, map_mul (algebraMap K A), mul_assoc, map_mul, hc]
  exact mul_mem (c.map_mem_plus _ (pow_mem hp k)) (h i)

theorem eventually_bounded (B : Test) (φ : A →+* B.R) (hφ : OverField (K := K) B φ) :
    ∀ᶠ m in atTop, P.Bounded m B φ := by
  obtain ⟨c, hc⟩ := hφ
  apply eventually_all.mpr
  intro i
  have ht : Tendsto (fun m : ℕ => (c.toRingHom P.π) ^ m) atTop (𝓝 0) :=
    (IsPseudoUniformizer.map c.continuous_toRingHom P.pseudo).isTopologicallyNilpotent
  have h := ht.mul_const (φ (P.q (X i)))
  rw [zero_mul] at h
  simp only [coord, map_mul, hc, map_pow]
  exact h.eventually (B.pair.isRingOfIntegralElements.isOpen.mem_nhds (zero_mem B.pair.plus))

local notation "Tate" => restrictedMvPowerSeriesCompletion P.d K
local notation "wt" => fun _ : Fin P.d => ({1} : Set K)

/-- The closed unit polydisc pair before imposing relations. -/
@[expose] def disc : Pair Tate :=
  ((base K).weighted (k := P.d) isWeightFamily_one_weight).completion

/-- The unit Tate variable. -/
@[expose] def varT (i : Fin P.d) : Tate := ↑(weightedX wt isWeightFamily_one_weight i)

theorem varT_mem (i : Fin P.d) : P.varT i ∈ P.disc.plus := by
  simpa only [disc, varT, map_one, one_mul, UniformSpace.Completion.coe_one,
    UniformSpace.Completion.coe_mul] using
    (base K).weightedC_mul_weightedX_mem_weighted_completion_plus (k := P.d)
      isWeightFamily_one_weight (i := i) (Set.mem_singleton (1 : K))

/-- Substitution of π⁻ⁿT into the algebraic polynomial ring. -/
def subst : MvPolynomial (Fin P.d) K →+* Tate :=
  eval₂Hom (algebraMap K Tate) (fun i => algebraMap K Tate (P.π ^ n)⁻¹ * P.varT i)

theorem subst_C (k : K) : P.subst n (C k) = algebraMap K Tate k := eval₂Hom_C ..

theorem subst_X (i : Fin P.d) :
    P.subst n (X i) = algebraMap K Tate (P.π ^ n)⁻¹ * P.varT i := eval₂Hom_X' (algebraMap K Tate) (fun j => algebraMap K Tate (P.π ^ n)⁻¹ * P.varT j) i

/-- The extension of the ideal of relations to the Tate algebra. -/
def relations : Ideal Tate := (RingHom.ker P.q.toRingHom).map (P.subst n)

/-- The extended ideal is already closed, by strong noetherianity. -/
theorem closed_relations : IsClosed (P.relations n : Set Tate) :=
  Ideal.isClosed_restrictedMvPowerSeriesCompletion _

/-- The quotient Tate algebra with the integral closure of the image plus ring. -/
@[expose] def chart : Test := Test.quotient P.disc (P.relations n) (P.closed_relations n)

/-- Projection from the free polydisc pair. -/
def proj : Pair.Hom P.disc (P.chart n).pair := P.disc.quotientHom (P.relations n)

theorem proj_eq : (P.proj n).toRingHom = Ideal.Quotient.mk (P.relations n) :=
  Pair.Hom.toRingHom_quotientHom _ _

local notation "mkT" => Pair.Hom.toRingHom (proj P n)

private theorem ker_le :
    RingHom.ker P.q.toRingHom ≤ RingHom.ker ((mkT).comp (P.subst n)) := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply, proj_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (P.subst n) hx)

/-- The tautological algebraic point of a bounded chart. -/
def point : A →+* (P.chart n).R :=
  RingHom.liftOfSurjective P.q.toRingHom P.onto ⟨_, P.ker_le n⟩

theorem point_q (x : MvPolynomial (Fin P.d) K) :
    P.point n (P.q x) = mkT (P.subst n x) :=
  RingHom.liftOfSurjective_comp_apply _ P.onto ⟨_, P.ker_le n⟩ x

theorem point_scalar (k : K) : P.point n (algebraMap K A k) = mkT (algebraMap K Tate k) := by
  rw [← P.q.commutes, algebraMap_eq, point_q, subst_C]

theorem point_coord (i : Fin P.d) : P.point n (P.coord n i) = mkT (P.varT i) := by
  rw [coord, map_mul, point_scalar, point_q, subst_X, ← map_mul, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ (pow_ne_zero n P.pseudo.isUnit.ne_zero), map_one, one_mul]

theorem point_over : OverField (K := K) (P.chart n) (P.point n) := by
  let c : Pair.Hom (base K) P.disc :=
    (base K).weightedCompletionHom (k := P.d) isWeightFamily_one_weight
  have hc : c.toRingHom = algebraMap K Tate :=
    Pair.Hom.toRingHom_weightedCompletionHom _ _
  refine ⟨(P.proj n).comp c, fun k => ?_⟩
  rw [Pair.Hom.toRingHom_comp, hc, point_scalar, RingHom.comp_apply]

theorem point_bounded : P.Bounded n (P.chart n) (P.point n) :=
  fun i => by
    rw [point_coord]
    exact (P.proj n).map_mem_plus _ (P.varT_mem i)


section Evaluation

variable {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T0Space D] {S : Pair D}

private theorem disc_eval (c : Pair.Hom (base K) S) (x : Fin P.d → D)
    (hx : ∀ i, x i ∈ S.plus) :
    ∃ e : Pair.Hom P.disc S,
      (∀ k : K, e.toRingHom (algebraMap K Tate k) = c.toRingHom k) ∧
      ∀ i, e.toRingHom (P.varT i) = x i := by
  have hb := isWeightBounded_one_weight_of_mem_plus c.toRingHom S hx
  let ψ : Tate →+* D :=
    weightedEvalHomCompletion isWeightFamily_one_weight c.continuous_toRingHom.continuousAt hb
  have hψ : Continuous ψ := continuous_weightedEvalHomCompletion _ _ _
  have hC (a : K) : ψ (algebraMap K Tate a) = c.toRingHom a := by
    rw [algebraMap_completion_weightedRestrictedSubring_apply, weightedEvalHomCompletion_coe,
      weightedEvalHom_weightedC]
  have hX (i : Fin P.d) : ψ (P.varT i) = x i := by
    rw [varT, weightedEvalHomCompletion_coe, weightedEvalHom_weightedX]
  refine ⟨⟨ψ, hψ, ?_⟩, hC, hX⟩
  apply (base K).weighted_completion_plus_le_comap isWeightFamily_one_weight S hψ
  · intro a ha
    rw [weightedEvalHomCompletion_coe, weightedEvalHom_weightedC]
    exact c.map_mem_plus a ha
  · intro i t ht
    obtain rfl : t = 1 := Set.mem_singleton_iff.mp ht
    rw [map_one, one_mul, weightedEvalHomCompletion_coe, weightedEvalHom_weightedX]
    exact hx i

private theorem eval_relations (φ : A →+* D) (hφ : ∃ c : Pair.Hom (base K) S,
    ∀ k : K, φ (algebraMap K A k) = c.toRingHom k)
    (hb : ∀ i, φ (P.coord n i) ∈ S.plus) :
    ∃ e : Pair.Hom P.disc S, e.toRingHom.comp (P.subst n) = φ.comp P.q.toRingHom := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨e, he, hx⟩ := P.disc_eval (S := S) c (fun i => φ (P.coord n i)) hb
  refine ⟨e, MvPolynomial.ringHom_ext ?_ ?_⟩
  · intro k
    simp only [RingHom.comp_apply, subst_C, he, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [← algebraMap_eq, P.q.commutes, hc]
  · intro i
    simp only [RingHom.comp_apply, subst_X, map_mul, he, hx, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    rw [← hc, ← map_mul, coord, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero n P.pseudo.isUnit.ne_zero), map_one, one_mul]

/-- Pair-level lifting needs no sheaf assumption on the complete target. -/
theorem lift_exists (φ : A →+* D) (hφ : ∃ c : Pair.Hom (base K) S,
    ∀ k : K, φ (algebraMap K A k) = c.toRingHom k)
    (hb : ∀ i, φ (P.coord n i) ∈ S.plus) :
    ∃ g : Pair.Hom (P.chart n).pair S, g.toRingHom.comp (P.point n) = φ := by
  obtain ⟨e, he⟩ := P.eval_relations n (S := S) φ hφ hb
  have hk : P.relations n ≤ RingHom.ker e.toRingHom := by
    rw [relations, Ideal.map_le_iff_le_comap]
    intro x hx
    change (e.toRingHom.comp (P.subst n)) x = 0
    rw [he, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  let g : Pair.Hom (P.chart n).pair S := Pair.Hom.quotientLift _ e hk
  have hg : g.comp (P.proj n) = e := Pair.Hom.quotientLift_comp_quotientHom _ _ hk
  refine ⟨g, RingHom.ext fun a => ?_⟩
  obtain ⟨x, rfl⟩ := P.onto a
  rw [RingHom.comp_apply, point_q, ← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, hg]
  exact DFunLike.congr_fun he x

variable {B : Test}

/-- Continuous pair maps out of the chart are determined on algebraic functions. -/
theorem pair_ext {f g : Pair.Hom (P.chart n).pair B.pair}
    (h : f.toRingHom.comp (P.point n) = g.toRingHom.comp (P.point n)) : f = g := by
  have he : (f.comp (P.proj n)).toRingHom = (g.comp (P.proj n)).toRingHom := by
    apply completion_weightedRestrictedSubring_ringHom_ext_of_continuous
      isWeightFamily_one_weight (f.comp (P.proj n)).continuous_toRingHom
      (g.comp (P.proj n)).continuous_toRingHom
    · intro a
      have ha := DFunLike.congr_fun h (algebraMap K A a)
      rw [RingHom.comp_apply, RingHom.comp_apply, point_scalar,
        algebraMap_completion_weightedRestrictedSubring_apply] at ha
      rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp]
      exact ha
    · intro i
      have hi := DFunLike.congr_fun h (P.coord n i)
      rw [RingHom.comp_apply, RingHom.comp_apply, point_coord] at hi
      rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp]
      exact hi
  apply Pair.Hom.ext
  have hs : Function.Surjective mkT := by
    rw [proj_eq]
    exact Ideal.Quotient.mk_surjective
  ext x
  obtain ⟨t, rfl⟩ := hs x
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp] at he
  exact DFunLike.congr_fun he t

/-- Universal property of the quotient chart, including the plus condition. -/
theorem existsUnique_pair (φ : A →+* B.R) (hφ : OverField (K := K) B φ)
    (hb : P.Bounded n B φ) :
    ∃! g : Pair.Hom (P.chart n).pair B.pair, g.toRingHom.comp (P.point n) = φ := by
  obtain ⟨g, hg⟩ := P.lift_exists n (S := B.pair) φ hφ hb
  exact ⟨g, hg, fun _ hf => P.pair_ext n (B := B) (hf.trans hg.symm)⟩

end Evaluation

end Presentation

namespace Test

variable {B C D : Test}

/-- Pullback of functions on an actual morphism of affinoid adic spaces. -/
@[expose] def pull (f : B.space ⟶ C.space) : Pair.Hom C.pair B.pair :=
  AdicSpace.ofPairHomEquiv C.sheaf B.sheaf f

/-- The adic morphism with specified pullback of functions. -/
@[expose] def map (u : Pair.Hom C.pair B.pair) : B.space ⟶ C.space :=
  AdicSpace.comapOfPair C.sheaf B.sheaf u

theorem pull_map (u : Pair.Hom C.pair B.pair) :
    pull (map (B := B) (C := C) u) = u :=
  AdicSpace.ofPairHomEquiv_comapOfPair _ _ _

theorem pull_injective : Function.Injective (pull (B := B) (C := C)) :=
  (AdicSpace.ofPairHomEquiv _ _).injective

theorem pull_comp (f : B.space ⟶ C.space) (g : C.space ⟶ D.space) :
    pull (f ≫ g) = (pull f).comp (pull g) :=
  AdicSpace.ofPairHomEquiv_comp _ _ _ _ _

theorem pull_id (B : Test) : (pull (𝟙 B.space)).toRingHom = RingHom.id B.R := by
  have h : pull (𝟙 B.space) = Pair.Hom.id B.pair := AdicSpace.ofPairHomEquiv_id _ _
  rw [h, Pair.Hom.toRingHom_id]

end Test

theorem OverField.pull {B C : Test} {φ : A →+* C.R} (h : OverField (K := K) C φ)
    (f : B.space ⟶ C.space) : OverField (K := K) B ((Test.pull f).toRingHom.comp φ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(Test.pull f).comp c, fun k => ?_⟩
  rw [RingHom.comp_apply, hc, Pair.Hom.toRingHom_comp, RingHom.comp_apply]

namespace Presentation

variable (P : Presentation K A) (n : ℕ) {B : Test}

/-- Evaluation of algebraic functions on an affinoid map. -/
@[expose] def eval (f : B.space ⟶ (P.chart n).space) : A →+* B.R :=
  (Test.pull f).toRingHom.comp (P.point n)

theorem eval_over (f : B.space ⟶ (P.chart n).space) : OverField (K := K) B (P.eval n f) :=
  (P.point_over n).pull f

theorem eval_bounded (f : B.space ⟶ (P.chart n).space) : P.Bounded n B (P.eval n f) :=
  fun i => (Test.pull f).map_mem_plus _ (P.point_bounded n i)

theorem eval_comp {C : Test} (f : B.space ⟶ C.space) (g : C.space ⟶ (P.chart n).space) :
    P.eval n (f ≫ g) = (Test.pull f).toRingHom.comp (P.eval n g) := by
  rw [eval, eval, Test.pull_comp, Pair.Hom.toRingHom_comp, RingHom.comp_assoc]

theorem eval_id : P.eval n (𝟙 (P.chart n).space) = P.point n := by
  rw [eval, Test.pull_id, RingHom.id_comp]

theorem eval_injective : Function.Injective (P.eval n (B := B)) :=
  fun _ _ h => Test.pull_injective (P.pair_ext n (B := B) h)

/-- Universal property for morphisms of adic spaces into the bounded chart. -/
theorem represents (φ : A →+* B.R) (hφ : OverField (K := K) B φ)
    (hb : P.Bounded n B φ) : ∃! f : B.space ⟶ (P.chart n).space, P.eval n f = φ := by
  obtain ⟨g, hg, _⟩ := P.existsUnique_pair n (B := B) φ hφ hb
  have he : P.eval n (B := B) (Test.map g) = φ := by rw [eval, Test.pull_map, hg]
  exact ⟨_, he, fun f hf => P.eval_injective n (hf.trans he.symm)⟩

end Presentation

end Masullo.Foundations.PrismaticSite.Analytification
