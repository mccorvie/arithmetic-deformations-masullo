module

public import Masullo.PartIII.Chapter3.AnalyticGroups.WeberObstruction
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Topology.Algebra.Module.Cardinality

public section

namespace Masullo.ADIII

open NumberField
open scoped Topology

section GeneralPointHelpers

open Set Metric MvPolynomial

/-- Outside the origin and the denominator zero sets there is an open dense locus in the ball. -/
private theorem sw340_n21_denominatorLocus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] {r : ℝ} (hr : 0 < r)
    {k : ℕ} (f : Fin k → MeromorphicQuotient E)
    (hd : ∀ i, AnalyticOnNhd ℂ (f i).den (ball 0 r)) :
    IsOpen {z ∈ ball 0 r | z ≠ 0 ∧ ∀ i, (f i).den z ≠ 0} ∧
      ball 0 r ⊆ closure {z ∈ ball 0 r | z ≠ 0 ∧ ∀ i, (f i).den z ≠ 0} := by
  classical
  let D (i : Fin k) := ball (0 : E) r ∩ (f i).den ⁻¹' {(0 : ℂ)}ᶜ
  have hDopen (i : Fin k) : IsOpen (D i) :=
    (hd i).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have hDdense (i : Fin k) : ball 0 r ⊆ closure (D i) := by
    intro z hz
    rw [_root_.mem_closure_iff]
    intro W hW hzW
    by_contra hempty
    have hzero := (hd i).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hz
      (Filter.mem_of_superset ((hW.inter isOpen_ball).mem_nhds ⟨hzW, hz⟩) fun y hy ↦ by
        by_contra hne
        exact hempty ⟨y, hy.1, hy.2, hne⟩)
    exact (f i).den_frequently_ne
      (Filter.mem_of_superset (ball_mem_nhds 0 hr) fun y hy ↦ not_not.mpr (hzero hy))
  let V (s : Finset (Fin k)) := {z ∈ ball (0 : E) r | z ≠ 0 ∧ ∀ i ∈ s, (f i).den z ≠ 0}
  have hV (s : Finset (Fin k)) : IsOpen (V s) ∧ ball 0 r ⊆ closure (V s) := by
    induction s using Finset.induction_on with
    | empty =>
      have hEq : V ∅ = ball 0 r ∩ {0}ᶜ := by
        ext z
        simp only [V, mem_ofPred_eq, Finset.notMem_empty, false_implies, implies_true, and_true,
          mem_inter_iff, mem_compl_iff, mem_singleton_iff]
      rw [hEq]
      exact ⟨isOpen_ball.inter isOpen_compl_singleton,
        (dense_compl_singleton (0 : E)).open_subset_closure_inter isOpen_ball⟩
    | insert i s _ ih =>
      have hEq : V (insert i s) = V s ∩ D i := by
        ext z
        simp only [V, D, mem_ofPred_eq, Finset.forall_mem_insert, mem_inter_iff,
          mem_preimage, mem_compl_iff, mem_singleton_iff]
        tauto
      rw [hEq]
      exact ⟨ih.1.inter (hDopen i), ih.2.trans (closure_minimal
        (fun z hz ↦ ih.1.inter_closure ⟨hz, hDdense i hz.1⟩) isClosed_closure)⟩
  simpa only [V, Finset.mem_univ, true_implies] using hV Finset.univ

/-- Homogeneity gives the cross-product identity, including at zeros of the polynomial denominator
by continuity on the open set where both representatives are analytic. -/
private theorem sw340_n21_cross_eq_of_homogeneous {ι : Type*} [Fintype ι]
    (f : MeromorphicQuotient (ι → ℂ)) {r : ℝ} {n : ℕ}
    {P Q : MvPolynomial ι ℂ} (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n) (hQ0 : Q ≠ 0)
    (hn : ContinuousOn f.num (ball 0 r)) (hd : ContinuousOn f.den (ball 0 r))
    (h : ∀ z ∈ ball 0 r, f.num z * eval z Q = f.den z * eval z P)
    {a : ℂ} (ha : a ≠ 0) {z : ι → ℂ} (hz : z ∈ ball 0 r) (haz : a • z ∈ ball 0 r) :
    f.num z * f.den (a • z) = f.num (a • z) * f.den z := by
  let T := ball (0 : ι → ℂ) r ∩ (fun y : ι → ℂ ↦ a • y) ⁻¹' ball 0 r
  have haCont : Continuous (fun y : ι → ℂ ↦ a • y) := continuous_const_smul a
  have hT : IsOpen T := isOpen_ball.inter (isOpen_ball.preimage haCont)
  have hQdense : Dense {y | eval y Q ≠ 0} := by
    apply dense_iff_inter_open.mpr
    intro W hW hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW x hx
    by_contra hempty
    apply hQ0
    refine funext_set (fun i ↦ ball (x i) ε)
      (fun i ↦ infinite_of_mem_nhds (x i) (ball_mem_nhds _ hε)) fun y hy ↦ ?_
    rw [map_zero]
    by_contra hyQ
    exact hempty ⟨y, hball (by rwa [ball_pi x hε]), hyQ⟩
  refine (Set.EqOn.of_subset_closure (s := T ∩ {y | eval y Q ≠ 0}) (t := T)
    (f := fun y ↦ f.num y * f.den (a • y)) (g := fun y ↦ f.num (a • y) * f.den y)
    ?_ ((hn.mono inter_subset_left).mul (hd.comp haCont.continuousOn inter_subset_right))
    ((hn.comp haCont.continuousOn inter_subset_right).mul (hd.mono inter_subset_left))
    inter_subset_left (hQdense.open_subset_closure_inter hT)) ⟨hz, haz⟩
  rintro y ⟨⟨hy, hay⟩, hyQ⟩
  have h1 := h y hy
  have h2 := h (a • y) hay
  rw [hP.eval_smul, hQ.eval_smul] at h2
  have h2' : f.num (a • y) * eval y Q = f.den (a • y) * eval y P := by
    apply mul_right_cancel₀ (pow_ne_zero n ha)
    simpa only [mul_left_comm, mul_comm, mul_assoc] using h2
  apply mul_right_cancel₀ hyQ
  linear_combination f.den (a • y) * h1 - f.den y * h2'

end GeneralPointHelpers

section GeneralPoints

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable (σ : F →+* ℂ)

local notation "Block" => ComplexEmbedding.Extension H σ → ℂ

/-- Paper: Complete Proposition III.3.2.1.20, p. 293. Clause c3. At every point of an open dense
subset of a ball about the identity, a finite tuple of invariant meromorphic germs takes the same
values at arbitrarily nearby points on the complex line through zero and the given point, in
distinct unit orbits. The subset consists of nonzero points where all tuple representatives have
nonzero denominators. -/
theorem invariantMeromorphicTuple_failsToSeparate_atGeneralPoints (hrank : 0 < Units.rank F)
    {k : ℕ} (f : Fin k → MeromorphicQuotient Block)
    (hinv : ∀ i, (f i).IsInvariant (blockUnitAct F H σ)) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : Set Block,
      IsOpen U ∧ U ⊆ Metric.ball 0 r ∧ Metric.ball 0 r ⊆ closure U ∧
      (∀ z ∈ U, z ≠ 0 ∧ ∀ i, (f i).den z ≠ 0) ∧
      ∀ z ∈ U, ∀ N ∈ 𝓝 z, ∃ w ∈ U ∩ N,
        (∃ a : ℂˣ, w = (a : ℂ) • z) ∧
        (∀ i, (f i).num z / (f i).den z = (f i).num w / (f i).den w) ∧
        ¬ (∃ u : (𝓞 F)ˣ, w = blockUnitAct F H σ u z) := by
  classical
  have : Nonempty (ComplexEmbedding.Extension H σ) := by
    let _ : Algebra F ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic F H := Algebra.IsAlgebraic.of_finite F H
    let φ : H →ₐ[F] ℂ := IsAlgClosed.lift
    exact ⟨⟨φ.toRingHom, ComplexEmbedding.liesOver_iff.mpr (RingHom.ext fun x ↦ φ.commutes x)⟩⟩
  choose n P Q hP hQ hQ0 heq using fun i ↦
    (invariant_meromorphic_iff_homogeneous σ hrank (f i)).mp (hinv i)
  have hev : ∀ᶠ z in 𝓝 (0 : Block), ∀ i,
      (AnalyticAt ℂ (f i).num z ∧ AnalyticAt ℂ (f i).den z) ∧
        (f i).num z * MvPolynomial.eval z (Q i) = (f i).den z * MvPolynomial.eval z (P i) :=
    Filter.eventually_all.mpr fun i ↦ ((f i).num_analyticAt.eventually_analyticAt.and
      (f i).den_analyticAt.eventually_analyticAt).and (heq i)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hn (i : Fin k) : AnalyticOnNhd ℂ (f i).num (Metric.ball 0 r) :=
    fun z hz ↦ (hball z hz i).1.1
  have hd (i : Fin k) : AnalyticOnNhd ℂ (f i).den (Metric.ball 0 r) :=
    fun z hz ↦ (hball z hz i).1.2
  let U : Set Block := {z ∈ Metric.ball 0 r | z ≠ 0 ∧ ∀ i, (f i).den z ≠ 0}
  obtain ⟨hU, hdense⟩ : IsOpen U ∧ Metric.ball 0 r ⊆ closure U :=
    sw340_n21_denominatorLocus hr f hd
  refine ⟨r, hr, U, hU, fun _ hz ↦ hz.1, hdense, fun _ hz ↦ hz.2, ?_⟩
  intro z hz N hN
  have : Countable F := (Module.finBasis ℚ F).equivFun.toEquiv.injective.countable
  have : Countable (𝓞 F)ˣ := Function.Injective.countable
    (f := fun u : (𝓞 F)ˣ ↦ ((u : 𝓞 F) : F)) fun u v huv ↦ Units.ext (RingOfIntegers.ext huv)
  let S := Set.range fun u : (𝓞 F)ˣ ↦ σ ((u : 𝓞 F) : F)
  have hS : Dense Sᶜ := (Set.countable_range _).dense_compl ℂ
  have hcont : ContinuousAt (fun a : ℂ ↦ a • z) 1 := (continuous_id.smul continuous_const).continuousAt
  have hnear : ∀ᶠ a : ℂ in 𝓝 1, a • z ∈ U ∩ N ∧ a ≠ 0 := by
    have hUN : U ∩ N ∈ 𝓝 ((1 : ℂ) • z) := by
      rw [one_smul]
      exact Filter.inter_mem (hU.mem_nhds hz) hN
    have hpre : ∀ᶠ a : ℂ in 𝓝 1, a • z ∈ U ∩ N := hcont hUN
    exact hpre.and (continuous_id.continuousAt.eventually_ne one_ne_zero)
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨a, ha, hnot⟩ := hS.inter_open_nonempty _ Metric.isOpen_ball
    ⟨1, Metric.mem_ball_self hε⟩
  obtain ⟨haw, ha0⟩ := hsmall a ha
  refine ⟨a • z, haw, ⟨Units.mk0 a ha0, rfl⟩, ?_, ?_⟩
  · intro i
    rw [div_eq_div_iff (hz.2.2 i) (haw.1.2.2 i)]
    exact sw340_n21_cross_eq_of_homogeneous (f i) (hP i) (hQ i) (hQ0 i)
      (hn i).continuousOn (hd i).continuousOn (fun y hy ↦ (hball y hy i).2) ha0 hz.1 haw.1.1
  · rintro ⟨u, hu⟩
    exact hnot ⟨u, smul_left_injective ℂ hz.2.1 hu.symm⟩

end GeneralPoints

/-- Non-vacuity for clause c3. On the block for the fifth cyclotomic field over itself, take the
one-element tuple given by a coordinate divided by itself. The denominator vanishes at zero and is
nonzero at the all-ones point, which the unit `-1` moves. -/
theorem invariantMeromorphicTuple_failsToSeparate_atGeneralPoints_witness :
    let F := CyclotomicField 5 ℚ
    0 < Units.rank F ∧
      ∃ (σ : F →+* ℂ) (τ : ComplexEmbedding.Extension F σ)
        (f : Fin 1 → MeromorphicQuotient (ComplexEmbedding.Extension F σ → ℂ)),
        (∀ i, (f i).IsInvariant (blockUnitAct F F σ)) ∧
        (∀ i z, (f i).num z = z τ ∧ (f i).den z = z τ) ∧
        (f 0).den (fun _ ↦ 1) ≠ 0 ∧
        blockUnitAct F F σ (-1) (fun _ ↦ 1) ≠ (fun _ ↦ 1) := by
  let F := CyclotomicField 5 ℚ
  have : IsCyclotomicExtension {5} ℚ F := CyclotomicField.isCyclotomicExtension 5 ℚ
  have hrank : 0 < Units.rank F := by
    rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 5) F (by decide),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 5 F,
      Nat.totient_prime Nat.prime_five]
    decide
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  let τ : ComplexEmbedding.Extension F σ :=
    ⟨σ, ComplexEmbedding.liesOver_iff.mpr (RingHom.ext fun _ ↦ rfl)⟩
  let coord : (ComplexEmbedding.Extension F σ → ℂ) → ℂ := fun z ↦ z τ
  have hanalytic : AnalyticAt ℂ coord 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) τ).analyticAt _
  have hfreq : ∃ᶠ z in 𝓝 0, coord z ≠ 0 := by
    have hline : ContinuousAt (fun t : ℂ ↦ fun _ : ComplexEmbedding.Extension F σ ↦ t) 0 :=
      (continuous_pi fun _ ↦ continuous_id).continuousAt
    exact Filter.Tendsto.frequently (p := fun z ↦ coord z ≠ 0) hline
      (mem_closure_iff_frequently.mp (dense_compl_singleton (0 : ℂ) 0))
  let f : Fin 1 → MeromorphicQuotient (ComplexEmbedding.Extension F σ → ℂ) :=
    fun _ ↦ ⟨coord, coord, hanalytic, hanalytic, hfreq⟩
  refine ⟨hrank, σ, τ, f, ?_, fun _ _ ↦ ⟨rfl, rfl⟩, one_ne_zero, ?_⟩
  · intro i
    rw [MeromorphicQuotient.isInvariant_iff]
    exact fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl
  · intro h
    have he := congrFun h τ
    simp only [blockUnitAct, Units.val_neg, Units.val_one, map_neg, map_one, Pi.smul_apply,
      smul_eq_mul, mul_one] at he
    exact (by norm_num : (-1 : ℂ) ≠ 1) he

end Masullo.ADIII
