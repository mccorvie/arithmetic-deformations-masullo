module

public import Masullo.PartIV.Chapter1.LocalCompletionGeometry
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.Teichmuller
import Mathlib.LinearAlgebra.SModEq.Pow
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Algebra.Ring.MaximalIdeals
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-! Complete IV.1.6.4 (pp. 393–394). Coordinate changes for the geometric bands.
We adapt the private TestRoots argument of LocalCompletionGeometry here, so
these charts require no field-of-norms identification. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

private theorem adic_pair {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {a b : R} (ha : IsAdic (Ideal.span {a})) (hb : IsTopologicallyNilpotent b) :
    IsAdic (Ideal.span {b, a}) := by
  rw [Ideal.span_insert, isAdic_iff]
  constructor
  · intro n
    apply ((Ideal.span {b} ⊔ Ideal.span {a} : Ideal R) ^ n).toAddSubgroup.isOpen_of_mem_nhds
      (g := 0)
    exact Filter.mem_of_superset (ha.hasBasis_nhds_zero.mem_of_mem (i := n) trivial)
      (Ideal.pow_right_mono le_sup_right n)
  · intro U hU
    obtain ⟨n, _, hn⟩ := ha.hasBasis_nhds_zero.mem_iff.mp hU
    obtain ⟨m, hm⟩ := (hb.eventually_mem (ha.hasBasis_nhds_zero.mem_of_mem (i := n) trivial)).exists
    refine ⟨m + n, Set.Subset.trans ?_ hn⟩
    have hle : (Ideal.span {b} ⊔ Ideal.span {a} : Ideal R) ^ (m + n) ≤
        Ideal.span {a} ^ n := Ideal.sup_pow_add_le_pow_sup_pow.trans
      (sup_le (by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact hm) le_rfl)
    exact hle

private theorem stage_constant {R : Type*} [CommRing R] (π : R) (f : PowerSeries R)
    (i : ℕ) (b : R) :
    towerStage π f i (PowerSeries.C b) = towerStage π f 0 (PowerSeries.C b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := towerStage_succ π f i (PowerSeries.C b)
    rw [PowerSeries.subst_C] at h
    exact h.trans ih

private theorem root_stage_pow {R : Type*} [CommRing R] (π : R) {p : ℕ} (hp : p ≠ 0) (i : ℕ) :
    towerStage π (PowerSeries.X ^ p) i PowerSeries.X ^ (p ^ i) =
      towerStage π (PowerSeries.X ^ p) 0 PowerSeries.X := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih =>
    have h := towerStage_succ π (PowerSeries.X ^ p) i PowerSeries.X
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow hp), map_pow] at h
    rw [pow_succ', pow_mul, h, ih]

section TestRoots

variable {v : ChartPlace H}

private theorem parameter_tower_map_ideal (T : TowerParameter v M) :
    (towerIdeal v.π (PowerSeries.X ^ v.p)).map T.equiv.toRingHom =
      towerIdeal v.π (divisionStep v M) := by
  let b := towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π)
  let h := towerStage v.π (divisionStep v M) 0 PowerSeries.X
  let t := T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X)
  have hδ : t - h ∈ Ideal.span {b} := T.mod_pi
  rw [towerIdeal, Ideal.map_span, Set.image_pair]
  change Ideal.span {T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 (PowerSeries.C v.π)), t} =
    Ideal.span {b, h}
  rw [T.constants]
  have hb₁ : Ideal.span {b} ≤ Ideal.span {b, h} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hb₂ : Ideal.span {b} ≤ Ideal.span {b, t} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    exact sub_add_cancel t h ▸ (Ideal.span {b, h}).add_mem (hb₁ hδ)
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    exact sub_sub_cancel t h ▸ (Ideal.span {b, t}).sub_mem
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (hb₂ hδ)

private theorem extend_root_stages {R₀ R : Type u} [CommRing R₀] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [IsLinearTopology R R]
    (π : R₀) {p : ℕ} (hp : p ≠ 0) (E₀ : ℕ → PowerSeries R₀ →+* R)
    (hc : ∀ n b, E₀ n (PowerSeries.C b) = E₀ 0 (PowerSeries.C b))
    (ht : ∀ i, E₀ (i + 1) PowerSeries.X ^ p = E₀ i PowerSeries.X)
    (hn : ∀ i, IsTopologicallyNilpotent (E₀ i PowerSeries.X))
    (J : Ideal R) [IsAdicComplete J R] (hJ : IsAdic J)
    (ha : E₀ 0 (PowerSeries.C π) ∈ J) (hb : E₀ 0 PowerSeries.X ∈ J) :
    ∃ φ : CompletedTower π (PowerSeries.X ^ p) →+* R,
      (∀ i P, φ (towerStage π (PowerSeries.X ^ p) i P) = E₀ i P) ∧
      ∀ U ∈ nhds (0 : R), ∃ n : ℕ, ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, φ x ∈ U := by
  let f : PowerSeries R₀ := PowerSeries.X ^ p
  have hf : f.constantCoeff = 0 := by rw [show f = PowerSeries.X ^ p from rfl, map_pow,
    PowerSeries.constantCoeff_X, zero_pow hp]
  let L := (PowerSeries.substAlgHom (R := R₀) (PowerSeries.HasSubst.X_pow (R := R₀) hp)).toRingHom
  have hL (P) : L P = P.subst f := congrFun (PowerSeries.coe_substAlgHom (R := R₀)
    (PowerSeries.HasSubst.X_pow hp)) P
  -- Every stage is used. The extension property needs no extra power condition,
  -- so we take the auxiliary exponent of the chain to be one.
  have C := chart_chain π 1 0 f L L hL (fun _ ↦ rfl)
    (fun b ↦ by rw [hL, PowerSeries.subst_C]; rfl)
    (fun P ↦ by rw [hL, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hf,
      Algebra.algebraMap_self_apply])
    (fun P ↦ ⟨L P, by rw [pow_one, sub_self]; exact dvd_zero _⟩)
  have step (i : ℕ) (P : PowerSeries R₀) : E₀ (i + 1) (L P) = E₀ i P := by
    rw [hL]
    exact chart_eval_compatible hf (fun b ↦ (hc (i + 1) b).trans (hc i b).symm)
      ((map_pow (E₀ (i + 1)) _ p).trans (ht i)) (hn i) P
  obtain ⟨φ, hφ, he⟩ := C.extend J E₀ step ha hb
  refine ⟨φ, fun i P ↦ by simpa only [Nat.zero_add, mul_one] using he i P, fun U hU ↦ ?_⟩
  obtain ⟨n, _, hn'⟩ := hJ.hasBasis_nhds_zero.mem_iff.mp hU
  refine ⟨n, fun x hx ↦ hn' (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hφ) n ?_)⟩
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hx

private theorem root_evaluation (S : UniformTateTest (𝓞 H))
    (j : v.w.adicCompletionIntegers H →+* S.plus) (hj : IsTopologicallyNilpotent (j v.π))
    (t : ℕ → S.carrier) (hu : IsUnit (t 0)) (hn : ∀ n, IsTopologicallyNilpotent (t n))
    (ht : ∀ n, t (n + 1) ^ v.p = t n) :
    ∃ φ : CompletedTower v.π (PowerSeries.X ^ v.p) →+* S.plus,
      (∀ b, φ (towerStage v.π (PowerSeries.X ^ v.p) 0 (PowerSeries.C b)) = j b) ∧
      (∀ i, (φ (towerStage v.π (PowerSeries.X ^ v.p) i PowerSeries.X)).val = t i) ∧
      ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
        ∀ x ∈ towerIdeal v.π (PowerSeries.X ^ v.p) ^ n, φ x ∈ U := by
  choose E₀ hX hC _ using fun n ↦ chart_eval_series_plus S j (hn n)
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have he (n) : IsTopologicallyNilpotent (E₀ n PowerSeries.X) := by
    have eq : E₀ n PowerSeries.X = ⟨t n, S.mem_plus_of_isTopologicallyNilpotent (hn n)⟩ :=
      Subtype.ext (hX n)
    rw [eq]
    exact S.isTopologicallyNilpotent_plus (hn n)
  let J := Ideal.span {j v.π, E₀ 0 PowerSeries.X}
  have ha : IsAdic J := by
    have hu' : IsUnit (E₀ 0 PowerSeries.X).val := by rw [hX]; exact hu
    exact adic_pair (S.plus.isAdic_span_singleton_of_isOpen_of_isBounded S.isOpen_plus
      (Huber.IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded)
      (Huber.isPseudoUniformizer_iff.mpr ⟨hu', tendsto_subtype_rng.mp (he 0)⟩)
      (E₀ 0 PowerSeries.X).property) hj
  have : IsAdicComplete J S.plus := ha.isAdicComplete_iff.mpr ⟨S.completeSpace_plus, inferInstance⟩
  obtain ⟨φ, hφ, hc⟩ := extend_root_stages v.π v.prime.ne_zero E₀
    (fun n b ↦ (hC n b).trans (hC 0 b).symm)
    (fun i ↦ Subtype.ext (by rw [Subring.coe_pow, hX, hX, ht])) he J ha
    (by rw [hC]; exact Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  exact ⟨φ, fun b ↦ (hφ 0 _).trans (hC 0 b),
    fun i ↦ (congrArg Subtype.val (hφ i _)).trans (hX i), hc⟩

section DivisionEvaluation

-- At n = p^i m, invert the action of the prime-to-p part m on coordinate i.
private theorem complete_coordinates {E₀ : Type*} {p : ℕ} (hp : p.Prime) (d : ℕ → E₀ → E₀)
    (h1 : ∀ x, d 1 x = x) (hm : ∀ n m x, d (n * m) x = d n (d m x))
    (hb : ∀ m : ℕ+, Nat.Coprime m p → Function.Bijective (d m))
    (x : ℕ → E₀) (hx : ∀ i, d p (x (i + 1)) = x i) :
    ∃ y : ℕ+ → E₀, (∀ n m : ℕ+, y n = d m (y (n * m))) ∧
      ∀ i, y ⟨p ^ i, pow_pos hp.pos i⟩ = x i := by
  have step (i r₀ : ℕ) : d (p ^ r₀) (x (i + r₀)) = x i := by
    induction r₀ with
    | zero => rw [pow_zero, add_zero, h1]
    | succ r₀ ih => rw [pow_succ, hm, ← add_assoc, hx, ih]
  have h (n : ℕ+) : Function.Bijective (d (ordCompl[p] n.val)) :=
    hb ⟨_, Nat.ordCompl_pos p n.pos.ne'⟩ (Nat.coprime_ordCompl hp n.pos.ne').symm
  choose y hy using fun n : ℕ+ ↦ (h n).surjective (x (n.val.factorization p))
  refine ⟨y, fun n m ↦ (h n).injective ?_, fun i ↦ ?_⟩
  · have he : ordCompl[p] n.val * m.val = p ^ (m.val.factorization p) *
        (ordCompl[p] (n * m).val) := by
      rw [PNat.mul_coe, Nat.ordCompl_mul, mul_left_comm, Nat.ordProj_mul_ordCompl_eq_self]
    rw [hy, ← hm, he, hm, hy, PNat.mul_coe, Nat.factorization_mul n.pos.ne' m.pos.ne',
      Finsupp.add_apply, step]
  · have hpow : d (ordCompl[p] (p ^ i)) (y ⟨p ^ i, pow_pos hp.pos i⟩) =
        x ((p ^ i).factorization p) := hy ⟨p ^ i, pow_pos hp.pos i⟩
    rwa [Nat.ordCompl_self_pow hp, Nat.factorization_pow_self hp, h1] at hpow

variable (S : UniformTateTest (𝓞 H))

private def localAction (M : IntegralModel c) (m : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    {y : S.carrier // IsTopologicallyNilpotent y} :=
  ⟨S.evalFormalEndo (M.action.act (m : 𝓞 F)) x.val x.property,
    S.evalFormalEndo_isTopologicallyNilpotent _ _ _⟩

private theorem apply_localAction (M : IntegralModel c)
    (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (E₀ : PowerSeries (v.w.adicCompletionIntegers H) →+* S.plus)
    (hC : ∀ b, E₀ (PowerSeries.C b) = j b)
    (hX : IsTopologicallyNilpotent (E₀ PowerSeries.X)) (m : ℕ) :
    (localAction S M m ⟨(E₀ PowerSeries.X).val, tendsto_subtype_rng.mp hX⟩).val =
      (E₀ (localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries)).val := by
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have hn : IsTopologicallyNilpotent (E₀ PowerSeries.X).val := tendsto_subtype_rng.mp hX
  obtain ⟨G, hg, hc, hsum⟩ := chart_eval_series_plus S j hn
  have he : G = E₀ := chart_series_hom_ext_plus
    (RingHom.ext fun b ↦ (hc b).trans (hC b).symm) (Subtype.ext hg) hX
  subst G
  let e := M.action.act (m : 𝓞 F)
  have hs := hsum (localDiscMap v.w e.toPowerSeries)
  simp only [localDiscMap, PowerSeries.coeff_map, hj] at hs
  exact (S.hasSum_evalFormalEndo e _ hn).unique hs

private theorem localAction_evaluation (M : IntegralModel c)
    (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (m : ℕ+) (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    ∃ E₀ : PowerSeries (v.w.adicCompletionIntegers H) →+* S.plus, (∀ b, E₀ (PowerSeries.C b) = j b) ∧
      (E₀ PowerSeries.X).val = x.val ∧
      (E₀ (localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries)).val =
        (localAction S M m x).val := by
  obtain ⟨E₀, hx, hc, _⟩ := chart_eval_series_plus S j x.property
  have hn : IsTopologicallyNilpotent (E₀ PowerSeries.X) := by
    rw [show E₀ PowerSeries.X = ⟨x.val, S.mem_plus_of_isTopologicallyNilpotent x.property⟩
      from Subtype.ext hx]
    exact S.isTopologicallyNilpotent_plus x.property
  refine ⟨E₀, hc, hx, (apply_localAction S M j hj E₀ hc hn m).symm.trans ?_⟩
  exact congrArg (fun z ↦ (localAction S M m z).val) (Subtype.ext hx)

private theorem inverse_substitution_dvd {R₀ : Type*} [CommRing R₀] {P : PowerSeries R₀}
    (hP : P.constantCoeff = 0) (e : PowerSeries R₀ ≃+* PowerSeries R₀)
    (hsub : ∀ Q, e Q = Q.subst P) : PowerSeries.X ∣ e.symm PowerSeries.X := by
  apply PowerSeries.X_dvd_iff.mpr
  have h := e.apply_symm_apply PowerSeries.X
  rw [hsub] at h
  simpa only [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hP,
    Algebra.algebraMap_self_apply, PowerSeries.constantCoeff_X] using
      congrArg PowerSeries.constantCoeff h

private theorem primeToP_equiv (M : IntegralModel c)
    (m : ℕ+) (hm : Nat.Coprime m v.p) :
    ∃ e : PowerSeries (v.w.adicCompletionIntegers H) ≃+* PowerSeries (v.w.adicCompletionIntegers H),
      (∀ b, e (PowerSeries.C b) = PowerSeries.C b) ∧
      e PowerSeries.X = localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries ∧
      PowerSeries.X ∣ e.symm PowerSeries.X := by
  let P := localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries
  have hP : P.constantCoeff = 0 := by
    dsimp only [P]
    rw [localDiscMap, PowerSeries.constantCoeff_map,
      (M.action.act _).zero_constantCoeff, map_zero]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  let e := RingEquiv.ofBijective (PowerSeries.substAlgHom (R := (v.w.adicCompletionIntegers H)) hs)
    (show Function.Bijective ⇑(PowerSeries.substAlgHom (R := (v.w.adicCompletionIntegers H)) hs) by
      rw [PowerSeries.coe_substAlgHom]; exact primeToP_substitution v M m hm)
  have hsub (Q) : e Q = Q.subst P :=
    congrFun (PowerSeries.coe_substAlgHom (R := (v.w.adicCompletionIntegers H)) hs) Q
  have hC (b) : e (PowerSeries.C b) = PowerSeries.C b := by rw [hsub, PowerSeries.subst_C]; rfl
  have hX : e PowerSeries.X = P := by rw [hsub, PowerSeries.subst_X hs]
  exact ⟨e, hC, hX, inverse_substitution_dvd hP e hsub⟩

private theorem localAction_bijective (M : IntegralModel c)
    (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (m : ℕ+) (hm : Nat.Coprime m v.p) : Function.Bijective (localAction S M m) := by
  let P := localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries
  obtain ⟨e, hC, hX, hd⟩ := primeToP_equiv (v := v) M m hm
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have eval := localAction_evaluation S M j hj m
  constructor
  · intro x y hxy
    obtain ⟨E₀, hc, hx, he⟩ := eval x
    obtain ⟨G, hc', hy, hg⟩ := eval y
    have hnil : IsTopologicallyNilpotent (G P) := by
      rw [show G P = ⟨_, S.mem_plus_of_isTopologicallyNilpotent (localAction S M m y).property⟩
        from Subtype.ext hg]
      exact S.isTopologicallyNilpotent_plus (localAction S M m y).property
    have heq : E₀.comp e.toRingHom = G.comp e.toRingHom := by
      apply chart_series_hom_ext_plus
      · exact RingHom.ext fun b ↦ by
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hC, hc, hc']
      · exact Subtype.ext (by
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX, he, hg, hxy])
      · simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX] using hnil
    have hx' : E₀ = G := RingHom.ext fun Q ↦ by
      obtain ⟨R, rfl⟩ := e.surjective Q
      exact RingHom.congr_fun heq R
    exact Subtype.ext (hx.symm.trans ((congrArg (fun φ ↦ (φ PowerSeries.X).val) hx').trans hy))
  · intro x
    obtain ⟨E₀, hc, hx, _⟩ := eval x
    let G := E₀.comp e.symm.toRingHom
    have hc' (b) : G (PowerSeries.C b) = j b := by
      exact (congrArg E₀ (e.symm_apply_eq.mpr (hC b).symm)).trans (hc b)
    have hn : IsTopologicallyNilpotent (G PowerSeries.X) := by
      have he : IsTopologicallyNilpotent (E₀ PowerSeries.X) := by
        rw [show E₀ PowerSeries.X = ⟨x.val, S.mem_plus_of_isTopologicallyNilpotent x.property⟩
          from Subtype.ext hx]
        exact S.isTopologicallyNilpotent_plus x.property
      obtain ⟨Q, hQ⟩ := hd
      rw [show G PowerSeries.X = E₀ (e.symm PowerSeries.X) from rfl, hQ, map_mul]
      exact he.mul_right _
    refine ⟨⟨_, tendsto_subtype_rng.mp hn⟩,
      Subtype.ext ((apply_localAction S M j hj G hc' hn m).trans ?_)⟩
    exact (congrArg (fun Q ↦ (E₀ Q).val) (e.symm_apply_eq.mpr hX.symm)).trans hx

end DivisionEvaluation

-- A maximal ideal containing all division coordinates would contain the entire
-- augmentation ideal under evaluation, including the unit t.
private theorem coords_punctured (T : TowerParameter v M) (S : UniformTateTest (𝓞 H))
    (φ : CompletedTower v.π (divisionStep v M) →+* S.plus)
    (hφ : ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
      ∀ x ∈ towerIdeal v.π (divisionStep v M) ^ n, φ x ∈ U)
    (hu : IsUnit (φ (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X))).val)
    (y : ℕ+ → S.carrier)
    (hy : ∀ i, y ⟨v.p ^ i, pow_pos v.prime.pos i⟩ =
      (φ (towerStage v.π (divisionStep v M) i PowerSeries.X)).val) :
    Ideal.span (Set.range y) = ⊤ := by
  let f := divisionStep v M
  by_contra h
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ h
  let := hJ
  have hcl := Ideal.isClosed_of_isMaximal_of_isOpen_isUnit (chart_unit_open S) J
  have hi (i) : (φ (towerStage v.π f i PowerSeries.X)).val ∈ J :=
    hle (Ideal.subset_span ⟨_, hy i⟩)
  have hcont (U) (hU : U ∈ nhds (0 : S.carrier)) :=
    hφ _ (continuous_subtypeVal.continuousAt (x := (0 : S.plus)) |>.preimage_mem_nhds hU)
  have ht := chart_aug_mem_closed v.π f T.aug T.aug_division (S.plus.subtype.comp φ)
    hcont J hcl hi (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X))
    (by rw [T.aug_roots, PowerSeries.constantCoeff_X])
  exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ ht hu)

private theorem division_coordinates (T : TowerParameter v M)
    (S : UniformTateTest (𝓞 H)) (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (φ : CompletedTower v.π (divisionStep v M) →+* S.plus)
    (hc : ∀ b, φ (towerStage v.π (divisionStep v M) 0 (PowerSeries.C b)) = j b)
    (hφ : ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
      ∀ x ∈ towerIdeal v.π (divisionStep v M) ^ n, φ x ∈ U)
    (hu : IsUnit (φ (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X))).val) :
    ∃ pt : PuncturedTowerPoint M.action S, ∀ i,
      (φ (towerStage v.π (divisionStep v M) i PowerSeries.X)).val =
        pt.coord ⟨v.p ^ i, pow_pos v.prime.pos i⟩ := by
  let f := divisionStep v M
  let E₀ (i) := φ.comp (towerStage v.π f i)
  have hC (i b) : E₀ i (PowerSeries.C b) = j b :=
    (congrArg φ (stage_constant v.π f i b)).trans (hc b)
  have hn (i) : IsTopologicallyNilpotent (E₀ i PowerSeries.X) := by
    obtain ⟨m, hm⟩ := chart_stage_radical v M i
    apply (isTopologicallyNilpotent_pow_iff (Nat.succ_ne_zero m)).mp
    dsimp only [E₀, RingHom.comp_apply]
    rw [← map_pow]
    apply chart_mem_ideal_nilpotent_eval _ _ hφ
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ hm
  let x := fun i ↦ (⟨(E₀ i PowerSeries.X).val, tendsto_subtype_rng.mp (hn i)⟩ :
    {y : S.carrier // IsTopologicallyNilpotent y})
  have step (i) : localAction S M v.p (x (i + 1)) = x i := by
    have h := towerStage_succ v.π f i PowerSeries.X
    have hf : f.constantCoeff = 0 := by
      dsimp only [f, divisionStep, localDiscMap]
      rw [PowerSeries.constantCoeff_map, (M.action.act _).zero_constantCoeff, map_zero]
    rw [PowerSeries.subst_X (.of_constantCoeff_zero' hf)] at h
    exact Subtype.ext ((apply_localAction S M j hj _ (hC _) (hn (i + 1)) v.p).trans
      (congrArg (fun z ↦ (φ z).val) h))
  have h1 (y) : localAction S M 1 y = y := by
    apply Subtype.ext
    dsimp only [localAction]
    rw [Nat.cast_one, M.action.act_one, S.evalFormalEndo_id]
  have hmul (n m y) : localAction S M (n * m) y = localAction S M n (localAction S M m y) := by
    apply Subtype.ext
    dsimp only [localAction]
    rw [Nat.cast_mul, M.action.act_mul, S.evalFormalEndo_comp]
  obtain ⟨y, hy, hy'⟩ := complete_coordinates v.prime _ h1 hmul
    (localAction_bijective S M j hj) x step
  refine ⟨⟨fun n ↦ (y n).val, fun n ↦ (y n).property,
    fun n m ↦ congrArg Subtype.val (hy n m), ?_⟩, fun i ↦ congrArg Subtype.val (hy' i).symm⟩
  exact coords_punctured T S φ hφ hu _ (fun i ↦ congrArg Subtype.val (hy' i))

/-- Realize a compatible system of roots on a coefficient test. -/
theorem division_of_roots (T : TowerParameter v M) (S : UniformTateTest (𝓞 H))
    (f : v.w.adicCompletionIntegers H →+* S.carrier) (hf : Continuous f)
    (hp : ∀ b, f b ∈ S.plus)
    (hc : f.comp (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)) = S.algebraMapB)
    (t : ℕ → S.carrier) (hu : IsUnit (t 0)) (hn : ∀ n, IsTopologicallyNilpotent (t n))
    (ht : ∀ n, t (n + 1) ^ v.p = t n) :
    ∃ pt : PuncturedTowerPoint M.action S,
      ∀ n, T.root ⟨⟨S, pt⟩, f, hf, hp, hc⟩ n = t n := by
  let j := f.codRestrict S.plus hp
  have hπ : IsTopologicallyNilpotent v.π := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one v.uniformizer.le)
  obtain ⟨ψ, hC, hX, hψ⟩ := root_evaluation (v := v) S j
    (S.isTopologicallyNilpotent_plus (hπ.map hf)) t hu hn ht
  let φ := ψ.comp T.equiv.symm.toRingHom
  have he (a) : φ (T.equiv a) = ψ a := congrArg ψ (T.equiv.symm_apply_apply a)
  have hconst (b) : φ (towerStage v.π (divisionStep v M) 0 (PowerSeries.C b)) = j b := by
    rw [← T.constants, he, hC]
  have hmap : (towerIdeal v.π (divisionStep v M)).map T.equiv.symm.toRingHom ≤
      towerIdeal v.π (PowerSeries.X ^ v.p) := by
    rw [← parameter_tower_map_ideal T, Ideal.map_map]
    exact le_of_eq (by rw [show T.equiv.symm.toRingHom.comp T.equiv.toRingHom = RingHom.id _
      from RingHom.ext T.equiv.symm_apply_apply, Ideal.map_id])
  have hcont := chart_continuous_comp _ _ _ _ hmap hψ
  obtain ⟨pt, hpt⟩ := division_coordinates T S j (fun b ↦ RingHom.congr_fun hc b)
    φ hconst hcont (by rw [he, hX]; exact hu)
  let W : IntegralLocalTest M v.w := ⟨⟨S, pt⟩, f, hf, hp, hc⟩
  have hφ : IsTowerEvaluation v W (S.plus.subtype.comp φ) := by
    refine ⟨fun b ↦ congrArg Subtype.val (hconst b), hpt, fun U hU ↦ ?_⟩
    exact hcont _ (continuous_subtypeVal.continuousAt (x := (0 : S.plus)) |>.preimage_mem_nhds hU)
  have eq := (existsUnique_towerEvaluation v W).unique
    (existsUnique_towerEvaluation v W).exists.choose_spec hφ
  refine ⟨pt, fun n ↦ (RingHom.congr_fun eq
    (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) n PowerSeries.X))).trans ?_⟩
  exact (congrArg Subtype.val (he _)).trans (hX n)

section RootUniqueness

open scoped PowerSeries.WithPiTopology

private theorem eq_of_adic_approximations {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] (I : Ideal R)
    {f g : R →+* S}
    (hf : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, f x ∈ U)
    (hg : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, g x ∈ U)
    {x : R} (a : ℕ → R) (ha : ∀ n : ℕ, x - a n ∈ I ^ n) (he : ∀ n, f (a n) = g (a n)) :
    f x = g x := by
  have limit_of_approximation (φ : R →+* S)
      (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, φ x ∈ U) :
      Filter.Tendsto (fun n ↦ φ (a n)) Filter.atTop (nhds (φ x)) := by
    have ht : Filter.Tendsto (fun n ↦ φ (x - a n)) Filter.atTop (nhds 0) := by
      intro U hU
      obtain ⟨r₀, hk⟩ := hφ U hU
      exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop r₀).mono fun n hn ↦
        hk _ (Ideal.pow_le_pow_right hn (ha n)))
    simpa only [map_sub, sub_sub_cancel, sub_zero] using ht.const_sub (φ x)
  exact tendsto_nhds_unique (limit_of_approximation f hf)
    ((limit_of_approximation g hg).congr fun n ↦ (he n).symm)

-- Compare truncations within each stage, then approximate in the completed tower.
private theorem root_tower_ext {R₀ S : Type*} [CommRing R₀] [CommRing S] (π : R₀)
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {p : ℕ} (hp : p ≠ 0)
    {φ ψ : CompletedTower π (PowerSeries.X ^ p) →+* S}
    (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
      ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, φ x ∈ U)
    (hψ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
      ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, ψ x ∈ U)
    (hC : ∀ b, φ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)) =
      ψ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)))
    (hX : ∀ n, φ (towerStage π (PowerSeries.X ^ p) n PowerSeries.X) =
      ψ (towerStage π (PowerSeries.X ^ p) n PowerSeries.X)) :
    φ = ψ := by
  let f : PowerSeries R₀ := PowerSeries.X ^ p
  let J := towerIdeal π f
  have hstage (n : ℕ) (P : PowerSeries R₀) : φ (towerStage π f n P) = ψ (towerStage π f n P) := by
    let σ := towerStage π f n
    let a (r₀ : ℕ) := σ (↑(PowerSeries.trunc (p ^ n * r₀) P))
    have hmem (r₀ : ℕ) : σ P - a r₀ ∈ J ^ r₀ := by
      have hdiv : PowerSeries.X ^ (p ^ n * r₀) ∣
          P - (↑(PowerSeries.trunc (p ^ n * r₀) P) : PowerSeries R₀) := by
        apply PowerSeries.X_pow_dvd_iff.mpr
        intro i hi
        rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hi, sub_self]
      have hh := map_dvd σ hdiv
      rw [map_sub, map_pow, pow_mul, root_stage_pow π hp n] at hh
      exact (J ^ r₀).mem_of_dvd hh
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
    apply eq_of_adic_approximations J hφ hψ a hmem
    intro r₀
    let Pₖ := PowerSeries.trunc (p ^ n * r₀) P
    have hφC : (φ.comp σ).comp PowerSeries.C = (ψ.comp σ).comp PowerSeries.C :=
      RingHom.ext fun b ↦ by
        simp only [RingHom.comp_apply, σ, stage_constant π f n]
        exact hC b
    have ht : (φ.comp σ) PowerSeries.X = (ψ.comp σ) PowerSeries.X := hX n
    change (φ.comp σ) (Pₖ : PowerSeries R₀) = (ψ.comp σ) (Pₖ : PowerSeries R₀)
    simp only [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, hφC, ht]
  apply RingHom.ext
  intro x
  choose i P hP using chart_stage_approx π f x
  exact eq_of_adic_approximations J hφ hψ (fun n ↦ towerStage π f (i n) (P n)) hP
    (fun n ↦ hstage _ _)

private theorem primeToP_eval_injective (W : IntegralLocalTest M v.w)
    (m : ℕ+) (hm : Nat.Coprime m v.p) {a b : W.test.carrier}
    (ha : IsTopologicallyNilpotent a) (hb : IsTopologicallyNilpotent b)
    (h : W.test.evalFormalEndo (M.action.act (m : 𝓞 F)) a ha =
      W.test.evalFormalEndo (M.action.act (m : 𝓞 F)) b hb) : a = b := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  have hbij := localAction_bijective (v := v) W.test M j
    (fun b ↦ RingHom.congr_fun W.commutes b) m hm
  have he : localAction W.test M m ⟨a, ha⟩ = localAction W.test M m ⟨b, hb⟩ := Subtype.ext h
  exact congrArg Subtype.val (hbij.injective he)

/-- The roots determine every division coordinate. -/
theorem point_of_roots_injective (T : TowerParameter D.w M) (U : OverV D)
    (x y : PuncturedTowerPoint M.action U.test)
    (h : ∀ n, T.root (U.point x) n = T.root (U.point y) n) : x = y := by
  let W := U.point x
  let Z := U.point y
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  let ψ := (existsUnique_towerEvaluation D.w Z).exists.choose
  have hφ : IsTowerEvaluation D.w W φ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  have hψ : IsTowerEvaluation D.w Z ψ := (existsUnique_towerEvaluation D.w Z).exists.choose_spec
  have hm := (parameter_tower_map_ideal T).le
  have he : φ.comp T.equiv.toRingHom = ψ.comp T.equiv.toRingHom := by
    apply root_tower_ext D.w.π D.w.prime.ne_zero
      (chart_continuous_comp _ _ _ _ hm hφ.continuous)
      (chart_continuous_comp _ _ _ _ hm hψ.continuous)
    · intro b
      exact ((congrArg φ (T.constants b)).trans (hφ.constants b)).trans
        ((congrArg ψ (T.constants b)).trans (hψ.constants b)).symm
    · exact h
  have hp (i : ℕ) : x.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩ =
      y.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩ := by
    obtain ⟨a, ha⟩ := T.equiv.surjective (towerStage D.w.π (divisionStep D.w M) i PowerSeries.X)
    exact ((congrArg φ ha).trans (hφ.coord i)).symm.trans
      ((RingHom.congr_fun he a).trans ((congrArg ψ ha).trans (hψ.coord i)))
  refine PuncturedTowerPoint.ext (funext fun n ↦ ?_)
  obtain ⟨r₀, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.pos.ne' D.w.p D.w.prime.ne_one
  let q : ℕ+ := ⟨D.w.p ^ r₀, pow_pos D.w.prime.pos r₀⟩
  let m' : ℕ+ := ⟨m, Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hn
    exact n.pos.ne' hn)⟩
  have hqm : q * m' = n := Subtype.ext hn.symm
  apply primeToP_eval_injective Z m' (D.w.prime.coprime_iff_not_dvd.mpr hm).symm
    (W.pt.isTopologicallyNilpotent n) (Z.pt.isTopologicallyNilpotent n)
  have hW := W.pt.compat q m'
  have hY := Z.pt.compat q m'
  rw [hqm] at hW hY
  exact hW.symm.trans ((hp r₀).trans hY)

end RootUniqueness

end TestRoots

end Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand
