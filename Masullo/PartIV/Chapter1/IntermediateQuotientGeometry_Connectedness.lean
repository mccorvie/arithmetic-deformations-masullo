module

public import Masullo.PartIV.Chapter1.PerfectedDisc
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry_Connectedness_Imports

/-! Clopens in the annular charts of Complete §IV.1.8.2, p. 398.
The normalization and split algebra arguments are adapted from the private
lemmas of `UniversalCoversIntegral`. The height-one coarsening and compactness
are supplied by the valuation spectrum API. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory TauCeti
open ValuationSpectrum Filter Topology
open scoped NNReal

section Clopens

variable {B : Type} [CommRing B] {S : UniformTateTest B} {ϖ : S.carrier} {ρ : ℝ}

private theorem rank_seminorm_continuous (hϖ : Huber.IsPseudoUniformizer ϖ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (q : MulRingSeminorm S.carrier) (hq : ∀ a ∈ S.plus, q a ≤ 1) (hqϖ : q ϖ = ρ) :
    Continuous q := by
  obtain ⟨w, hw⟩ := hϖ.isUnit
  refine continuous_iff_continuousAt.mpr fun a ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ₁
  have hc : Continuous fun b : S.carrier ↦ ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hmem : ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (a - a) ∈ (S.plus : Set S.carrier) := by
    rw [sub_self, mul_zero]; exact S.plus.zero_mem
  filter_upwards [hc.continuousAt.preimage_mem_nhds (S.isOpen_plus.mem_nhds hmem)] with b hb
  have hb' : ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a) ∈ S.plus := hb
  have h1 : b - a = ϖ ^ n * (((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a)) := by
    rw [← mul_assoc, ← hw, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow,
      mul_inv_cancel, one_pow, Units.val_one, one_mul]
  have h2 : q (b - a) ≤ ρ ^ n := by
    rw [h1, map_mul, map_pow, hqϖ]
    exact mul_le_of_le_one_right (pow_nonneg hρ₀.le n) (hq _ hb')
  rw [Real.dist_eq]
  exact ((abs_sub_map_le_sub q b a).trans h2).trans_lt hn

private theorem rank_between (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (n : ℕ) (m : ℤ), a ^ n < ρ ^ m ∧ ρ ^ m < b ^ n := by
  have hb := ha.trans_lt hab
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ₀ ((div_lt_one₀ hb).mpr hab)
  rw [div_pow, div_lt_iff₀ (pow_pos hb n), mul_comm] at hn
  exact ⟨n, exists_zpow_btwn_of_lt_mul hn (pow_pos hb n) hρ₀ hρ₁⟩

private theorem rank_zpow {E : Type*} [CommRing E] (q : MulRingSeminorm E) (w : Eˣ) (m : ℤ) :
    q ((w ^ m : Eˣ) : E) = q w ^ m := by
  let f := Units.map q.toMonoidWithZeroHom.toMonoidHom
  exact (congrArg Units.val (map_zpow f w m)).trans (Units.val_zpow_eq_zpow_val (f w) m)

private theorem rank_continuous {E : Type*} [CommRing E] [TopologicalSpace E]
    {P : Subring E} (q : spa P → MulRingSeminorm E)
    (hm : ∀ v : spa P, ∀ a b, v.val.valuation a ≤ v.val.valuation b → q v a ≤ q v b)
    (w : Eˣ) (hw : ∀ v, q v w = ρ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (x : E) :
    Continuous (fun v ↦ q v x) := by
  refine continuous_iff_continuousAt.mpr fun v ↦ tendsto_order.mpr ?_
  have step (a b : E) (h : q v a < q v b) : ∀ᶠ u in 𝓝 v, q u a ≤ q u b := by
    have hlt : v.val.valuation a < v.val.valuation b := lt_of_not_ge fun h' ↦
      h.not_ge (hm v b a h')
    have hv : v.val ∈ basicOpen a b := (mem_basicOpen_iff_valuation a b _).mpr
      ⟨hlt.le, (zero_le.trans_lt hlt).ne'⟩
    filter_upwards [((isOpen_basicOpen a b).preimage
      (continuous_subtypeVal (p := fun z ↦ z ∈ spa P))).mem_nhds hv] with u hu
    exact hm u a b ((mem_basicOpen_iff_valuation a b _).mp hu).1
  constructor
  · intro t ht
    by_cases ht' : t < 0
    · exact Eventually.of_forall fun u ↦ ht'.trans_le (apply_nonneg (q u) x)
    obtain ⟨n,m,h₁,h₂⟩ := rank_between hρ₀ hρ₁ (le_of_not_gt ht') ht
    have hv : q v ((w ^ m : Eˣ) : E) < q v (x ^ n) := by
      rwa [rank_zpow, hw, map_pow]
    filter_upwards [step _ _ hv] with u hu
    rw [rank_zpow, hw, map_pow] at hu
    exact lt_of_not_ge fun h ↦ (h₁.trans_le hu).not_ge
      (pow_le_pow_left₀ (apply_nonneg (q u) x) h n)
  · intro t ht
    obtain ⟨n,m,h₁,h₂⟩ := rank_between hρ₀ hρ₁ (apply_nonneg (q v) x) ht
    have hv : q v (x ^ n) < q v ((w ^ m : Eˣ) : E) := by
      rwa [rank_zpow, hw, map_pow]
    filter_upwards [step _ _ hv] with u hu
    rw [rank_zpow, hw, map_pow] at hu
    exact lt_of_not_ge fun h ↦ (hu.trans_lt h₂).not_ge
      (pow_le_pow_left₀ ((apply_nonneg (q v) x).trans ht.le) h n)

/-- Multiplicative real seminorms with comparable orders and a common value
in (0,1) on a unit agree. Powers of the unit give the rational comparisons. -/
theorem mulRingSeminorm_eq_of_normalized_le {R : Type*} [CommRing R]
    (w : Rˣ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (x y : MulRingSeminorm R)
    (hx : x w = ρ) (hy : y w = ρ) (hm : ∀ a b, y a ≤ y b → x a ≤ x b) : x = y := by
  have hwx (m : ℤ) : x ((w ^ m : Rˣ) : R) = ρ ^ m := by rw [rank_zpow, hx]
  have hwy (m : ℤ) : y ((w ^ m : Rˣ) : R) = ρ ^ m := by rw [rank_zpow, hy]
  refine MulRingSeminorm.ext fun a ↦ le_antisymm ?_ ?_
  · by_contra! h
    obtain ⟨n,m,h₁,h₂⟩ := rank_between hρ₀ hρ₁ (apply_nonneg y a) h
    have hv : y (a ^ n) ≤ y ((w ^ m : Rˣ) : R) := by
      rw [map_pow, hwy]; exact h₁.le
    have ht := hm _ _ hv
    rw [map_pow, hwx] at ht
    exact h₂.not_ge ht
  · by_contra! h
    obtain ⟨n,m,h₁,h₂⟩ := rank_between hρ₀ hρ₁ (apply_nonneg x a) h
    have hv : y ((w ^ m : Rˣ) : R) ≤ y (a ^ n) := by
      rw [map_pow, hwy]; exact h₂.le
    have ht := hm _ _ hv
    rw [map_pow, hwx] at ht
    exact h₁.not_ge ht

private theorem rank_unicity (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (x y : RankOneSpectrum S ϖ ρ)
    (hm : ∀ a b, y.seminorm a ≤ y.seminorm b → x.seminorm a ≤ x.seminorm b) : x = y := by
  obtain ⟨w, hw⟩ := hϖ.isUnit
  exact RankOneSpectrum.ext (mulRingSeminorm_eq_of_normalized_le w hρ₀ hρ₁ x.seminorm y.seminorm
    (hw.symm ▸ x.normalized) (hw.symm ▸ y.normalized) hm)

-- The locus where the idempotent of a summand has value one is
-- precisely the graph of the projection onto that summand.
private theorem projection_graph {E : Type} [CommRing E] [Algebra S.carrier E]
    (V : Set (RankOneSpectrum S ϖ ρ)) (hV : IsClopen V) (π : E →ₐ[S.carrier] S.carrier)
    (e : E) (he : IsIdempotentElem e) (hπ : π e = 1)
    (hm : ∀ a : E, e * a = e * algebraMap S.carrier E (π a)) :
    IsClopen {y : RankOneSpectrumOver S ϖ ρ E | y.basePoint ∈ V ∧ y.seminorm e = 1} ∧
    ∀ y : RankOneSpectrumOver S ϖ ρ E, (y.basePoint ∈ V ∧ y.seminorm e = 1) ↔
      ∃ x ∈ V, x.liftPoint (letI := x.residueMap.toAlgebra
        (Algebra.ofId S.carrier x.CompletedResidueField).comp π) = y := by
  let Y := RankOneSpectrumOver S ϖ ρ E
  have hc : Continuous (fun y : Y ↦ y.basePoint) := continuous_induced_rng.mpr
    (continuous_pi fun a ↦ (continuous_apply (algebraMap S.carrier E a)).comp continuous_induced_dom)
  have hv : Continuous fun y : Y ↦ y.seminorm e := (continuous_apply e).comp continuous_induced_dom
  have hcl : IsClopen {y : Y | y.seminorm e = 1} := by
    refine ⟨isClosed_eq hv continuous_const, ?_⟩
    have hcompl : {y : Y | y.seminorm e = 1} = {y : Y | y.seminorm e = 0}ᶜ := by
      ext y
      exact ⟨fun h₁ h₀ ↦ zero_ne_one (h₀.symm.trans h₁),
        fun h₀ ↦ (he.map y.seminorm).eq_zero_or_one.resolve_left h₀⟩
    rw [hcompl]
    exact (isClosed_eq hv continuous_const).isOpen_compl
  refine ⟨(hV.preimage hc).inter hcl, fun y ↦ ?_⟩
  let point (x : RankOneSpectrum S ϖ ρ) :=
    letI := x.residueMap.toAlgebra
    (Algebra.ofId S.carrier x.CompletedResidueField).comp π
  have hp (x : RankOneSpectrum S ϖ ρ) (a : E) :
      (x.liftPoint (point x)).seminorm a = x.seminorm (π a) :=
    (x.liftPoint_seminorm (point x) a).trans (x.norm_residueMap (π a))
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨y.basePoint, hy, RankOneSpectrumOver.ext (DFunLike.ext _ _ fun a ↦ (hp _ a).trans ?_)⟩
    have h' := congrArg y.seminorm (hm a)
    rw [map_mul, map_mul, h, one_mul, one_mul] at h'
    exact h'.symm
  · rintro ⟨x, hx, rfl⟩
    have hbase : (x.liftPoint (point x)).basePoint = x :=
      RankOneSpectrum.ext (DFunLike.ext _ _ fun a ↦
        (hp x (algebraMap S.carrier E a)).trans (congrArg x.seminorm (π.commutes a)))
    exact ⟨hbase.symm ▸ hx, (hp x e).trans ((congrArg x.seminorm hπ).trans (map_one _))⟩

open Classical in
-- The two projections of the split quadratic algebra encode a clopen.
private theorem rank_idem (hu : Huber.IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (V : Set (RankOneSpectrum S ϖ ρ)) (hV : IsClopen V) :
    ∃ e : S.carrier, IsIdempotentElem e ∧ ∀ x : RankOneSpectrum S ϖ ρ,
      x.residueMap e = if x ∈ V then 1 else 0 := by
  classical
  let A := S.carrier
  let E := A × A
  have : Algebra.Etale A E := Algebra.Etale.of_equiv (A := Fin 2 → A)
    (AlgEquiv.ofCommutes (RingEquiv.piFinTwo fun _ ↦ A) fun _ ↦ rfl)
  let π₀ : E →ₐ[A] A := AlgHom.fst A A A
  let π₁ : E →ₐ[A] A := AlgHom.snd A A A
  let e₀ : E := (1, 0)
  let e₁ : E := (0, 1)
  have he₀ : IsIdempotentElem e₀ := Prod.ext (one_mul _) (zero_mul _)
  have he₁ : IsIdempotentElem e₁ := Prod.ext (zero_mul _) (one_mul _)
  let X := RankOneSpectrum S ϖ ρ
  let point (x : X) (π : E →ₐ[A] A) :
      letI := x.residueMap.toAlgebra
      E →ₐ[A] x.CompletedResidueField :=
    letI := x.residueMap.toAlgebra
    (Algebra.ofId A x.CompletedResidueField).comp π
  have hm₀ (a : E) : e₀ * a = e₀ * algebraMap A E (π₀ a) :=
    Prod.ext rfl ((zero_mul a.2).trans (zero_mul a.1).symm)
  have hm₁ (a : E) : e₁ * a = e₁ * algebraMap A E (π₁ a) :=
    Prod.ext ((zero_mul a.1).trans (zero_mul a.2).symm) rfl
  let σ (x : X) := point x (if x ∈ V then π₀ else π₁)
  obtain ⟨hc₀, hg₀⟩ := projection_graph V hV π₀ e₀ he₀ rfl hm₀
  obtain ⟨hc₁, hg₁⟩ := projection_graph Vᶜ hV.compl π₁ e₁ he₁ rfl hm₁
  have hg : IsClopen (RankOneSpectrum.sectionGraph σ) := by
    convert hc₀.union hc₁ using 1
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, hg₀, hg₁]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ V
      · exact Or.inl ⟨x, hx, by simp only [σ, ite_eq_left hx]; rfl⟩
      · exact Or.inr ⟨x, hx, by simp only [σ, ite_eq_right hx]; rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, by simp only [σ, ite_eq_left hx]; rfl⟩
      · exact ⟨x, by simp only [σ, ite_eq_right (show x ∉ V from hx)]; rfl⟩
  obtain ⟨s, hsec, _⟩ := RankOneSpectrum.existsUnique_section_of_isClopen_graph hu hρ hρ' σ hg
  refine ⟨s e₀, he₀.map s, fun x ↦ (hsec x e₀).trans ?_⟩
  by_cases hx : x ∈ V
  · simp only [σ, ite_eq_left hx, point, AlgHom.comp_apply, show π₀ e₀ = 1 from rfl, map_one]
  · simp only [σ, ite_eq_right hx, point, AlgHom.comp_apply, show π₁ e₀ = 0 from rfl, map_zero]

open scoped NNReal in
private theorem rank_lift (y : RankOneSpectrum S ϖ ρ) :
    ∃ v : spa S.plus, ∀ a b,
      v.val.valuation a ≤ v.val.valuation b ↔ y.seminorm a ≤ y.seminorm b := by
  let V : Valuation S.carrier ℝ≥0 :=
    { toFun := fun a ↦ ⟨y.seminorm a, apply_nonneg _ _⟩
      map_zero' := NNReal.eq (map_zero y.seminorm)
      map_one' := NNReal.eq (map_one y.seminorm)
      map_mul' := fun a b ↦ NNReal.eq (map_mul y.seminorm a b)
      map_add_le_max' := fun a b ↦ y.isNonarchimedean a b }
  have hc : V.IsContinuous := Valuation.isContinuous_def.mpr fun b ↦ by
    have h : IsOpen {a | y.seminorm a < y.seminorm b} :=
      isOpen_lt y.continuous_seminorm continuous_const
    exact h
  have hp : ofValuation V ∈ spa S.plus := by
    refine (mem_spa_iff _ _).mpr ⟨(isContinuous_ofValuation_iff V).mpr hc, fun a ha ↦ ?_⟩
    rw [vle_ofValuation, map_one]
    exact y.le_one_on_plus a ha
  exact ⟨⟨_, hp⟩, fun a b ↦ (valuation_le_iff _ a b).trans (vle_ofValuation V a b)⟩


-- The height-one generalization is normalized by the value of the chosen
-- pseudo-uniformizer. Its order is a coarsening of the original point.
-- The sub-unit condition for the coarsening uses the argument in
-- TauCeti/AlgebraicGeometry/AdicSpace/Spa/Analytic.lean,
-- copyright (c) 2026 The Tau Ceti contributors, Apache-2.0.
private theorem rank_real (hu : Huber.IsPseudoUniformizer ϖ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (v : spa S.plus) :
    ∃ q : MulRingSeminorm S.carrier, q ϖ = ρ ∧
      ∀ a b, v.val.valuation a ≤ v.val.valuation b → q a ≤ q b := by
  have hv := ((mem_spa_iff _ _).mp v.property).1
  obtain ⟨u, hu'⟩ := hu.isUnit
  have hϖ : v.val.valuation ϖ ≠ 0 := by
    rw [← hu']
    exact (u.map v.val.valuation.toMonoidWithZeroHom.toMonoidHom).ne_zero
  have hm := Valuation.isMicrobial_of_cofinalValue hϖ
    (((isContinuous_def v.val).mp hv).cofinalValue_of_isTopologicallyNilpotent hu.isTopologicallyNilpotent)
  obtain ⟨H,hH,_,hArch,hsupp,hsp⟩ := exists_coarsenByUnits_of_isMicrobial hm
  let w := ofValuation (v.val.valuation.restrict.coarsenByUnits H)
  have hRank : @ValuativeRel.IsRankLeOne S.carrier _ w.toValuativeRel :=
    (isRankLeOne_ofValuation_coarsenByUnits_restrict_iff _ H).mpr hArch
  have hw : w ∈ spa S.plus := by
    refine (mem_spa_iff _ _).mpr ⟨(isContinuous_ofValuation_iff _).mpr
      (((isContinuous_def v.val).mp hv).coarsenByUnits_restrict hH), fun b hb ↦ ?_⟩
    change (ofValuation (v.val.valuation.restrict.coarsenByUnits H)).toValuativeRel.vle b 1
    rw [vle_ofValuation, Valuation.coarsenByUnits_apply, Valuation.coarsenByUnits_apply]
    exact coarsenMapOfValueGroup_monotone H
      (v.val.valuation.restrict_le_iff.mpr (by rw [map_one]; exact valuation_le_one_of_mem_spa v.property hb))
  let := w.toValuativeRel
  let e : ValuativeRel.RankLeOneStruct S.carrier := hRank.nonempty.some
  let f : S.carrier →*₀ ℝ≥0 := e.emb.comp w.valuation.toMonoidWithZeroHom
  have hle (a b : S.carrier) (h : w.valuation a ≤ w.valuation b) : f a ≤ f b := e.strictMono.monotone h
  have hlt (a b : S.carrier) (h : w.valuation a < w.valuation b) : f a < f b := e.strictMono h
  have hα₀ : 0 < (f ϖ : ℝ) := by
    have hv₀ : w.valuation ϖ ≠ 0 := by
      obtain ⟨u, hu'⟩ := hu.isUnit
      rw [← hu']
      exact (u.map w.valuation.toMonoidWithZeroHom.toMonoidHom).ne_zero
    exact_mod_cast (map_zero f ▸ hlt 0 ϖ (by rw [map_zero]; exact pos_iff_ne_zero.mpr hv₀))
  have hα₁ : (f ϖ : ℝ) < 1 := by
    have h := ((isContinuous_def w).mp ((mem_spa_iff _ _).mp hw).1).lt_one_of_isTopologicallyNilpotent
      hu.isTopologicallyNilpotent
    exact_mod_cast (map_one f ▸ hlt ϖ 1 (by rwa [map_one]))
  let s := Real.log ρ / Real.log (f ϖ : ℝ)
  have hs : 0 < s := div_pos_of_neg_of_neg (Real.log_neg hρ₀ hρ₁) (Real.log_neg hα₀ hα₁)
  let q : MulRingSeminorm S.carrier :=
    { toFun := fun a ↦ (f a : ℝ) ^ s
      map_zero' := by rw [map_zero, NNReal.coe_zero, Real.zero_rpow hs.ne']
      map_one' := by rw [map_one, NNReal.coe_one, Real.one_rpow]
      map_mul' := fun a b ↦ by rw [map_mul, NNReal.coe_mul, Real.mul_rpow (f a).coe_nonneg (f b).coe_nonneg]
      neg' := fun a ↦ by
        have h : f (-a) = f a := congrArg e.emb (w.valuation.map_neg a)
        rw [h]
      add_le' := fun a b ↦ by
        have h := w.valuation.map_add a b
        rcases le_total (w.valuation a) (w.valuation b) with hab | hba
        · rw [max_eq_right hab] at h
          exact (Real.rpow_le_rpow (f (a+b)).coe_nonneg (by exact_mod_cast hle _ _ h) hs.le).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg (f a).coe_nonneg _))
        · rw [max_eq_left hba] at h
          exact (Real.rpow_le_rpow (f (a+b)).coe_nonneg (by exact_mod_cast hle _ _ h) hs.le).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (f b).coe_nonneg _)) }
  refine ⟨q, ?_, fun a b hab ↦ ?_⟩
  · change (f ϖ : ℝ) ^ s = ρ
    rw [Real.rpow_def_of_pos hα₀]
    dsimp only [s]
    rw [mul_comm, div_mul_cancel₀ _ (Real.log_neg hα₀ hα₁).ne, Real.exp_log hρ₀]
  · exact Real.rpow_le_rpow (f a).coe_nonneg
      (by exact_mod_cast hle _ _ (valuation_le_of_specializes_of_supp_eq hsp hsupp hab)) hs.le

private theorem rank_cofinal (v : Spv S.carrier) (hv : v.IsContinuous) {π : S.carrier}
    (hp : IsTopologicallyNilpotent π) :
    ∀ γ, 0 < γ → ∃ n : ℕ, v.valuation π ^ n < γ := by
  let := v.toValuativeRel
  rw [isContinuous_def, valuation_def] at hv
  rw [valuation_def]
  intro γ hγ
  obtain ⟨a, b, rfl⟩ := ValuativeRel.exists_valuation_div_valuation_eq γ
  exact Valuation.exists_pow_lt_of_isTopologicallyNilpotent
    ((hv.isOpen_lt_div a (ValuativeRel.valuation_posSubmonoid_ne_zero b)).mem_nhds
      (by rw [Set.mem_ofPred_eq, map_zero]; exact hγ)) hp

section AdicCompactness
open ValuationSpectrum Filter Topology
variable {E : Type} [CommRing E]

/-- Taking each comparison along an ultrafilter gives a limit in the valuation spectrum. -/
private theorem rank_ultrafilter (F : Ultrafilter (Spv E)) :
    ∃ v : Spv E, ↑F ≤ 𝓝 v ∧ ∀ a b, v.toValuativeRel.vle a b ↔
      ∀ᶠ w : Spv E in F, w.toValuativeRel.vle a b := by
  let v : Spv E := ⟨{
    vle := fun a b ↦ ∀ᶠ w : Spv E in F, w.toValuativeRel.vle a b
    vle_total := fun a b ↦ Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.vle_total a b)
    vle_trans := fun h k ↦ (h.and k).mono fun w hw ↦ w.toValuativeRel.vle_trans hw.1 hw.2
    vle_add := fun h k ↦ (h.and k).mono fun w hw ↦ w.toValuativeRel.vle_add hw.1 hw.2
    mul_vle_mul_left := fun h c ↦ h.mono fun w hw ↦ w.toValuativeRel.mul_vle_mul_left hw c
    vle_mul_cancel := fun h k ↦ ((Ultrafilter.eventually_not.mpr h).and k).mono
      fun w hw ↦ w.toValuativeRel.vle_mul_cancel hw.1 hw.2
    not_vle_one_zero := Ultrafilter.eventually_not.mp
      (Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.not_vle_one_zero)
    vle_mul_comm := Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.vle_mul_comm }⟩
  refine ⟨v, ?_, fun _ _ ↦ Iff.rfl⟩
  rw [instTopologicalSpace_eq_generateFrom, TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ ?_
  rintro _ ⟨hv, a, b, rfl⟩
  obtain ⟨hle, hne⟩ := (mem_basicOpen_iff a b v).mp hv
  apply le_principal_iff.mpr
  exact (Eventually.and hle (Ultrafilter.eventually_not.mpr hne)).mono
    fun w hw ↦ (mem_basicOpen_iff a b w).mpr hw

/-- Restricting to an ideal only discards values below every retained nonzero value. -/
private theorem rank_specializes_restrict (v : Spv E) (I : Ideal E)
    (hfg : ∃ J : Ideal E, J.FG ∧ I.radical = J.radical) :
    v ⤳ restrictToIdeal v I hfg := by
  refine specializes_of_forall_mem_basicOpen fun a b h ↦ ?_
  obtain ⟨hle, hne⟩ := (mem_basicOpen_iff a b _).mp h
  have hb : v.valuation.restrictToIdeal I hfg b ≠ 0 :=
    fun hz ↦ hne ((vle_restrictToIdeal v I hfg b 0).mpr (.inl hz))
  refine (mem_basicOpen_iff_valuation a b v).mpr ⟨?_, fun hz ↦
    hb (v.valuation.restrictToIdeal_apply_of_eq_zero I hfg hz)⟩
  rcases (vle_restrictToIdeal v I hfg a b).mp hle with ha | ⟨_, hab⟩
  · exact le_of_not_gt fun hba ↦ v.valuation.restrictToIdeal_ne_zero_of_le I hfg hb hba.le ha
  · exact (valuation_le_iff v a b).mpr hab

/-- The ultrafilter limit need not be continuous. Restrict it to the extended ideal of
definition to get a continuous specialization, still bounded by one on the plus ring. -/
private theorem rank_compact_spa [TopologicalSpace E] [IsTopologicalRing E]
    (P : Huber.PairOfDefinition E) (Aplus : Subring E) : CompactSpace (spa Aplus) := by
  apply isCompact_iff_compactSpace.mp
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun F hF ↦ ?_
  have he : ∀ᶠ w : Spv E in F, w ∈ spa Aplus := hF
  obtain ⟨v, hv, hcmp⟩ := rank_ultrafilter F
  let I := P.extendedIdealOfDefinition
  have hfg : ∃ J : Ideal E, J.FG ∧ I.radical = J.radical :=
    ⟨I, P.fg_extendedIdealOfDefinition, rfl⟩
  have hs := rank_specializes_restrict v I hfg
  refine ⟨restrictToIdeal v I hfg, (mem_spa_iff _ _).mpr ⟨?_, ?_⟩, hv.trans hs⟩
  · refine isContinuous_of_mem_spvOfIdeal_of_forall_vlt_one P
      (restrictToIdeal_mem_spvOfIdeal v I hfg) fun a ha ↦ ?_
    refine vlt_of_specializes hs ?_
      (Or.inr (restrictToIdeal v I hfg).toValuativeRel.not_vle_one_zero)
    intro h
    obtain ⟨w, hw, hw'⟩ := (he.and ((hcmp _ _).mp h)).exists
    exact not_vle_one_of_isContinuous_of_mem_idealOfDefinition P ((mem_spa_iff _ _).mp hw).1 ha hw'
  · intro a ha
    refine (vle_restrictToIdeal v I hfg a 1).mpr (Or.inr ⟨by rw [map_one]; exact one_ne_zero, ?_⟩)
    exact (hcmp _ _).mpr (he.mono fun w hw ↦ ((mem_spa_iff _ _).mp hw).2 a ha)

end AdicCompactness


-- Each fibre has a common generalization given by its normalized point.
-- Thus clopens descend through the compact quotient without a stalk comparison.
private theorem rank_quotient (hu : Huber.IsPseudoUniformizer ϖ)
    (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    ∃ f : spa S.plus → RankOneSpectrum S ϖ ρ, IsQuotientMap f ∧
      (∀ v a, (f v).residueMap a ≠ 0 ↔ v.val.valuation a ≠ 0) ∧
      ∀ V : Set (spa S.plus), IsClopen V → f ⁻¹' (f '' V) = V := by
  choose q hn hm using fun v : spa S.plus ↦
    rank_real hu h₀ h₁ v
  have hb (v) (a) (ha : a ∈ S.plus) : q v a ≤ 1 := by
    have hv := valuation_le_one_of_mem_spa v.property ha
    rw [← map_one v.val.valuation] at hv
    exact (hm v _ _ hv).trans_eq (map_one _)
  let f (v : spa S.plus) : RankOneSpectrum S ϖ ρ :=
    ⟨q v, rank_seminorm_continuous hu h₀ h₁ (q v) (hb v) (hn v), hb v, hn v⟩
  have hz (v : spa S.plus) (a) : q v a ≠ 0 ↔ v.val.valuation a ≠ 0 := by
    constructor
    · intro h ha
      have h' := hm v a 0 (by rw [ha, map_zero])
      rw [map_zero] at h'
      exact h (le_antisymm h' (apply_nonneg _ _))
    · intro ha
      obtain ⟨n, h⟩ := rank_cofinal _ ((mem_spa_iff _ _).mp v.property).1
        hu.isTopologicallyNilpotent _ (pos_iff_ne_zero.mpr ha)
      rw [← map_pow] at h
      have hh := hm v _ _ h.le
      rw [map_pow, hn] at hh
      exact ((pow_pos h₀ n).trans_le hh).ne'
  have hc : Continuous f := by
    obtain ⟨w, hw⟩ := hu.isUnit
    exact continuous_induced_rng.mpr (continuous_pi fun a ↦
      rank_continuous q hm w (fun v ↦ by rw [hw]; exact hn v) h₀ h₁ a)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨v, hv⟩ := rank_lift x
    exact ⟨v, rank_unicity hu h₀ h₁ _ _ (fun a b h ↦ hm v a b ((hv a b).mpr h))⟩
  have : CompactSpace (spa S.plus) := rank_compact_spa
    (Classical.choice Huber.IsHuberRing.nonempty_pairOfDefinition) _
  have : T2Space (RankOneSpectrum S ϖ ρ) := RankOneSpectrum.t2Space_rankOneSpectrum
  refine ⟨f, hc.isClosedMap.isQuotientMap hc hs, fun v a ↦ ?_, fun V hV ↦ ?_⟩
  · rw [← norm_ne_zero_iff, RankOneSpectrum.norm_residueMap]
    exact hz v a
  · refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro z ⟨v, hv, he⟩
    obtain ⟨u, hu'⟩ := rank_lift (f v)
    have hsp (t) (ht : f v = f t) : u ⤳ t := by
      apply IsInducing.subtypeVal.specializes_iff.mp
      refine specializes_of_forall_mem_basicOpen fun a b h ↦ ?_
      obtain ⟨hle, hne⟩ := (mem_basicOpen_iff_valuation a b _).mp h
      apply (mem_basicOpen_iff_valuation a b _).mpr
      refine ⟨(hu' a b).mpr (by rw [ht]; exact hm t _ _ hle), fun hzero ↦ ?_⟩
      have h' := (hu' b 0).mp (by rw [hzero, map_zero])
      rw [ht, map_zero] at h'
      exact (hz t b).mpr hne (le_antisymm h' (apply_nonneg _ _))
    exact (hsp z he).mem_closed hV.isClosed ((hsp v rfl).mem_open hV.isOpen hv)

/-- A clopen of the adic spectrum of a complete uniform Tate ring is
cut out by an idempotent, using the clopen graph theorem on the normalized
spectrum. -/
theorem spa_clopen_idempotent (V : Set (spa S.plus)) (hV : IsClopen V) :
    ∃ e : S.carrier, IsIdempotentElem e ∧ ∀ x : spa S.plus,
      x ∈ V ↔ x.val.valuation e ≠ 0 := by
  classical
  obtain ⟨π, hπ⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := S.carrier)
  have h₀ : (0 : ℝ) < 1/2 := by norm_num
  have h₁ : (1/2 : ℝ) < 1 := by norm_num
  obtain ⟨f, hf, hz, hs⟩ := rank_quotient (S := S) hπ h₀ h₁
  have hW : IsClopen (f '' V) := by
    rw [← hf.isClopen_preimage, hs V hV]
    exact hV
  obtain ⟨e, he, h⟩ := rank_idem hπ h₀ h₁ (f '' V) hW
  refine ⟨e, he, fun x ↦ ?_⟩
  rw [← hz x e, h (f x), ← Set.mem_preimage, hs V hV]
  by_cases hx : x ∈ V
  · rw [ite_eq_left hx]
    exact ⟨fun _ ↦ one_ne_zero, fun _ ↦ hx⟩
  · rw [ite_eq_right hx]
    exact ⟨fun h' ↦ (hx h').elim, fun h' ↦ (h' rfl).elim⟩

/-- The spectrum is nonempty for a nonzero complete uniform Tate ring. -/
theorem spa_nonempty [Nontrivial S.carrier] : Nonempty (spa S.plus) := by
  obtain ⟨π, hπ⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := S.carrier)
  have h₀ : (0 : ℝ) < 1/2 := by norm_num
  have h₁ : (1/2 : ℝ) < 1 := by norm_num
  by_contra! h
  have hz := (normalizedSpectralNorm_spec S π hπ.isUnit hπ.isTopologicallyNilpotent
    (1/2) h₀ h₁).2.2.2.2.2.2.1 1
  have hR : IsEmpty (RankOneSpectrum S π (1/2)) := ⟨fun x ↦ h.false (rank_lift x).choose⟩
  exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))

/-- A complete uniform Tate domain has connected adic spectrum. -/
theorem spa_domain_connected [IsDomain S.carrier] : ConnectedSpace (spa S.plus) := by
  refine connectedSpace_iff_clopen.mpr ⟨spa_nonempty, fun V hV ↦ ?_⟩
  obtain ⟨e, he, h⟩ := spa_clopen_idempotent V hV
  rcases he.eq_zero_or_one with rfl | rfl
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ (h x).mp hx (map_zero _))
  · exact Or.inr (Set.eq_univ_of_forall fun x ↦ (h x).mpr (by rw [map_one]; exact one_ne_zero))

end Clopens

end Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools
