module

public import Masullo.PartIV.Chapter1.IntermediateQuotientAnnuli
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Bands_Imports

/-! Complete IV.1.8.2–3, pp. 398–399. An enlarged fundamental band for cyclic descent. -/

public section

noncomputable section
namespace Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonBands

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open AtlasTools TauCeti TauCeti.ValuationSpectrum Filter Topology

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {B : Base D} (a : Generator D) (T : TowerParameter D.w M)
local notation "E" => D.v.adicCompletion F

section Divisibility

variable {S : Type} [CommRing S]

-- The quotient lies in the chosen plus ring, also on the boundary of a band.
private def Divides (P : Subring S) (x y : S) : Prop := ∃ b ∈ P, y = x * b

variable {P : Subring S} {x y z : S}

private theorem Divides.refl (P : Subring S) (x : S) : Divides P x x :=
  ⟨1, P.one_mem, (mul_one x).symm⟩

private theorem Divides.trans (h : Divides P x y) (k : Divides P y z) : Divides P x z := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := k
  exact ⟨_, P.mul_mem hb hd, mul_assoc ..⟩

private theorem Divides.pow (h : Divides P x y) (n : ℕ) : Divides P (x ^ n) (y ^ n) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨_, P.pow_mem hb n, mul_pow ..⟩

private theorem Divides.mono (hx : x ∈ P) {n m : ℕ} (h : n ≤ m) :
    Divides P (x ^ n) (x ^ m) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, P.pow_mem hx d, pow_add ..⟩

private theorem Divides.of_pow {W : UniformTateTest (𝓞 H)} {x y : W.carrier}
    (hx : IsUnit x) {n : ℕ} (hn : 0 < n) (h : Divides W.plus (x ^ n) (y ^ n)) :
    Divides W.plus x y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨b,hb,he⟩ := h
  refine ⟨↑u⁻¹ * y, W.isIntegrallyClosed_plus _ (IsIntegral.of_pow hn ?_), ?_⟩
  · rw [mul_pow, he, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    exact isIntegral_algebraMap (x := (⟨b,hb⟩ : W.plus))
  · rw [← mul_assoc, Units.mul_inv, one_mul]

-- Cross multiply the two endpoint inequalities before extracting the root.
private theorem normalize_bounds {W : UniformTateTest (𝓞 H)} {x y π : W.carrier}
    (hx : x ∈ W.plus) (hy : IsUnit y) (hp : IsUnit π)
    {l r : ℚ} (hl : 0 < l) (hr : l < r)
    (lo : Divides W.plus (x ^ l.num.toNat) (π ^ l.den))
    (hi : Divides W.plus (π ^ r.den) (x ^ r.num.toNat))
    {m k N : ℕ} (hk : 0 < k) (hlo : (m : ℚ) / k ≤ l) (hhi : r ≤ (m : ℚ) / k * N)
    (h₁ : Divides W.plus (y ^ k) (x ^ m)) (h₂ : Divides W.plus (x ^ m) (y ^ k)) :
    Divides W.plus y π ∧ Divides W.plus π (y ^ N) := by
  have eq (s : ℚ) (hs : 0 < s) : (s.num.toNat : ℚ) / s.den = s := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.mpr hs).le, Rat.num_div_den]
  have h₁' : m * l.den ≤ l.num.toNat * k := by
    have h := (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr l.den_pos)).mp
      (hlo.trans_eq (eq l hl).symm)
    exact_mod_cast h
  have h₂' : r.num.toNat * k ≤ m * N * r.den := by
    rw [div_mul_eq_mul_div] at hhi
    have h := (div_le_div_iff₀ (Nat.cast_pos.mpr r.den_pos) (Nat.cast_pos.mpr hk)).mp
      ((eq r (hl.trans hr)).trans_le hhi)
    exact_mod_cast h
  constructor
  · apply Divides.of_pow (W := W) hy (Nat.mul_pos hk l.den_pos)
    rw [pow_mul, Nat.mul_comm k, pow_mul]
    refine (h₁.pow _).trans (Divides.trans ?_ (lo.pow k))
    rw [← pow_mul, ← pow_mul]
    exact Divides.mono hx h₁'
  · apply Divides.of_pow (W := W) hp (Nat.mul_pos r.den_pos hk)
    rw [pow_mul π, ← pow_mul y, Nat.mul_comm r.den, ← Nat.mul_assoc, Nat.mul_comm N,
      pow_mul y, pow_mul y]
    refine (hi.pow k).trans (Divides.trans ?_ ((h₂.pow N).pow _))
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    exact Divides.mono hx (h₂'.trans_eq (Nat.mul_assoc ..))

end Divisibility

section Enclosure

-- Use the mixed chart argument of IntermediateQuotientGeometry with a
-- common pair of bounds for both tests.
private theorem uniformizer_nilpotent (U : IntegralLocalTest M D.w.w) :
    IsTopologicallyNilpotent (U.toV D.w.π) := by
  have hπ : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
  exact hπ.map U.continuous_toV

private theorem generic_uniformizer_unit (U : X M B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) : IsUnit (U.toV D.w.π) := by
  have hn : (D.w.π : D.w.w.adicCompletion H) ≠ 0 :=
    Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
  rcases hB with rfl | ⟨A, rfl⟩
  · rw [← RingHom.congr_fun U.comm D.w.π]
    exact hn.isUnit.map U.coeff
  · rw [← RingHom.congr_fun U.comm D.w.π]
    exact (hn.isUnit.map A.inc).map U.coeff

private theorem mixed_chart_exists (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (l r : ℚ) (hl : 0 < l) (hr : l < r) :
    ∃ C : X M B, ConnectedSpace (spa C.test.plus) ∧
      (∀ U : X M B, LocalChart.Factors T U.toIntegralLocalTest (.mixed l r hl hr) ↔
        Nonempty (Arrow ⟨B, ⊥⟩ C U)) ∧
      ∀ U : X M B, Subsingleton (Arrow ⟨B, ⊥⟩ C U) := by
  rcases hB with rfl | ⟨A, rfl⟩
  · obtain ⟨C, hD, _, hC, hu⟩ := arithmetic_chart_represents T l r hl hr
    have := hD
    exact ⟨C, spa_domain_connected, hC, hu⟩
  · obtain ⟨C, hd, hC, hu⟩ := geometric_chart_represents A T l r hl hr
    exact ⟨C, geometric_chart_connected A T C hC hd, hC, hu⟩

private theorem ratio_eventually_plus (S : UniformTateTest (𝓞 H)) (b c : S.carrier)
    (hb : IsTopologicallyNilpotent b) (hc : IsUnit c) :
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ S.plus, b ^ n = c * x := by
  obtain ⟨u, hu⟩ := hc.exists_right_inv
  have h : Tendsto (fun n : ℕ ↦ u * b ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := u)).mul hb
  filter_upwards [h.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)] with n hn
  exact ⟨_, hn, by rw [← mul_assoc, hu, one_mul]⟩

private def enclosingBand (n : ℕ) (hn : 1 < n) : LocalChart.Band :=
  let h : (1 : ℚ) < n := by exact_mod_cast hn
  .mixed (n : ℚ)⁻¹ n (inv_pos.mpr (zero_lt_one.trans h)) ((inv_lt_one_of_one_lt₀ h).trans h)

private theorem eventually_enclosingBand
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) (U : X M B) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 1 < n, LocalChart.Factors T U.toIntegralLocalTest (enclosingBand n hn) := by
  have hπ := generic_uniformizer_unit U hB
  have hπ' := uniformizer_nilpotent U.toIntegralLocalTest
  have hτ := T.punctured U.toIntegralLocalTest
  filter_upwards [ratio_eventually_plus U.test _ _ hπ' hτ.isUnit,
    ratio_eventually_plus U.test _ _ hτ.isTopologicallyNilpotent hπ] with n h₁ h₂ hn
  have hn' := Nat.zero_lt_of_lt hn
  simp only [enclosingBand, LocalChart.Factors, Rat.inv_natCast_num_of_pos hn',
    Rat.inv_natCast_den_of_pos hn', Int.toNat_one, Rat.den_natCast, Rat.num_natCast,
    Int.toNat_natCast, pow_one]
  exact ⟨hπ, h₁, h₂⟩

include T in
/-- Any two tests receive arrows from one connected representing band. Uniqueness
for fixed scalar holds on this chart even for targets with empty spectrum. -/
theorem enclose (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) (U W : X M B) :
    ∃ C : X M B, ConnectedSpace (spa C.test.plus) ∧
      Nonempty (Arrow ⟨B, ⊥⟩ C U) ∧ Nonempty (Arrow ⟨B, ⊥⟩ C W) ∧
      ∀ Z : X M B, Subsingleton (Arrow ⟨B, ⊥⟩ C Z) := by
  obtain ⟨n, hn, hU, hW⟩ := ((eventually_gt_atTop 1).and
    ((eventually_enclosingBand T hB U).and (eventually_enclosingBand T hB W))).exists
  have h : (1 : ℚ) < n := by exact_mod_cast hn
  obtain ⟨C, hC, he, hu⟩ := mixed_chart_exists T hB (n : ℚ)⁻¹ n
    (inv_pos.mpr (zero_lt_one.trans h)) ((inv_lt_one_of_one_lt₀ h).trans h)
  exact ⟨C, hC, (he U).mp (hU hn), (he W).mp (hW hn), hu⟩

end Enclosure

section Nearby

private theorem seminorm_in_open_unit_interval {S : UniformTateTest (𝓞 H)}
    {p : S.carrier} {r : ℝ} (x : RankOneSpectrum S p r) {b : S.carrier}
    (hu : IsUnit b) (hn : IsTopologicallyNilpotent b) :
    0 < x.seminorm b ∧ x.seminorm b < 1 := by
  refine ⟨lt_of_le_of_ne (apply_nonneg x.seminorm b) (hu.map x.seminorm).ne_zero.symm, ?_⟩
  have hlim := (x.continuous_seminorm.tendsto 0).comp hn
  rw [map_zero] at hlim
  simpa only [abs_of_nonneg (apply_nonneg x.seminorm b)] using
    tendsto_pow_atTop_nhds_zero_iff.mp (hlim.congr fun k ↦ map_pow x.seminorm b k)

private theorem strict_bounds {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y)
    (hy' : y < 1) (q : ℕ) (hq : 1 < q) :
    ∃ l r : ℚ, 0 < l ∧ l < r ∧ r < q*l ∧
      y ^ l.den < x ^ l.num.toNat ∧ x ^ r.num.toNat < y ^ r.den := by
  let c := Real.log y / Real.log x
  have hn := Real.log_neg hx hx'
  have hc : 0 < c := div_pos_of_neg_of_neg (Real.log_neg hy hy') hn
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (div_lt_self hc hq')
  have hl₀ := (div_pos hc (zero_lt_one.trans hq')).trans hl
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ((div_lt_iff₀' (zero_lt_one.trans hq')).mp hl)
  have hlq : 0 < l := by exact_mod_cast hl₀
  have hlr : l < r := by exact_mod_cast hl'.trans hr
  have hlog (b : ℚ) (hb : 0 < b) :
      Real.log (x ^ b.num.toNat) = b.den * (b * Real.log x) := by
    have h : (b.num.toNat : ℚ) = b * b.den := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hb.le)]
      exact (div_eq_iff (by exact_mod_cast b.den_ne_zero)).mp b.num_div_den
    rw [Real.log_pow, show (b.num.toNat : ℝ) = b * (b.den : ℝ) by exact_mod_cast h,
      mul_comm (b : ℝ), mul_assoc]
  refine ⟨l,r,hlq,hlr,by exact_mod_cast hr',?_,?_⟩
  · rw [← Real.log_lt_log_iff (pow_pos hy _) (pow_pos hx _), Real.log_pow, hlog l hlq]
    exact mul_lt_mul_of_pos_left ((lt_div_iff_of_neg hn).mp hl') (by exact_mod_cast l.den_pos)
  · rw [← Real.log_lt_log_iff (pow_pos hx _) (pow_pos hy _), Real.log_pow y, hlog r (hlq.trans hlr)]
    exact mul_lt_mul_of_pos_left ((div_lt_iff_of_neg hn).mp hr) (by exact_mod_cast r.den_pos)

-- Complete using the subring of elements bounded by one on V. Each residue
-- map on V extends to this completion, and the original ring has dense image.
open scoped NNReal in
private theorem completion_near {S : UniformTateTest (𝓞 H)} {π : S.carrier}
    (hp : Huber.IsPseudoUniformizer π) {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (V : Set (RankOneSpectrum S π ρ)) :
    ∃ (Z : UniformTateTest (𝓞 H)) (f : S ⟶ Z), DenseRange f.toRingHom ∧
      (∀ r, (∀ x ∈ V, x.seminorm r ≤ 1) → f.toRingHom r ∈ Z.plus) ∧
      ∀ x ∈ V, ∃ j : Z ⟶ x.residueFieldTest h₀ h₁, f ≫ j = x.residueFieldTestHom h₀ h₁ := by
  let v (x : V) : Valuation S.carrier ℝ≥0 :=
    { toFun := fun a ↦ ⟨x.val.seminorm a, apply_nonneg _ _⟩
      map_zero' := NNReal.eq (map_zero _)
      map_one' := NNReal.eq (map_one _)
      map_mul' := fun _ _ ↦ NNReal.eq (map_mul _ _ _)
      map_add_le_max' := fun a b ↦ x.val.isNonarchimedean a b }
  let P : Subring S.carrier := ⨅ x, (v x).integer
  have hle : S.plus ≤ P := fun a ha ↦ Subring.mem_iInf.mpr fun x ↦ x.val.le_one_on_plus a ha
  have hI (a : S.carrier) (h : IsIntegral P a) : a ∈ P := by
    refine Subring.mem_iInf.mpr fun x ↦ ?_
    let W := (v x).integer
    let _ : Algebra P W := (Subring.inclusion (show P ≤ W from iInf_le _ x)).toAlgebra
    have : IsScalarTower P W S.carrier := IsScalarTower.of_algebraMap_eq' rfl
    exact (Valuation.integer.integers (v x)).mem_of_integral (IsIntegral.tower_top (A := W) h)
  obtain ⟨q,hq⟩ := hp.isUnit
  have hnil : IsTopologicallyNilpotent q.val := hq.symm ▸ hp.isTopologicallyNilpotent
  have hc (a : S.carrier) : ∃ n : ℕ, q.val ^ n * a ∈ P := by
    obtain ⟨n,hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hnil
      (S.isOpen_plus.mem_nhds S.plus.zero_mem) a
    exact ⟨n,hle (by rw [mul_comm]; exact hn)⟩
  obtain ⟨Z,i,hi,hd,hm,ht,he,_⟩ := principal_uniform_completion P q
    (hle (S.mem_plus_of_isTopologicallyNilpotent hnil)) hc hI S.algebraMapB (fun b ↦ hle (S.map_mem_plus b))
  let f : S ⟶ Z := ⟨i, ht S.plus (RingHom.id _) q S.isOpen_plus rfl (fun _ ha ↦ hle ha),
    fun a ha ↦ hm a (hle ha), hi⟩
  refine ⟨Z,f,hd,fun r hr ↦ hm r (Subring.mem_iInf.mpr fun x ↦ hr x.val x.property), ?_⟩
  intro x hx
  let m := x.residueFieldTestHom h₀ h₁
  have hm' (a) (ha : a ∈ P) : m.toRingHom a ∈ (x.residueFieldTest h₀ h₁).plus := by
    dsimp only [m]
    rw [RankOneSpectrum.residueFieldTestHom_toRingHom]
    change ‖x.residueMap a‖ ≤ 1
    rw [x.norm_residueMap]
    exact (Subring.mem_iInf.mp ha ⟨x,hx⟩ : a ∈ (v ⟨x,hx⟩).integer)
  obtain ⟨j,hj⟩ := he _ m.toRingHom (hnil.map m.continuous_toRingHom) hm' m.commutes
  exact ⟨j,UniformTateTest.Hom.ext hj⟩

private theorem bound_division {S Z : UniformTateTest (𝓞 H)} {π : S.carrier}
    {ρ : ℝ} {V : Set (RankOneSpectrum S π ρ)} (f : S ⟶ Z)
    (h : ∀ r, (∀ x ∈ V, x.seminorm r ≤ 1) → f.toRingHom r ∈ Z.plus)
    (s u : S.carrier) (hu : IsUnit u) (hV : ∀ x ∈ V, x.seminorm s < x.seminorm u) :
    ∃ b ∈ Z.plus, f.toRingHom s = f.toRingHom u * b := by
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  refine ⟨_, h (w*s) (fun x hx ↦ ?_), by rw [← map_mul, ← mul_assoc, hw, one_mul]⟩
  rw [map_mul, mul_comm]
  have he := congrArg x.seminorm hw
  rw [map_mul,map_one] at he
  exact (mul_le_mul_of_nonneg_right (hV x hx).le (apply_nonneg _ _)).trans_eq he

/-- On a generic test the coefficient uniformizer can be used for normalization. -/
theorem pi_pseudo (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) (W : X M B) :
    Huber.IsPseudoUniformizer (W.toV D.w.π) :=
  Huber.isPseudoUniformizer_iff.mpr ⟨generic_uniformizer_unit W hB, uniformizer_nilpotent W.toIntegralLocalTest⟩

/-- A dense restriction to a narrow annulus through which the completed residue maps
of all nearby normalized points factor. The two bounds are strict at the given point. -/
theorem nearby_patch (a : Generator D) (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (W : X M B) {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (x : RankOneSpectrum W.test (W.toV D.w.π) ρ) :
    ∃ (Z : Patch a T B) (f : Arrow (cyclic a B) W Z.test), f.a = 1 ∧ DenseRange f.φ.toRingHom ∧
      ∀ᶠ y in 𝓝 x, ∃ j : Z.test.test ⟶ y.residueFieldTest h₀ h₁,
        f.φ ≫ j = y.residueFieldTestHom h₀ h₁ := by
  let π := W.toV D.w.π
  let τ := T.root W.toIntegralLocalTest 0
  have hp := pi_pseudo hB W
  have ht := T.punctured W.toIntegralLocalTest
  obtain ⟨hx,hx'⟩ := seminorm_in_open_unit_interval x ht.isUnit ht.isTopologicallyNilpotent
  obtain ⟨l,r,hl,hr,hs,hl',hr'⟩ := strict_bounds hx hx' h₀ h₁ D.q D.q_spec.1
  let V : Set (RankOneSpectrum W.test π ρ) := {y |
    y.seminorm (π ^ l.den) < y.seminorm (τ ^ l.num.toNat) ∧
    y.seminorm (τ ^ r.num.toNat) < y.seminorm (π ^ r.den)}
  have hv : V ∈ 𝓝 x := by
    have hc (b) : Continuous (fun y : RankOneSpectrum W.test π ρ ↦ y.seminorm b) :=
      (continuous_apply b).comp continuous_induced_dom
    refine ((isOpen_lt (hc _) (hc _)).inter (isOpen_lt (hc _) (hc _))).mem_nhds ?_
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,π,τ,map_pow,x.normalized]
    exact ⟨hl',hr'⟩
  obtain ⟨S,i,hd,hm,he⟩ := completion_near hp h₀ h₁ V
  let Z := pullTest W S i
  have hroot : i.toRingHom τ = T.root Z.toIntegralLocalTest 0 :=
    map_parameter_root T (⟨⟨i,rfl⟩,rfl⟩ : IntegralLocalTest.Hom
      W.toIntegralLocalTest Z.toIntegralLocalTest) 0
  have hcoeff : i.toRingHom π = Z.toV D.w.π := rfl
  obtain ⟨C,_,hc,hu⟩ := mixed_chart_exists T hB l r hl hr
  let A : Annulus T B := ⟨l,r,hl,hr,hs,C,hc,hu⟩
  have hZ : LocalChart.Factors T Z.toIntegralLocalTest (.mixed l r hl hr) := by
    refine ⟨(pi_pseudo hB Z).isUnit, ?_, ?_⟩
    · obtain ⟨b,hb,h⟩ := bound_division i hm (π ^ l.den) (τ ^ l.num.toNat) (ht.isUnit.pow _) (fun _ h ↦ h.1)
      simp only [map_pow, hcoeff, hroot] at h
      exact ⟨b,hb,h⟩
    · obtain ⟨b,hb,h⟩ := bound_division i hm (τ ^ r.num.toNat) (π ^ r.den) (hp.isUnit.pow _) (fun _ h ↦ h.2)
      simp only [map_pow, hcoeff, hroot] at h
      exact ⟨b,hb,h⟩
  obtain ⟨j⟩ := (hc Z).mp hZ
  exact ⟨⟨Z, A, ⟨includeIdentity _ j⟩⟩, pullArrow (cyclic a B) W S i, rfl, hd,
    Filter.mem_of_superset hv (fun y hy ↦ he y hy)⟩

end Nearby

section Translates

-- The plus-ring calculation in IntermediateQuotientAnnuli also applies
-- to translated tests, before imposing the narrow annulus bounds.
private theorem towerEvaluation_mem_plus (W : IntegralLocalTest M D.w.w)
    (z : CompletedTower D.w.π (divisionStep D.w M)) :
    (existsUnique_towerEvaluation D.w W).exists.choose z ∈ W.test.plus := by
  let f := divisionStep D.w M
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  have hφ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  obtain ⟨N, hN⟩ := hφ.continuous _ (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)
  obtain ⟨i, P, hP⟩ := chart_stage_approx D.w.π f z N
  have hconst (b : D.w.w.adicCompletionIntegers H) (j : ℕ) :
      towerStage D.w.π f j (PowerSeries.C b) = towerStage D.w.π f 0 (PowerSeries.C b) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hb : (PowerSeries.C b).subst f = PowerSeries.C b := PowerSeries.subst_C b
      exact (congrArg (towerStage D.w.π f (j + 1)) hb).symm.trans
        ((towerStage_succ D.w.π f j (PowerSeries.C b)).trans ih)
  let ψ := φ.comp (towerStage D.w.π f i)
  have hC (b : D.w.w.adicCompletionIntegers H) : (ψ.comp PowerSeries.C) b ∈ W.test.plus := by
    rw [RingHom.comp_apply, show ψ (PowerSeries.C b) = φ (towerStage D.w.π f i
      (PowerSeries.C b)) from rfl, hconst, hφ.constants]
    exact W.map_plus b
  have hX : ψ PowerSeries.X ∈ W.test.plus := by
    rw [show ψ PowerSeries.X = φ (towerStage D.w.π f i PowerSeries.X) from rfl, hφ.coord]
    exact W.test.mem_plus_of_isTopologicallyNilpotent (W.pt.isTopologicallyNilpotent _)
  obtain ⟨m, hm⟩ := chart_stage_radical D.w M i
  have htail := hN _ (show towerStage D.w.π f i
      (PowerSeries.X ^ (m * N) * PowerSeries.mk (fun j ↦ P.coeff (j + m * N))) ∈
        towerIdeal D.w.π f ^ N by
    rw [map_mul, map_pow, pow_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm N))
  have htrunc : ψ (↑(P.trunc (m * N)) : PowerSeries _) ∈ W.test.plus := by
    rw [PowerSeries.ringHom_coe_eq_eval₂, Polynomial.eval₂_eq_sum_range]
    exact W.test.plus.sum_mem fun j _ ↦ W.test.plus.mul_mem (hC _) (W.test.plus.pow_mem hX j)
  have hstage : ψ P ∈ W.test.plus := by
    rw [PowerSeries.eq_X_pow_mul_shift_add_trunc (m * N) P, map_add]
    exact W.test.plus.add_mem htail htrunc
  have hdiff := hN _ hP
  rw [map_sub] at hdiff
  exact sub_add_cancel (φ z) (ψ P) ▸ W.test.plus.add_mem hdiff hstage

private theorem root_step (U : IntegralLocalTest M D.w.w) :
    ∃ ε : U.test.plusˣ,
      T.root (translate D a.localScalar U) 0 =
        T.root U 0 ^ D.q * (ε.val : U.test.carrier) := by
  obtain ⟨f, ε, hε⟩ := uniformizer_parameter a T
  let φ := (existsUnique_towerEvaluation D.w U).exists.choose
  let φplus := φ.codRestrict U.test.plus (towerEvaluation_mem_plus U)
  refine ⟨ε.map φplus.toMonoidHom, (formalPull_eval T f U).trans ?_⟩
  exact (congrArg φ hε).trans (by rw [map_mul, map_pow]; rfl)

private def rootAt (W : X M B) (z : Eˣ) : W.test.carrier :=
  T.root (translatedTest z W).toIntegralLocalTest 0

private theorem root_heq {U W : X M B} (h : U = W) :
    HEq (T.root U.toIntegralLocalTest 0) (T.root W.toIntegralLocalTest 0) := h ▸ HEq.rfl

private theorem root_one (W : X M B) : rootAt T W 1 = T.root W.toIntegralLocalTest 0 :=
  eq_of_heq (root_heq T (translatedTest_one W))

private theorem root_next (W : X M B) (z : Eˣ) :
    Divides W.test.plus (rootAt T W z ^ D.q) (rootAt T W (a.localScalar * z)) ∧
    Divides W.test.plus (rootAt T W (a.localScalar * z)) (rootAt T W z ^ D.q) := by
  obtain ⟨ε, hε⟩ := root_step a T (translatedTest z W).toIntegralLocalTest
  let δ : W.test.plusˣ := ε
  have he : rootAt T W (a.localScalar * z) =
      rootAt T W z ^ D.q * (δ.val : W.test.carrier) :=
    (eq_of_heq (root_heq T (U := translatedTest (a.localScalar * z) W)
      (W := translatedTest a.localScalar (translatedTest z W))
      (translatedTest_mul a.localScalar z W))).trans hε
  refine ⟨⟨_, δ.val.property, he⟩, ↑δ⁻¹.val, δ⁻¹.val.property, ?_⟩
  have hu : (δ.val : W.test.carrier) * (δ⁻¹.val : W.test.carrier) = 1 :=
    Units.mul_inv (δ.map W.test.plus.subtype.toMonoidHom)
  rw [he, mul_assoc, hu, mul_one]

private theorem root_iter (W : X M B) (z : Eˣ) (n : ℕ) :
    Divides W.test.plus (rootAt T W z ^ (D.q ^ n)) (rootAt T W (a.localScalar ^ n * z)) ∧
    Divides W.test.plus (rootAt T W (a.localScalar ^ n * z)) (rootAt T W z ^ (D.q ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_one, one_mul]
    exact ⟨.refl .., .refl ..⟩
  | succ n ih =>
    rw [pow_succ D.q, pow_mul, pow_succ' a.localScalar, mul_assoc]
    obtain ⟨h,k⟩ := root_next a T W (a.localScalar ^ n * z)
    exact ⟨(ih.1.pow _).trans h, k.trans (ih.2.pow _)⟩

private theorem root_ratio (W : X M B) (n : ℤ) :
    ∃ m k : ℕ, 0 < k ∧ (m : ℚ) / k = (D.q : ℚ) ^ n ∧
      Divides W.test.plus (rootAt T W (a.localScalar ^ n) ^ k) (T.root W.toIntegralLocalTest 0 ^ m) ∧
      Divides W.test.plus (T.root W.toIntegralLocalTest 0 ^ m) (rootAt T W (a.localScalar ^ n) ^ k) := by
  rcases le_total 0 n with h | h
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨D.q ^ j, 1, one_pos, by rw [Nat.cast_one, div_one, Nat.cast_pow, zpow_natCast], ?_⟩
    have hh := root_iter a T W 1 j
    rw [mul_one, root_one] at hh
    rw [pow_one, zpow_natCast]
    exact hh.symm
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h)
    rw [show n = -(j : ℤ) by omega]
    refine ⟨1, D.q ^ j, pow_pos (Nat.zero_lt_of_lt D.q_spec.1) _, ?_, ?_⟩
    · rw [Nat.cast_one, Nat.cast_pow, one_div, zpow_neg, zpow_natCast]
    · have hh := root_iter a T W (a.localScalar ^ (-(j : ℤ))) j
      rw [← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, root_one] at hh
      rw [pow_one]
      exact hh

private def Inside (W : X M B) (z : Eˣ) : Prop :=
  Divides W.test.plus (rootAt T W z) (W.toV D.w.π) ∧
  Divides W.test.plus (W.toV D.w.π) (rootAt T W z ^ (D.q * D.q))

-- Choose n with q^n < l ≤ q^(n+1). Narrowness gives r < q^(n+2).
private theorem annulus_inside (A : Annulus T B) :
    ∃ n : ℤ, Inside T A.chart (a.localScalar ^ n) := by
  have hq : (1 : ℚ) < D.q := by exact_mod_cast D.q_spec.1
  have hq' := zero_lt_one.trans hq
  obtain ⟨n, hl, hr⟩ := exists_mem_Ioc_zpow A.pos hq
  obtain ⟨m,k,hk,he,h₁,h₂⟩ := root_ratio a T A.chart n
  obtain ⟨i,_,_⟩ := (arrow_laws (Q := ⟨B, ⊥⟩) A.chart).1
  obtain ⟨hp,lo,hi⟩ := (A.represents A.chart).mpr ⟨i⟩
  have hu : IsUnit (rootAt T A.chart (a.localScalar ^ n)) :=
    (T.punctured (translatedTest (a.localScalar ^ n) A.chart).toIntegralLocalTest).isUnit
  refine ⟨n, normalize_bounds (W := A.chart.test)
    (A.chart.test.mem_plus_of_isTopologicallyNilpotent
      (T.punctured A.chart.toIntegralLocalTest).isTopologicallyNilpotent)
    hu hp A.pos A.lt lo hi hk (he.trans_le hl.le) ?_ h₁ h₂⟩
  rw [he, Nat.cast_mul, ← mul_assoc, ← zpow_add_one₀ hq'.ne', mul_comm]
  exact A.small.le.trans (mul_le_mul_of_nonneg_left hr hq'.le)

private theorem root_divides (W : X M B) (z : Eˣ) (n : ℕ) :
    Divides W.test.plus (rootAt T W z) (rootAt T W (a.localScalar ^ n * z)) := by
  have hx : rootAt T W z ∈ W.test.plus := W.test.mem_plus_of_isTopologicallyNilpotent
    (T.punctured (translatedTest z W).toIntegralLocalTest).isTopologicallyNilpotent
  have h := Divides.mono hx (Nat.one_le_pow n D.q (Nat.zero_lt_of_lt D.q_spec.1))
  rw [pow_one] at h
  exact h.trans (root_iter a T W z n).1

-- The admissible powers form an interval. This supplies every intermediate
-- arrow needed when comparing two choices of translate.
private theorem inside_prev (W : X M B) (z : Eˣ) (n : ℕ)
    (h : Inside T W z) (k : Inside T W (a.localScalar ^ (n + 1) * z)) :
    Inside T W (a.localScalar ^ n * z) := by
  rw [pow_succ', mul_assoc] at k
  have hh := root_divides a T W (a.localScalar ^ n * z) 1
  rw [pow_one] at hh
  exact ⟨hh.trans k.1, h.2.trans ((root_divides a T W z n).pow _)⟩

end Translates

section Presentation

/-- Two arrows with the same label out of a representing chart coincide. -/
theorem unique_label {C W : X M B} (hu : ∀ Z : X M B, Subsingleton (Arrow ⟨B, ⊥⟩ C Z))
    {f h : Arrow (cyclic a B) C W} (he : f.a = h.a) : f = h := by
  cases f with
  | mk b hb φ hf hp =>
    cases h with
    | mk d hd ψ hg hq =>
      change b = d at he
      subst d
      let i : Arrow (cyclic a B) C W := ⟨b,hb,φ,hf,hp⟩
      let j : Arrow (cyclic a B) C W := ⟨b,hd,ψ,hg,hq⟩
      have e : φ = ψ := congrArg LocalCompletion.Arrow.φ
        ((hu (translatedTest b W)).elim (arrowAsIdentity i) (arrowAsIdentity j))
      cases e
      rfl

private theorem of_translate {C W : X M B} {z : Eˣ} (hz : z ∈ (cyclic a B).scalars)
    (h : Nonempty (Arrow ⟨B, ⊥⟩ C (translatedTest z W))) :
    ∃ f : Arrow (cyclic a B) C W, f.a = z := by
  obtain ⟨j⟩ := h
  obtain ⟨f,hf,_⟩ := (arrow_laws (Q := cyclic a B) C).2 (includeIdentity _ j)
    (scalarArrow _ z hz W)
  have hj : j.a = 1 := j.allowed
  exact ⟨f, hf.trans (show j.a * z = z by rw [hj, one_mul])⟩

private theorem within_iff (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (W : X M B) (z : Eˣ) (hn : (1 : ℚ) < ↑(D.q * D.q)) :
    LocalChart.Factors T (translatedTest z W).toIntegralLocalTest
      (.mixed 1 (D.q * D.q : ℕ) one_pos hn) ↔ Inside T W z := by
  simp only [LocalChart.Factors, Rat.den_one, Rat.num_one, Int.toNat_one, Rat.den_natCast,
    Rat.num_natCast, Int.toNat_natCast, pow_one,
    and_iff_right (generic_uniformizer_unit (translatedTest z W) hB)]
  rfl

private theorem cyclic_comparable {G : Type*} [Group G] {b u v : G}
    (hu : u ∈ Subgroup.zpowers b) (hv : v ∈ Subgroup.zpowers b) :
    (∃ j : ℕ, b ^ j * u = v) ∨ ∃ j : ℕ, b ^ j * v = u := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  rcases le_total m n with h | h
  · exact Or.inl ⟨(n - m).toNat, by rw [← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg
      (sub_nonneg.mpr h), sub_add_cancel]⟩
  · exact Or.inr ⟨(m - n).toNat, by rw [← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg
      (sub_nonneg.mpr h), sub_add_cancel]⟩

private theorem propagate {C W : X M B}
    (hu : ∀ Z : X M B, Subsingleton (Arrow ⟨B, ⊥⟩ C Z))
    (hc : ∀ z, Inside T W z ↔ Nonempty (Arrow ⟨B, ⊥⟩ C (translatedTest z W)))
    {α : Type} (v : Arrow (cyclic a B) C W → α)
    (step : ∀ f h, h.a = a.localScalar * f.a → v f = v h)
    (f h : Arrow (cyclic a B) C W) : v f = v h := by
  have aux (f h : Arrow (cyclic a B) C W) (n : ℕ) (he : a.localScalar ^ n * f.a = h.a) :
      v f = v h := by
    induction n generalizing h with
    | zero =>
      rw [pow_zero, one_mul] at he
      exact congrArg v (unique_label a hu he)
    | succ n ih =>
      have hf := (hc _).mpr ⟨arrowAsIdentity f⟩
      have hh := (hc _).mpr ⟨arrowAsIdentity h⟩
      rw [← he] at hh
      obtain ⟨j, hj⟩ := of_translate a (W := W)
        ((cyclic a B).scalars.mul_mem (Subgroup.npow_mem_zpowers a.localScalar n) f.allowed)
        ((hc _).mp (inside_prev a T W _ n hf hh))
      exact (ih j hj.symm).trans (step j h (by rw [hj, ← he, pow_succ', mul_assoc]))
  rcases cyclic_comparable (b := a.localScalar) f.allowed h.allowed with ⟨n,hn⟩ | ⟨n,hn⟩
  · exact aux f h n hn
  · exact (aux h f n hn).symm

/-- A band reaching every annular patch and a common enclosure of the band
and its first translate. An invariant of arrows out of the band is constant
if unchanged by a single step between admissible labels. -/
structure Diagram (a : Generator D) (T : TowerParameter D.w M) (B : Base D) where
  band : X M B
  large : X M B
  left : Arrow (cyclic a B) large band
  right : Arrow (cyclic a B) large band
  one : left.a = 1
  gen : right.a = a.localScalar
  unique : ∀ Z : X M B, Subsingleton (Arrow ⟨B, ⊥⟩ large Z)
  reach : ∀ U : Patch a T B, Nonempty (Arrow (cyclic a B) band U.test)
  induction : ∀ (W : X M B) {α : Type} (v : Arrow (cyclic a B) band W → α),
    (∀ f h, h.a = a.localScalar * f.a → v f = v h) → ∀ f h, v f = v h

/-- The band with reciprocal radii in [1,q²] contains a translate of each
narrow chart. The proof uses divisibility in the plus rings throughout. -/
theorem diagram_nonempty (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    Nonempty (Diagram a T B) := by
  have hn : (1 : ℚ) < ↑(D.q * D.q) := by
    exact_mod_cast D.q_spec.1.trans_le (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt D.q_spec.1))
  obtain ⟨C, _, hr, hu⟩ := mixed_chart_exists T hB 1 (D.q * D.q : ℕ) one_pos hn
  have hc (W : X M B) (z : Eˣ) := (within_iff T hB W z hn).symm.trans (hr _)
  obtain ⟨L, _, ⟨i⟩, j, hL⟩ := enclose T hB C (translatedTest a.localScalar C)
  obtain ⟨k,hk⟩ := of_translate a (W := C) (Subgroup.mem_zpowers a.localScalar) j
  refine ⟨⟨C,L,includeIdentity _ i,k,i.allowed,hk,hL,?_,fun W _ v ↦ propagate a T hu (hc W) v⟩⟩
  intro U
  obtain ⟨A, ⟨f⟩⟩ := U.small
  obtain ⟨n,hn'⟩ := annulus_inside a T A
  obtain ⟨b,_⟩ := of_translate a (W := A.chart) (Subgroup.zpow_mem_zpowers a.localScalar n)
    ((hc _ _).mp hn')
  obtain ⟨m,_⟩ := (arrow_laws (Q := cyclic a B) C).2 b f
  exact ⟨m⟩

end Presentation

end Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonBands
