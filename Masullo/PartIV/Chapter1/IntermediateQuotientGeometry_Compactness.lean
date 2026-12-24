module

public import Masullo.PartIV.Chapter1.PerfectedDisc
public import Mathlib.Topology.QuasiSeparated
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry_Compactness_Imports

/-! Compactness and intersections of the charts in Complete IV.1.8.2, p. 398.
We strengthen the ultrafilter argument of `IntermediateQuotientGeometry_Connectedness`
to obtain a limit specializing to every other limit in the chart. -/

public section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools

open TauCeti ValuationSpectrum Filter Topology

section Limits

variable {E : Type} [CommRing E]

/-- Taking each comparison along an ultrafilter gives a limit in the valuation spectrum. -/
private theorem comparison_limit (F : Ultrafilter (Spv E)) :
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
private theorem specializes_restriction (v : Spv E) (I : Ideal E)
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

variable [TopologicalSpace E] [IsTopologicalRing E] [Huber.IsTateRing E]

-- At a continuous specialization, every nonzero denominator dominates a power
-- of a unit. The horizontal restriction therefore preserves this specialization.
private theorem restriction_specializes {v w : Spv E} (hw : w.IsContinuous) (h : v ⤳ w)
    (I : Ideal E) (hfg : ∃ J : Ideal E, J.FG ∧ I.radical = J.radical) :
    restrictToIdeal v I hfg ⤳ w := by
  refine specializes_of_forall_mem_basicOpen fun a b hab ↦ ?_
  obtain ⟨_, hne⟩ := (mem_basicOpen_iff_valuation a b w).mp hab
  obtain ⟨π, hπ⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := E)
  have ho : IsOpen {d | w.valuation d < w.valuation b} :=
    Valuation.isContinuous_def.mp ((ValuationSpectrum.isContinuous_def w).mp hw) b
  have h₀ : w.valuation 0 < w.valuation b := by rw [map_zero]; exact pos_iff_ne_zero.mpr hne
  obtain ⟨n, hn⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent (ho.mem_nhds h₀)
    hπ.isTopologicallyNilpotent
  have hp : w ∈ basicOpen (π ^ n) b :=
    (mem_basicOpen_iff_valuation _ _ _).mpr ⟨by rw [map_pow]; exact hn.le, hne⟩
  have hp' := ((mem_basicOpen_iff_valuation _ _ v).mp (h.mem_open (isOpen_basicOpen _ _) hp)).1
  have hb := v.valuation.restrictToIdeal_ne_zero_of_le I hfg
    ((hπ.isUnit.pow n).map (v.valuation.restrictToIdeal I hfg)).ne_zero hp'
  obtain ⟨hle, hne'⟩ := (mem_basicOpen_iff _ _ _).mp (h.mem_open (isOpen_basicOpen _ _) hab)
  exact (mem_basicOpen_iff _ _ _).mpr
    ⟨(vle_restrictToIdeal _ _ _ _ _).mpr (.inr ⟨hb, hle⟩), fun hz ↦
      ((vle_restrictToIdeal _ _ _ _ _).mp hz).elim hb fun hz' ↦ hne' hz'.2⟩

private theorem spa_limit (J : Subring E) (F : Ultrafilter (spa J)) :
    ∃ x : spa J, ↑F ≤ 𝓝 x ∧ ∀ y : spa J, ↑F ≤ 𝓝 y → x ⤳ y := by
  let G := F.map (Subtype.val : spa J → Spv E)
  have he : ∀ᶠ w : Spv E in G, w ∈ spa J :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun w ↦ w.property)
  obtain ⟨v, hv, hcmp⟩ := comparison_limit G
  let P := Classical.choice (Huber.IsHuberRing.nonempty_pairOfDefinition (A := E))
  let I := P.extendedIdealOfDefinition
  have hfg : ∃ K : Ideal E, K.FG ∧ I.radical = K.radical :=
    ⟨I, P.fg_extendedIdealOfDefinition, rfl⟩
  have hs := specializes_restriction v I hfg
  have hmem : restrictToIdeal v I hfg ∈ spa J := by
    refine (mem_spa_iff _ _).mpr ⟨?_, ?_⟩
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
  refine ⟨⟨_, hmem⟩, ?_, fun y hy ↦ ?_⟩
  · rw [IsInducing.subtypeVal.nhds_eq_comap, ← map_le_iff_le_comap]
    exact hv.trans hs
  · have hy' : ↑G ≤ 𝓝 y.val := (map_mono hy).trans continuous_subtypeVal.continuousAt
    apply (subtype_specializes_iff _ _).mpr
    apply restriction_specializes ((mem_spa_iff _ _).mp y.property).1
    refine specializes_of_forall_mem_basicOpen fun a b hab ↦ ?_
    have h : ∀ᶠ w : Spv E in G, w ∈ basicOpen a b := hy' ((isOpen_basicOpen _ _).mem_nhds hab)
    simp only [mem_basicOpen_iff] at h ⊢
    exact ⟨(hcmp a b).mpr (h.mono fun _ hw ↦ hw.1), fun hz ↦
      ((hcmp _ _).mp hz |>.and h).exists.elim fun _ hw ↦ hw.2.2 hw.1⟩

end Limits

section Charts

variable {B : Type} [CommRing B] {Y : Type} [TopologicalSpace Y]

/-- The adic spectrum of a uniform Tate test is quasi-compact. -/
theorem test_spa_compact (S : UniformTateTest B) : CompactSpace (spa S.plus) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds'.mpr fun F _ ↦ ?_⟩
  obtain ⟨x, hx, _⟩ := spa_limit S.plus F
  exact ⟨x, Set.mem_univ _, hx⟩

private theorem chart_limit (S : UniformTateTest B) (f : spa S.plus → Y)
    (hf : IsOpenEmbedding f) (F : Ultrafilter Y) (hF : Set.range f ∈ F) :
    ∃ x ∈ Set.range f, ↑F ≤ 𝓝 x ∧ ∀ y ∈ Set.range f, ↑F ≤ 𝓝 y → x ⤳ y := by
  obtain ⟨x, hx, hspec⟩ := spa_limit S.plus (F.comap hf.injective hF)
  have hx' : Filter.map f (Filter.comap f F) ≤ 𝓝 (f x) :=
    (map_mono hx).trans hf.continuous.continuousAt
  rw [map_comap_of_mem hF] at hx'
  refine ⟨f x, Set.mem_range_self _, hx', ?_⟩
  rintro _ ⟨y, rfl⟩ hy
  apply Specializes.map _ hf.continuous
  apply hspec y
  rw [Ultrafilter.coe_comap, hf.isInducing.nhds_eq_comap]
  exact comap_mono hy

/-- Open adic charts with quasi-compact pairwise overlaps give a quasi-separated space.
An ultrafilter converging in two charts has a limit in their overlap. Thus the most
general limit in either chart lies in both, and specializes to the limits in both. -/
theorem quasiSeparated_of_test_cover {ι : Type*} (S : ι → UniformTateTest B)
    (f : ∀ i, spa (S i).plus → Y) (hf : ∀ i, IsOpenEmbedding (f i))
    (hc : ∀ y, ∃ i, y ∈ Set.range (f i))
    (hinter : ∀ i j, IsCompact (Set.range (f i) ∩ Set.range (f j))) :
    QuasiSeparatedSpace Y := by
  constructor
  intro U V hU hUc hV hVc
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun F hF ↦ ?_
  obtain ⟨u, hu, hFu⟩ := hUc.ultrafilter_le_nhds' F (mem_of_superset hF Set.inter_subset_left)
  obtain ⟨v, hv, hFv⟩ := hVc.ultrafilter_le_nhds' F (mem_of_superset hF Set.inter_subset_right)
  obtain ⟨i, hi⟩ := hc u
  obtain ⟨j, hj⟩ := hc v
  have hFi : Set.range (f i) ∈ F := hFu ((hf i).isOpen_range.mem_nhds hi)
  have hFj : Set.range (f j) ∈ F := hFv ((hf j).isOpen_range.mem_nhds hj)
  obtain ⟨w, hw, hFw⟩ := (hinter i j).ultrafilter_le_nhds' F (inter_mem hFi hFj)
  obtain ⟨x, _, hx, hxs⟩ := chart_limit (S i) (f i) (hf i) F hFi
  obtain ⟨y, _, hy, hys⟩ := chart_limit (S j) (f j) (hf j) F hFj
  have hyi := (hys w hw.2 hFw).mem_open (hf i).isOpen_range hw.1
  exact ⟨x, ⟨(hxs u hi hFu).mem_open hU hu,
    (hxs y hyi hy).mem_open hV ((hys v hj hFv).mem_open hV hv)⟩, hx⟩

end Charts

section Bounds

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : ℕ}

/-- A two-sided power orbit meets the band `s ≤ t`, `t^q ≤ s`. Use the predecessor
of the first index at which the value is at most `s`. -/
theorem power_orbit_band (hq : 1 < q) {s : Γ} (hs : 0 < s) (hs' : s < 1)
    (f : ℤ → Γ) (hf : ∀ n, 0 < f n ∧ f n < 1)
    (hstep : ∀ n, f (n + 1) = f n ^ q)
    (hlo : ∃ m : ℕ, s ^ m < f 0) (hhi : ∃ m : ℕ, f 0 ^ m < s) :
    ∃ n : ℤ, s ≤ f n ∧ f n ^ q ≤ s := by
  have iter (n : ℤ) (m : ℕ) : f (n + m) = f n ^ (q ^ m) := by
    induction m with
    | zero => rw [Nat.cast_zero, add_zero, pow_zero, pow_one]
    | succ m ih => rw [Nat.cast_succ, ← add_assoc, hstep, ih, ← pow_mul, pow_succ]
  have hanti : Antitone f := by
    apply antitone_int_of_succ_le
    intro n
    rw [hstep]
    simpa only [pow_one] using (pow_right_strictAnti₀ (hf n).1 (hf n).2).antitone hq.le
  obtain ⟨i, hi⟩ := hhi
  have hupper : f i ≤ s := by
    rw [← zero_add (i : ℤ), iter]
    exact ((pow_right_strictAnti₀ (hf 0).1 (hf 0).2) (Nat.lt_pow_self hq)).le.trans hi.le
  obtain ⟨j, hj⟩ := hlo
  have hlower : s < f (-(j : ℤ)) := by
    have h := ((pow_right_strictAnti₀ hs hs') (Nat.lt_pow_self (n := j) hq)).trans hj
    rw [← neg_add_cancel (j : ℤ), iter] at h
    exact (pow_lt_pow_iff_left₀ hs.le (hf _).1.le
      (pow_ne_zero _ (Nat.zero_lt_of_lt hq).ne')).mp h
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd
    ⟨-(j : ℤ), fun k hk ↦ le_of_not_gt fun h ↦ hlower.not_ge ((hanti h.le).trans hk)⟩
    ⟨i, hupper⟩
  refine ⟨n - 1, le_of_not_gt fun h ↦ (show n - 1 < n by omega).not_ge (hmin _ h.le), ?_⟩
  rwa [← hstep, sub_add_cancel]

/-- A nonnegative translate from an annulus of upper bound `r` into one of lower
bound `l` has exponent strictly below the indicated cross product. -/
theorem overlap_exponent_lt (hq : 1 < q) {l r : ℚ} (hl : 0 < l)
    {t π : Γ} (ht₀ : 0 < t) (ht : t < 1) {j : ℕ}
    (h₁ : π ^ l.den ≤ (t ^ q ^ j) ^ l.num.toNat)
    (h₂ : t ^ r.num.toNat ≤ π ^ r.den) : j < r.num.toNat * l.den := by
  have h₁' := pow_le_pow_left₀ zero_le h₁ r.den
  have h₂' := pow_le_pow_left₀ zero_le h₂ l.den
  rw [← pow_mul, ← pow_mul, ← pow_mul] at h₁'
  rw [← pow_mul, ← pow_mul, mul_comm r.den l.den] at h₂'
  have hb := (pow_le_pow_iff_right_of_lt_one₀ ht₀ ht).mp (h₂'.trans h₁')
  have hn : 0 < l.num.toNat := by have := Rat.num_pos.mpr hl; omega
  exact (Nat.lt_pow_self hq).trans_le
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hn r.den_pos)).trans hb)

end Bounds

end Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools
