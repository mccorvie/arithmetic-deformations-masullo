/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField_Unramified_Imports

/-!
The completed unramified extension inside the completion of a given algebraic closure.
The valuation and residue calculations adapt Tau Ceti's
`Topology.Algebra.ValuativeRel.{AdicTopology,Completion}` and
`NumberTheory.LocalField.Unramified.{DiscreteValuation,ResidueField,Frobenius}`
to this ambient closure and the two simultaneous Galois actions.
-/

noncomputable section
namespace Masullo.ADIII.UnramifiedComparison
open TauCeti Filter Topology ValuativeRel IsLocalRing UniformSpace IntermediateField
open scoped Polynomial

section
variable {K : Type*} [Field K] [ValuativeRel K] [IsDiscreteValuationRing 𝒪[K]]

/-- For a uniformizer `π`, an element of `𝒪[K]` lies in `𝓂[K] ^ n` exactly when its valuation is
at most that of `π ^ n`. -/
private theorem mem_maximalIdeal_pow_iff_valuation_le {π : 𝒪[K]} (hπ : Irreducible π) (n : ℕ)
    (x : 𝒪[K]) : x ∈ 𝓂[K] ^ n ↔ valuation K (x : K) ≤ valuation K (π : K) ^ n :=
  Set.ext_iff.mp (hπ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) n) x

/-- The valuations of the powers of a uniformizer `π` of `K` eventually drop below any nonzero
value of the valuation. -/
private theorem exists_valuation_pow_lt {π : 𝒪[K]} (hπ : Irreducible π)
    (γ : (ValueGroupWithZero K)ˣ) : ∃ n : ℕ, valuation K (π : K) ^ n < γ := by
  have hπ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero K)
  rw [← hc]
  by_cases hcO : valuation K c ≤ 1
  · -- An integral `c ≠ 0` is `u π ^ m` for a unit `u` of `𝒪[K]`, so `v(π ^ (m + 1)) < v(c)`.
    have hc0 : (⟨c, hcO⟩ : 𝒪[K]) ≠ 0 := by
      rintro h
      have : c = 0 := congrArg Subtype.val h
      exact γ.ne_zero (by simpa [this] using hc.symm)
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hπ
    have hu1 : valuation K ((u : 𝒪[K]) : K) = 1 :=
      (Valuation.integer.integers (valuation K)).valuation_unit u
    have hcu : valuation K c = valuation K (π : K) ^ m := by
      have := congrArg (fun x : 𝒪[K] ↦ valuation K (x : K)) hu
      simpa [hu1] using this
    refine ⟨m + 1, ?_⟩
    rw [hcu, pow_succ]
    exact mul_lt_of_lt_one_right
      (pow_pos (pos_iff_ne_zero.mpr (by simpa using hπ.ne_zero)) m) hπ1
  · -- A non-integral `c` has `v(π) < 1 < v(c)`.
    exact ⟨1, (pow_one (valuation K (π : K))).symm ▸ hπ1.trans (not_le.mp hcO)⟩

variable (K) [TopologicalSpace K] [IsValuativeTopology K]

/-- The topology on `𝒪[K]` is `𝓂[K]`-adic. The powers `𝓂[K] ^ n` are open, and
every neighbourhood of `0` in `𝒪[K]` contains one of them. -/
private theorem isAdic_maximalIdeal : IsAdic 𝓂[K] := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπ0 : valuation K (π : K) ≠ 0 := by simpa using hπ.ne_zero
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · -- `𝓂[K] ^ n` contains the preimage of the open ball of radius `v(π) ^ n`.
    refine (𝓂[K] ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
    have hball : {x : K | valuation K x < valuation K (π : K) ^ n} ∈ 𝓝 (0 : K) :=
      (IsValuativeTopology.hasBasis_nhds_zero K).mem_of_mem (i := Units.mk0 _ hπ0 ^ n) trivial
    refine mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds hball)
      fun x hx ↦ ?_
    exact (mem_maximalIdeal_pow_iff_valuation_le hπ n x).mpr (le_of_lt hx)
  · -- `s` contains the trace of a ball of some radius `γ`, and `v(π) ^ n < γ` for large `n`.
    obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ _ _).mp hs
    obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mp ht
    obtain ⟨n, hn⟩ := exists_valuation_pow_lt hπ γ
    exact ⟨n, fun x hx ↦ hts <| hγ <|
      ((mem_maximalIdeal_pow_iff_valuation_le hπ n x).mp hx).trans_lt hn⟩

private theorem isAdicComplete_maximalIdeal (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [IsValuativeTopology K] [CompleteSpace K]
    [IsDiscreteValuationRing 𝒪[K]] :
    IsAdicComplete 𝓂[K] 𝒪[K] :=
  (isAdicComplete_iff 𝓂[K] 𝒪[K]).2 ⟨inferInstance, (isAdic_maximalIdeal K).isPrecomplete_iff.2
    (Valuation.isClosed_integer.completeSpace_coe)⟩

end

section
variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
  [IsValuativeTopology K] [IsUniformAddGroup K]

/-- Every value in the completion is attained on the original field. -/
private theorem exists_coe_veq (x : Completion K) : ∃ r : K, (r : Completion K) =ᵥ x := by
  obtain ⟨r, hr⟩ := (valuation K).exists_extension_eq_map x
  refine ⟨r, ((valuation K).extension.veq_iff_eq).2 ?_⟩
  simpa using hr.symm

/-- The valuation ring `𝒪[K]` has dense image inside the valuation ring `𝒪[Completion K]`. -/
private theorem denseRange_algebraMap_integer :
    DenseRange (algebraMap 𝒪[K] 𝒪[Completion K]) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_induced] at hU
  obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
  obtain ⟨r, hrV, hrv⟩ := (valuation K).exists_coe_mem_extension_eq hV
  have hx1 : (x : Completion K) ≤ᵥ 1 := by
    simpa using (valuation (Completion K)).vle_iff_le.2 x.property
  have hr1 : valuation K r ≤ 1 := by
    rw [← hrv]
    simpa using ((valuation K).extension).vle_iff_le.1 hx1
  refine ⟨algebraMap 𝒪[K] 𝒪[Completion K] ⟨r, hr1⟩, hVU ?_, ⟨r, hr1⟩, rfl⟩
  simpa [Valuation.HasExtension.val_algebraMap, Completion.algebraMap_def] using hrV

/-- The canonical algebra map from the residue field of `K` to the residue field of `Completion K`
is bijective. -/
private theorem algebraMap_residueField_bijective :
    Function.Bijective (algebraMap 𝓀[K] 𝓀[Completion K]) := by
  refine ⟨(algebraMap 𝓀[K] 𝓀[Completion K]).injective, fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective z
  have hball : {u : Completion K | valuation (Completion K) u < 1} ∈ 𝓝 (0 : Completion K) := by
    simpa using (IsValuativeTopology.hasBasis_nhds_zero (Completion K)).mem_of_mem (i := 1) trivial
  have hU : {y : 𝒪[Completion K] | valuation (Completion K) ((y : Completion K) - x) < 1} ∈ 𝓝 x :=
    (continuous_subtypeVal.sub continuous_const).continuousAt.preimage_mem_nhds
      ((sub_self (x : Completion K)).symm ▸ hball)
  obtain ⟨_, hmem, r₀, rfl⟩ := mem_closure_iff_nhds.1 (denseRange_algebraMap_integer x) _ hU
  refine ⟨residue 𝒪[K] r₀, ?_⟩
  rw [ValuativeExtension.residueField_algebraMap_residue, ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff]
  exact (valuation (Completion K)).mem_maximalIdeal_iff.2 hmem

/-- A continuous map `g : Completion K → Completion K` satisfying `g x = 0 ↔ x = 0` that extends a
valuation-preserving map `f : K → K` preserves the canonical valuation of `Completion K`. -/
private theorem valuation_eq_of_continuous {g : Completion K → Completion K} (hg : Continuous g)
    (hg0 : ∀ x, g x = 0 ↔ x = 0) {f : K → K} (hcoe : ∀ r : K, g r = (f r : Completion K))
    (hval : ∀ r : K, valuation K (f r) = valuation K r) (x : Completion K) :
    valuation (Completion K) (g x) = valuation (Completion K) x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [(hg0 0).2 rfl]
  obtain ⟨r, hr, hvr⟩ := (valuation K).exists_coe_mem_extension_eq
    (hg.continuousAt.preimage_mem_nhds ((valuation K).extension_locally_const ((hg0 x).not.2 hx0)))
  refine ((valuation (Completion K)).veq_iff_eq).1 (((valuation K).extension).veq_iff_eq.2 ?_)
  have hr' : (valuation K).extension (g (r : Completion K)) = (valuation K).extension (g x) := hr
  rw [← hr', hcoe, Valuation.extension_apply_coe, hval, hvr]

end

section

variable {E Ω : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsAlgClosed Ω]

local notation "U" => maximalUnramifiedExtension E Ω

variable [ValuativeRel (maximalUnramifiedExtension E Ω)]
  [ValuativeExtension E (maximalUnramifiedExtension E Ω)]

/-- The maximal unramified extension has no values beyond those of the base field. -/
private theorem exists_algebraMap_veq (x : U) :
    ∃ r : E, algebraMap E U r =ᵥ x := by
  obtain ⟨f, _, hxf⟩ := mem_maximalUnramifiedExtension_iff.mp x.property
  let L := unramifiedExtension E Ω f
  let := finiteIntermediateFieldValuativeRel E Ω L
  let := finiteIntermediateFieldTopology E Ω L
  have := finiteIntermediateField_isNonarchimedeanLocalField E Ω L
  have := finiteIntermediateField_valuativeExtension E Ω L
  have : IsUnramified E L := isUnramified_unramifiedExtension
  let y : L := ⟨x, hxf⟩
  obtain ⟨r, hv⟩ := exists_algebraMap_veq_of_isUnramified (K := E) y
  let j : L →ₐ[E] U :=
    inclusion (unramifiedExtension_le_maximalUnramifiedExtension E Ω f)
  let := j.toAlgebra
  have := j.valuativeExtension
  -- The structure map for `j.toAlgebra` is `j` itself.
  have h : j (algebraMap E L r) =ᵥ j y :=
    (ValuativeExtension.veq_iff_veq (A := L) (B := U)).mpr hv
  have hjy : j y = x := Subtype.ext (IntermediateField.coe_inclusion _ _)
  rw [j.commutes, hjy] at h
  exact ⟨r, h⟩

/-- **The residue field of `E^{ur}` is algebraically closed.** Every monic polynomial over
`𝓀[E^{ur}]` lifts to some finite unramified level `E_N` and splits in a finite unramified level
`E_M` above `E_N`. -/
private theorem residue_closed : IsAlgClosed 𝓀[U] := by
  refine IsAlgClosed.of_exists_root _ fun p hp_mon hp_irr ↦ ?_
  choose c hc using fun i : ℕ ↦ IsLocalRing.residue_surjective (p.coeff i)
  choose f hf0 hcf using fun i : ℕ ↦
    mem_maximalUnramifiedExtension_iff.1 (c i : U).property
  let N : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), f i
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hf0 i
  let L := unramifiedExtension E Ω N
  let := finiteIntermediateFieldValuativeRel E Ω L
  let := finiteIntermediateFieldTopology E Ω L
  have := finiteIntermediateField_isNonarchimedeanLocalField E Ω L
  have := finiteIntermediateField_valuativeExtension E Ω L
  have : IsUnramified E L := isUnramified_unramifiedExtension
  let jL : L →ₐ[E] U :=
    inclusion (unramifiedExtension_le_maximalUnramifiedExtension E Ω N)
  let := jL.toAlgebra
  have := jL.valuativeExtension
  have hlifts : p ∈ Polynomial.lifts (algebraMap 𝓀[L] 𝓀[U]) := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun i ↦ ?_
    by_cases hi : p.natDegree < i
    · exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hi]⟩
    · have hdvd : f i ∣ N := Finset.dvd_prod_of_mem f (Finset.mem_range_succ_iff.2 (not_lt.1 hi))
      let y : L := ⟨((c i : U) : Ω),
        unramifiedExtension_le_of_dvd hN0 hdvd (hcf i)⟩
      have hy_eq : algebraMap L U y = (c i : U) :=
        Subtype.ext (IntermediateField.coe_inclusion _ _)
      have hy1 : valuation L y ≤ 1 :=
        (ValuativeExtension.valuation_algebraMap_le_one_iff y).1 (by rw [hy_eq]; exact
            (c i).property)
      have hy₀ : algebraMap 𝒪[L] 𝒪[U] ⟨y, hy1⟩ = c i := Subtype.ext hy_eq
      exact ⟨IsLocalRing.residue 𝒪[L] ⟨y, hy1⟩,
        by rw [ValuativeExtension.residueField_algebraMap_residue, hy₀, hc]⟩
  obtain ⟨q₀, hq₀_map, hq₀_deg, _⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hp_mon
  obtain ⟨r, hr_irr, hr_dvd⟩ :=
    Polynomial.exists_irreducible_of_natDegree_pos (hq₀_deg ▸ hp_irr.natDegree_pos)
  have hr_X : r ∣ Polynomial.X ^ Nat.card 𝓀[L] ^ r.natDegree - Polynomial.X :=
    hr_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
  let M : ℕ := N * r.natDegree
  have hM0 : M ≠ 0 := mul_ne_zero hN0 hr_irr.natDegree_pos.ne'
  let LM := unramifiedExtension E Ω M
  let := finiteIntermediateFieldValuativeRel E Ω LM
  let := finiteIntermediateFieldTopology E Ω LM
  have := finiteIntermediateField_isNonarchimedeanLocalField E Ω LM
  have := finiteIntermediateField_valuativeExtension E Ω LM
  have : IsUnramified E LM := isUnramified_unramifiedExtension
  have hcard : Nat.card 𝓀[LM] = Nat.card 𝓀[L] ^ r.natDegree := by
    rw [natCard_residueField E LM, IsUnramified.inertiaDegree_eq_finrank,
      finrank_unramifiedExtension hM0, natCard_residueField E L,
      IsUnramified.inertiaDegree_eq_finrank, finrank_unramifiedExtension hN0, pow_mul]
  let _ : Fintype 𝓀[LM] := Fintype.ofFinite 𝓀[LM]
  have hsplit_ur : (Polynomial.X ^ Nat.card 𝓀[L] ^ r.natDegree - Polynomial.X :
      𝓀[U][X]).Splits := by
    let jM : LM →ₐ[E] U :=
      inclusion (unramifiedExtension_le_maximalUnramifiedExtension E Ω M)
    let := jM.toAlgebra
    have := jM.valuativeExtension
    have : Polynomial.IsSplittingField 𝓀[LM] 𝓀[LM]
        (Polynomial.X ^ Fintype.card 𝓀[LM] - Polynomial.X) :=
      FiniteField.isSplittingField_sub 𝓀[LM] 𝓀[LM]
    have hs := Polynomial.IsSplittingField.splits 𝓀[LM]
      (Polynomial.X ^ Fintype.card 𝓀[LM] - Polynomial.X : 𝓀[LM][X])
    rw [Algebra.algebraMap_self, Polynomial.map_id, Fintype.card_eq_nat_card] at hs
    rw [← hcard]
    simpa using hs.map (algebraMap 𝓀[LM] 𝓀[U])
  have hr_split : (r.map (algebraMap 𝓀[L] 𝓀[U])).Splits :=
    hsplit_ur.of_dvd
      (Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hr_irr.natDegree_pos.ne' Finite.one_lt_card))
      (by simpa using Polynomial.map_dvd (algebraMap 𝓀[L] 𝓀[U]) hr_X)
  have hr_deg : (r.map (algebraMap 𝓀[L] 𝓀[U])).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap 𝓀[L] 𝓀[U]).injective]
    exact (Polynomial.degree_pos_of_irreducible hr_irr).ne'
  obtain ⟨z, hz⟩ := hr_split.exists_eval_eq_zero hr_deg
  exact ⟨z, Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
    (hq₀_map ▸ Polynomial.map_dvd (algebraMap 𝓀[L] 𝓀[U]) hr_dvd) hz⟩

/-- **Congruence of Frobenius on `𝒪[E^{ur}]`.** For every integer `x` of `E^{ur}`,
`σ(x) ≡ x^q` modulo the maximal ideal. -/
private theorem unramifiedFrobenius_congr {x : U} (hx : x ∈ 𝒪[U]) :
    valuation U (maximalUnramifiedFrobenius E Ω x - x ^ Nat.card 𝓀[E]) < 1 := by
  obtain ⟨f, _, hxf⟩ := mem_maximalUnramifiedExtension_iff.1 x.property
  let L := unramifiedExtension E Ω f
  let := finiteIntermediateFieldValuativeRel E Ω L
  let := finiteIntermediateFieldTopology E Ω L
  have := finiteIntermediateField_isNonarchimedeanLocalField E Ω L
  have := finiteIntermediateField_valuativeExtension E Ω L
  have : IsUnramified E L := isUnramified_unramifiedExtension
  let j : L →ₐ[E] U :=
    inclusion (unramifiedExtension_le_maximalUnramifiedExtension E Ω f)
  let := j.toAlgebra
  have := j.valuativeExtension
  let xL : L := ⟨x.val, hxf⟩
  have hxL_eq : algebraMap L U xL = x :=
    Subtype.ext (IntermediateField.coe_inclusion _ _)
  have hxL1 : valuation L xL ≤ 1 :=
    (ValuativeExtension.valuation_algebraMap_le_one_iff xL).1 (by rw [hxL_eq]; exact hx)
  have hsub_eq : maximalUnramifiedFrobenius E Ω x - x ^ Nat.card 𝓀[E] =
      algebraMap L U
        (frobeniusAlgEquiv (K := E) (L := L) xL - xL ^ Nat.card 𝓀[E]) := by
    refine Subtype.ext ?_
    have hcoe := coe_maximalUnramifiedFrobenius_apply_of_mem (K := E)
      (Ω := Ω) (f := f) hxf
    have hx_pair : (⟨x.val, unramifiedExtension_le_maximalUnramifiedExtension E
        Ω f hxf⟩ : U) = x := Subtype.ext rfl
    rw [hx_pair] at hcoe
    have hmap : ((algebraMap L U
        (frobeniusAlgEquiv (K := E) (L := L) xL - xL ^ Nat.card 𝓀[E]) : U) :
        Ω) =
        ((frobeniusAlgEquiv (K := E) (L := L) xL - xL ^ Nat.card 𝓀[E] : L) :
          Ω) :=
      IntermediateField.coe_inclusion _ _
    rw [hmap]
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, hcoe, xL]
  rw [hsub_eq, ValuativeExtension.valuation_algebraMap_lt_one_iff]
  exact valuation_frobeniusAlgEquiv_sub_pow (K := E) (L := L) ⟨xL, hxL1⟩

end

section
variable {E M A : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  [Field M] [ValuativeRel M] [Algebra E M] [ValuativeExtension E M] [Algebra.IsAlgebraic E M]
  [UniformSpace M] [IsUniformAddGroup M] [IsValuativeTopology M]
  [UniformContinuousConstSMul E M]

/-- The continuous extension of the coefficient automorphism, restricted to integers. -/
private theorem extendFrobenius (φ : Gal(M/E))
    (hf : ∀ z ∈ 𝒪[M], valuation M (φ z - z ^ Nat.card 𝓀[E]) < 1) :
    ∃ σ : 𝒪[Completion M] ≃+* 𝒪[Completion M],
      (∀ z, residue _ (σ z) = residue _ z ^ Nat.card 𝓀[E]) ∧
      ∀ n : ℕ, ∃ Φ : Completion M →+* Completion M, Continuous Φ ∧
        (∀ x : M, Φ x = ((φ ^ n) x : Completion M)) ∧
        ∀ z : 𝒪[Completion M], ((σ ^ n) z : Completion M) = Φ z := by
  have := ValuativeExtension.trans E M (Completion M)
  let g := Completion.mapAlgEquiv φ φ.continuous_of_valuativeExtension
    φ.symm.continuous_of_valuativeExtension
  have hg : Continuous g := Completion.continuous_mapAlgEquiv _ _ _
  have hcoe (x : M) : g x = (φ x : Completion M) := Completion.mapAlgEquiv_coe _ _ _ _
  have hi (x : Completion M) : g x ∈ 𝒪[Completion M] ↔ x ∈ 𝒪[Completion M] := by
    rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff,
      valuation_eq_of_continuous hg (fun _ ↦ map_eq_zero _) hcoe (fun r ↦ φ.valuation_eq r)]
  let σ := (g.integerAlgEquivOfMemInteger hi).toRingEquiv
  refine ⟨σ, ?_, fun n ↦ ⟨(g ^ n).toAlgHom.toRingHom, ?_, ?_, ?_⟩⟩
  · intro z
    obtain ⟨r, hr⟩ := (algebraMap_residueField_bijective (K := M)).2 (residue _ z)
    obtain ⟨y, rfl⟩ := residue_surjective r
    rw [ValuativeExtension.residueField_algebraMap_residue] at hr
    have : IsLocalHom σ.toRingHom := .of_surjective _ σ.surjective
    have he := congrArg (ResidueField.map σ.toRingHom) hr
    rw [ResidueField.map_residue, ResidueField.map_residue] at he
    change residue _ (σ (algebraMap 𝒪[M] 𝒪[Completion M] y)) = residue _ (σ z) at he
    rw [← hr, ← he]
    have h : σ (algebraMap 𝒪[M] 𝒪[Completion M] y) =
        algebraMap 𝒪[M] 𝒪[Completion M] (φ.integerAlgEquivOfMemInteger
          (fun x ↦ by simp only [Valuation.mem_integer_iff, φ.valuation_eq]) y) := by
      apply Subtype.ext
      simp only [σ, AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_integerAlgEquivOfMemInteger_apply,
        Valuation.HasExtension.val_algebraMap, Completion.algebraMap_def,
        Algebra.algebraMap_self_apply, hcoe]
    rw [h, ← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub, ← map_sub,
      ← ValuativeExtension.residueField_algebraMap_residue]
    refine (map_eq_zero _).mpr ((residue_eq_zero_iff _).mpr
      ((valuation M).mem_maximalIdeal_iff.mpr ?_))
    rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow,
      AlgEquiv.coe_integerAlgEquivOfMemInteger_apply]
    exact hf y y.property
  · change Continuous ⇑(g ^ n)
    induction n with
    | zero => exact continuous_id
    | succ n ih => rw [pow_succ']; exact hg.comp ih
  · intro x
    change (g ^ n) x = _
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ih, hcoe, AlgEquiv.mul_apply]
  · intro z
    change ((σ ^ n) z : Completion M) = (g ^ n) z
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih]
      exact g.coe_integerAlgEquivOfMemInteger_apply hi _

variable [Field A] [ValuativeRel A] [Algebra E A] [ValuativeExtension E A] [Algebra.IsAlgebraic E A]
  [UniformSpace A] [IsUniformAddGroup A] [IsValuativeTopology A]

private theorem cont (j : M →ₐ[E] A) : Continuous j.toRingHom := j.continuous_of_valuativeExtension

/-- Compatible automorphisms of the two algebraic extensions induce
compatible maps on their completions by density. -/
private theorem extendAction (j : M →ₐ[E] A) (φ : Gal(M/E)) (ρ : Gal(A/E))
    (Φ : Completion M →+* Completion M) (hΦ : Continuous Φ)
    (hcoe : ∀ x : M, Φ x = (φ x : Completion M))
    (hρ : ∀ x, ρ (j x) = j (φ x)) :
    let J := Completion.mapRingHom j.toRingHom j.continuous_of_valuativeExtension
    ∃ g : Completion A →+* Completion A, (∀ x : A, g x = (ρ x : Completion A)) ∧
      ∀ x, g (J x) = J (Φ x) := by
  intro J
  let g := Completion.mapRingHom ρ.toAlgHom.toRingHom ρ.continuous_of_valuativeExtension
  have hc (x : A) : g x = (ρ x : Completion A) := Completion.mapRingHom_coe _ _
  have hj (x : M) : J x = (j x : Completion A) := Completion.mapRingHom_coe _ _
  have hg : Continuous g := Completion.continuous_map
  have hJ : Continuous J := Completion.continuous_map
  refine ⟨g, hc, congrFun (Completion.ext (hg.comp hJ) (hJ.comp hΦ) fun x ↦ ?_)⟩
  rw [hj, hc, hcoe, hj, hρ]

end

section
universe u
variable {E L : Type*} {Ω : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsAlgClosed Ω]
  [Field L] [ValuativeRel L] [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L]

local notation "U" => maximalUnramifiedExtension E Ω

private theorem integer_irreducible [ValuativeRel (maximalUnramifiedExtension E Ω)]
    [ValuativeExtension E (maximalUnramifiedExtension E Ω)]
    (i : L →ₐ[E] U) {π : 𝒪[L]} (hp : Irreducible π) :
    Irreducible (i.integerRingHom π) := by
  let := i.toAlgebra
  have := i.valuativeExtension
  have hs : Function.Surjective (ValuativeExtension.mapValueGroupWithZero L U) := by
    apply ValuativeExtension.mapValueGroupWithZero_surjective_of_forall_exists_veq
    intro x
    obtain ⟨e, he⟩ := exists_algebraMap_veq x
    exact ⟨algebraMap E L e, (i.commutes e).symm ▸ he⟩
  have hi : i.integerRingHom π = algebraMap 𝒪[L] 𝒪[U] π := by
    apply Subtype.ext
    rw [AlgHom.coe_integerRingHom_apply, Valuation.HasExtension.val_algebraMap]
    rfl
  rw [hi]
  exact hp.algebraMap_integer_of_surjective_mapValueGroupWithZero hs

private theorem build_extension
    [ValuativeRel (maximalUnramifiedExtension E Ω)] [ValuativeExtension E (maximalUnramifiedExtension E Ω)]
    [UniformSpace (maximalUnramifiedExtension E Ω)] [IsUniformAddGroup (maximalUnramifiedExtension E Ω)]
    [IsValuativeTopology (maximalUnramifiedExtension E Ω)]
    [UniformContinuousConstSMul E (maximalUnramifiedExtension E Ω)]
    [ValuativeRel Ω] [ValuativeExtension E Ω] [UniformSpace Ω] [IsUniformAddGroup Ω] [IsValuativeTopology Ω]
    (i : L →ₐ[E] U) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
      (_ : IsAdicComplete (maximalIdeal S) S) (_ : IsAlgClosed (ResidueField S))
      (C : Type u) (_ : Field C) (k : Ω →+* C) (j : S →+* C) (a : 𝒪[L] →+* S) (σ : S ≃+* S),
      Function.Injective j ∧
      (∀ x, j (a x) = k (i x)) ∧ (∀ π, Irreducible π → Irreducible (a π)) ∧
      (∀ z, residue S (σ z) = residue S z ^ Nat.card 𝓀[E]) ∧
      ∀ (ρ : Gal(Ω/E)) (n : ℕ),
        (∀ x : U, ρ x = ((maximalUnramifiedFrobenius E Ω ^ n) x : Ω)) →
        ∃ g : C →+* C, (∀ x, g (k x) = k (ρ x)) ∧ ∀ z, g (j z) = j ((σ ^ n) z) := by
  have hs : Function.Surjective (ValuativeExtension.mapValueGroupWithZero U (Completion U)) := by
    apply ValuativeExtension.mapValueGroupWithZero_surjective_of_forall_exists_veq
    simpa only [Completion.algebraMap_def, Algebra.algebraMap_self_apply] using
      exists_coe_veq (K := U)
  have hU := ValuativeExtension.isDiscreteValuationRing_of_surjective_mapValueGroupWithZero
    (ValuativeExtension.mapValueGroupWithZero_surjective_of_forall_exists_veq
      (exists_algebraMap_veq (E := E) (Ω := Ω)))
  have hd := ValuativeExtension.isDiscreteValuationRing_of_surjective_mapValueGroupWithZero hs
  have := residue_closed (E := E) (Ω := Ω)
  have hc := IsAlgClosed.of_ringEquiv 𝓀[U] 𝓀[Completion U]
    (RingEquiv.ofBijective _ algebraMap_residueField_bijective)
  let φ := maximalUnramifiedFrobenius E Ω
  obtain ⟨σ, hf, hσ⟩ := extendFrobenius φ (fun _ hx ↦ unramifiedFrobenius_congr hx)
  let l := (U).val
  let J := Completion.mapRingHom l.toRingHom (cont l)
  refine ⟨𝒪[Completion U], _, _, hd, isAdicComplete_maximalIdeal _, hc, Completion Ω, _,
    Completion.coeRingHom, J.comp (algebraMap _ (Completion U)),
    (algebraMap 𝒪[U] 𝒪[Completion U]).comp i.integerRingHom.toRingHom, σ,
    J.injective.comp (show Function.Injective (algebraMap 𝒪[Completion U] (Completion U))
      from Subtype.val_injective), ?_, ?_, hf, ?_⟩
  · intro x
    change J ((algebraMap 𝒪[U] 𝒪[Completion U] (i.integerRingHom x) : 𝒪[Completion U]) :
      Completion U) = _
    rw [Valuation.HasExtension.val_algebraMap, AlgHom.coe_integerRingHom_apply,
      Completion.algebraMap_def, Algebra.algebraMap_self_apply]
    exact Completion.mapRingHom_coe _ _
  · intro π hp
    exact (integer_irreducible i hp).algebraMap_integer_of_surjective_mapValueGroupWithZero hs
  · intro ρ n h
    obtain ⟨Φ, hΦ, hcoe, hΦ'⟩ := hσ n
    obtain ⟨g, hg, hg'⟩ := extendAction l (φ ^ n) ρ Φ hΦ hcoe h
    refine ⟨g, hg, fun z ↦ ?_⟩
    change g (J (z : Completion U)) = J ((σ ^ n) z : Completion U)
    rw [hΦ', hg']

/-- An integral coefficient ring for the comparison, with its embeddings into a common
field and the action of every lift of a nonnegative power of arithmetic Frobenius. -/
public theorem exists_extension (i : L →ₐ[E] U) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
      (_ : IsAdicComplete (maximalIdeal S) S) (_ : IsAlgClosed (ResidueField S))
      (C : Type u) (_ : Field C) (k : Ω →+* C) (j : S →+* C) (a : 𝒪[L] →+* S) (σ : S ≃+* S),
      Function.Injective j ∧
      (∀ x, j (a x) = k (i x)) ∧ (∀ π, Irreducible π → Irreducible (a π)) ∧
      (∀ z, residue S (σ z) = residue S z ^ Nat.card 𝓀[E]) ∧
      ∀ (ρ : Gal(Ω/E)) (n : ℕ),
        (∀ x : U, ρ x = ((maximalUnramifiedFrobenius E Ω ^ n) x : Ω)) →
        ∃ g : C →+* C, (∀ x, g (k x) = k (ρ x)) ∧ ∀ z, g (j z) = j ((σ ^ n) z) := by
  let := algebraicExtensionNormedField E U
  let := algebraicExtensionValuativeRel E U
  have := algebraicExtension_valuativeExtension E U
  have := algebraicExtension_isValuativeTopology E U
  have : UniformContinuousConstSMul E U :=
    haveI := IsScalarTower.continuousConstSMul E U U
    uniformContinuousConstSMul_of_continuousConstSMul E U
  let : UniformSpace U := inferInstance
  have : IsUniformAddGroup U := inferInstance
  let := algebraicExtensionNormedField E Ω
  let := algebraicExtensionValuativeRel E Ω
  have := algebraicExtension_valuativeExtension E Ω
  have := algebraicExtension_isValuativeTopology E Ω
  exact build_extension i

end
end Masullo.ADIII.UnramifiedComparison
