module

public import Masullo.AppendixB.CohomologyDetection
public import Masullo.AppendixB.CohomologyInterfaces
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
import Masullo.AppendixB.TorusFieldBound_Imports

/-! Complete, Appendix B, §B.6, pp. 616–618 (TeX lines 53200–53450). The field bound for a
torus action: quadratic extensions outside `L^cyc` (Lemma B.6.1.1), the field requirements of
(Q1) and (Q4) for a common invariant torus (Theorem B.6.2.1), rigid boundaries
(Proposition B.6.3.1), and the hexagon example (Example B.6.3.2).

Everything new lives in the namespace `Masullo.AppendixB.TorusFieldBound` so that it cannot
collide with sibling toric files.

Standing hypotheses (STANDING_HYPOTHESES.md has no Appendix B row; the §B.4.1 standing setup of
`SmoothProjectiveFullLambdaScheme` is used for "smooth and projective with geometrically
connected fibres and a full `Λ`-structure"): they are bundled in that structure and passed as
an explicit argument `X`, never as `variable` hypotheses. -/

public section

noncomputable section

namespace Masullo.AppendixB.TorusFieldBound

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII Masullo.AppendixB
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

/-! ### §B.6.1: Quadratic fields outside a cyclotomic extension -/

section Cyclotomic

variable (F Ω : Type u) [Field F] [Field Ω] [Algebra F Ω]

/-- Paper: Complete §B.6.1, p. 616 (the notation `L^cyc`). For an intermediate field
`F ⊆ L ⊂ F̄` the field `L^cyc = L·ℚ(μ_∞)` obtained by adjoining all roots of unity of `Ω` to `L`.
For `L = ⊥` this is `F^cyc`. -/
@[expose] def cyclotomicExtension (L : IntermediateField F Ω) : IntermediateField F Ω :=
  IntermediateField.adjoin F ((L : Set Ω) ∪ {x : Ω | ∃ n : ℕ, 0 < n ∧ x ^ n = 1})

/-- Paper: Complete §B.6.1, p. 616. Characterizing lemma for `L^cyc`: it is the field generated
over `F` by `L` and all roots of unity. -/
theorem cyclotomicExtension_def (L : IntermediateField F Ω) :
    cyclotomicExtension F Ω L =
      IntermediateField.adjoin F ((L : Set Ω) ∪ {x : Ω | ∃ n : ℕ, 0 < n ∧ x ^ n = 1}) := by
  rfl

/-- Paper: Complete §B.6.1, p. 616. `L ≤ L^cyc`. -/
theorem le_cyclotomicExtension (L : IntermediateField F Ω) : L ≤ cyclotomicExtension F Ω L :=
  fun _ hx ↦ IntermediateField.subset_adjoin F _ (Or.inl hx)

/-- Paper: Complete §B.6.1, p. 616. Every root of unity of `Ω` lies in `L^cyc`. -/
theorem root_of_unity_mem_cyclotomicExtension (L : IntermediateField F Ω) {x : Ω} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) : x ∈ cyclotomicExtension F Ω L :=
  IntermediateField.subset_adjoin F _ (Or.inr ⟨n, hn, hx⟩)

/-- Paper: Complete Lemma B.6.1.1, p. 616 (the phrase "split at every real place"). A
quadratic extension `K/F` inside `Ω` splits at every real place of `F` when every real
embedding `F → ℝ` extends to an embedding `K → ℝ`. -/
@[expose] def SplitsAtRealPlaces (K : IntermediateField F Ω) : Prop :=
  ∀ σ : F →+* ℝ, ∃ σ' : K →+* ℝ, σ'.comp (algebraMap F K) = σ

/-- Paper: Complete Lemma B.6.1.1, p. 616. Characterizing lemma for `SplitsAtRealPlaces`. -/
theorem splitsAtRealPlaces_def (K : IntermediateField F Ω) :
    SplitsAtRealPlaces F Ω K ↔ ∀ σ : F →+* ℝ, ∃ σ' : K →+* ℝ, σ'.comp (algebraMap F K) = σ := by
  rfl

/-- Paper: Complete Lemma B.6.1.1, p. 616. Non-vacuity of the predicate `SplitsAtRealPlaces`: the
trivial extension `F` of `F` splits at every real place. -/
theorem splitsAtRealPlaces_bot : SplitsAtRealPlaces F Ω ⊥ := by
  intro σ
  refine ⟨σ.comp (IntermediateField.botEquiv F Ω).toAlgHom.toRingHom, ?_⟩
  ext x
  simp

end Cyclotomic

section QuadraticHelpers

/-- A nonzero algebraic integer divides a nonzero natural number, its absolute norm. -/
private theorem tfb312_exists_dvd_natCast {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (hx : x ≠ 0) :
    ∃ D : ℕ, D ≠ 0 ∧ x ∣ (D : 𝓞 K) :=
  ⟨Ideal.absNorm (Ideal.span {x}), by simpa [Ideal.absNorm_eq_zero_iff] using hx,
    Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)⟩

/-- For `M/ℚ` finite Galois there is `N ≠ 0` such that every `σ ≠ 1` in `Gal(M/ℚ)` moves some
algebraic integer `x` with `σ x - x ∣ N`. Hence inertia is trivial at every prime not above `N`. -/
private theorem tfb312_exists_smul_sub_dvd (M : Type*) [Field M] [NumberField M] [IsGalois ℚ M] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ σ : Gal(M/ℚ), σ ≠ 1 → ∃ x : 𝓞 M, σ • x - x ∣ (N : 𝓞 M) := by
  classical
  have hG : IsGaloisGroup Gal(M/ℚ) ℚ M := IsGaloisGroup.of_isGalois _ _
  have hG' : IsGaloisGroup Gal(M/ℚ) ℤ (𝓞 M) := inferInstance
  have hfaith : FaithfulSMul Gal(M/ℚ) (𝓞 M) := hG'.faithful
  have hfin : Finite Gal(M/ℚ) := inferInstance
  have := Fintype.ofFinite Gal(M/ℚ)
  have key (σ : Gal(M/ℚ)) : ∃ D : ℕ, D ≠ 0 ∧ (σ ≠ 1 → ∃ x : 𝓞 M, σ • x - x ∣ (D : 𝓞 M)) := by
    by_cases hσ : σ = 1
    · exact ⟨1, one_ne_zero, fun h ↦ absurd hσ h⟩
    · obtain ⟨x, hx⟩ : ∃ x : 𝓞 M, σ • x ≠ x := by
        by_contra! h
        exact hσ (eq_of_smul_eq_smul (α := 𝓞 M) fun x ↦ by rw [h x, one_smul])
      obtain ⟨D, hD, hD'⟩ := tfb312_exists_dvd_natCast (sub_ne_zero.mpr hx)
      exact ⟨D, hD, fun _ ↦ ⟨x, hD'⟩⟩
  choose D hD hD' using key
  refine ⟨∏ σ, D σ, Finset.prod_ne_zero_iff.mpr fun σ _ ↦ hD σ, fun σ hσ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hD' σ hσ
  exact ⟨x, hx.trans (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem D (Finset.mem_univ σ)))⟩

/-- If `F ≠ ℚ` embeds in a finite Galois extension `M/ℚ`, some `τ ∈ Gal(M/ℚ)` moves an element
of `𝓞 F`. -/
private theorem tfb312_exists_moved (F M : Type*) [Field F] [NumberField F] [Field M]
    [NumberField M]
    [Algebra F M] [IsGalois ℚ M] (hF : 1 < Module.finrank ℚ F) :
    ∃ (α : 𝓞 F) (τ : Gal(M/ℚ)), τ • algebraMap (𝓞 F) (𝓞 M) α ≠ algebraMap (𝓞 F) (𝓞 M) α := by
  by_contra! h
  have hG : IsGaloisGroup Gal(M/ℚ) ℚ M := IsGaloisGroup.of_isGalois _ _
  have hG' : IsGaloisGroup Gal(M/ℚ) ℤ (𝓞 M) := inferInstance
  have hle : Module.finrank ℤ (𝓞 F) ≤ 1 := by
    refine finrank_le_one (1 : 𝓞 F) fun w ↦ ?_
    obtain ⟨c, hc⟩ := hG'.isInvariant.isInvariant (algebraMap (𝓞 F) (𝓞 M) w) fun τ ↦ h w τ
    refine ⟨c, FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M) ?_⟩
    rw [← hc]; simp
  rw [RingOfIntegers.rank] at hle
  omega

/-- For `α ≠ 0` in `𝓞 F` and `N ≠ 0`, some `1 + k N α` is not a unit: for `k` large every complex
conjugate has absolute value bigger than one. -/
private theorem tfb312_exists_not_isUnit {F : Type*} [Field F] [NumberField F] {α : 𝓞 F}
    (hα : α ≠ 0)
    {N : ℕ} (hN : N ≠ 0) : ∃ k : ℕ, ¬ IsUnit (1 + (k : 𝓞 F) * N * α) := by
  classical
  have hσ (σ : F →ₐ[ℚ] ℂ) : 0 < ‖σ (α : F)‖ := by
    rw [norm_pos_iff, map_ne_zero]
    exact_mod_cast hα
  have key (σ : F →ₐ[ℚ] ℂ) : ∃ k : ℕ, 3 ≤ k * ‖σ (α : F)‖ := by
    obtain ⟨k, hk⟩ := exists_nat_ge (3 / ‖σ (α : F)‖)
    exact ⟨k, (div_le_iff₀ (hσ σ)).mp hk⟩
  choose f hf using key
  let k := ∑ σ, f σ
  refine ⟨k, fun hu ↦ ?_⟩
  rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm] at hu
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ ((1 + (k : 𝓞 F) * N * α : 𝓞 F) : F)
  have hbig (σ : F →ₐ[ℚ] ℂ) : 1 < ‖σ ((1 + (k : 𝓞 F) * N * α : 𝓞 F) : F)‖ := by
    have e : σ ((1 + (k : 𝓞 F) * N * α : 𝓞 F) : F) = 1 + (k : ℂ) * N * σ (α : F) := by
      simp
    have h1 : 3 ≤ ‖(k : ℂ) * N * σ (α : F)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have h2 : (f σ : ℝ) ≤ k := by
        exact_mod_cast Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ σ)
      have h3 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
      calc (3 : ℝ) ≤ f σ * ‖σ (α : F)‖ := hf σ
        _ ≤ k * N * ‖σ (α : F)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (hσ σ).le
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [e]
    have h4 := norm_sub_norm_le ((k : ℂ) * N * σ (α : F)) (-1)
    rw [norm_neg, norm_one, sub_neg_eq_add, add_comm _ (1 : ℂ)] at h4
    linarith
  have hne : Nonempty (F →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  have hlt : (∏ _σ : F →ₐ[ℚ] ℂ, (1 : ℝ)) <
      ∏ σ : F →ₐ[ℚ] ℂ, ‖σ ((1 + (k : 𝓞 F) * N * α : 𝓞 F) : F)‖ :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ one_pos) (fun σ _ ↦ hbig σ) Finset.univ_nonempty
  rw [← norm_prod, ← hprod, Finset.prod_const_one] at hlt
  rw [show (algebraMap ℚ ℂ) = Rat.castHom ℂ from Subsingleton.elim _ _, Rat.coe_castHom,
    Complex.norm_ratCast] at hlt
  exact absurd hu (by exact_mod_cast hlt.ne')

/-- Euclid's argument: there is a prime `P` of `𝓞 M` not above `N` which has an element `x` of `𝓞 F`
with `τ x ∉ P` for some `τ`. So `P` and `τ⁻¹ P` lie over two different primes of `𝓞 F`. -/
private theorem tfb312_exists_prime (F M : Type*) [Field F] [NumberField F] [Field M]
    [NumberField M]
    [Algebra F M] [IsGalois ℚ M] (hF : 1 < Module.finrank ℚ F) {N : ℕ} (hN : N ≠ 0) :
    ∃ (P : Ideal (𝓞 M)) (τ : Gal(M/ℚ)) (x : 𝓞 F), P.IsPrime ∧ P ≠ ⊥ ∧ (N : 𝓞 M) ∉ P ∧
      algebraMap (𝓞 F) (𝓞 M) x ∈ P ∧ τ • algebraMap (𝓞 F) (𝓞 M) x ∉ P := by
  obtain ⟨α, τ, hα⟩ := tfb312_exists_moved F M hF
  obtain ⟨D, hD, hD'⟩ := tfb312_exists_dvd_natCast (sub_ne_zero.mpr hα)
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  obtain ⟨k, hk⟩ := tfb312_exists_not_isUnit hα0 (mul_ne_zero hN hD)
  obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hk
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) m
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp
      (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M))]; exact bot_le)
  have hxP : algebraMap (𝓞 F) (𝓞 M) (1 + (k : 𝓞 F) * (N * D : ℕ) * α) ∈ P := by
    rw [← hPm] at hxm; exact hxm
  have hx' : 1 + (k : 𝓞 M) * ((N : 𝓞 M) * D) * algebraMap (𝓞 F) (𝓞 M) α ∈ P := by
    simpa using hxP
  have hkND : (k : 𝓞 M) * ((N : 𝓞 M) * D) ∉ P := fun h ↦
    hP.ne_top ((Ideal.eq_top_iff_one _).mpr
      ((P.add_mem_iff_left (P.mul_mem_right _ h)).mp hx'))
  refine ⟨P, τ, _, hP, ?_, fun h ↦ hkND (P.mul_mem_left _ (P.mul_mem_right _ h)), hxP, fun h ↦ ?_⟩
  · rintro rfl
    have : m ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField F)
    apply this
    rw [← hPm, Ideal.under, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M))]
  · have h' : 1 + (k : 𝓞 M) * ((N : 𝓞 M) * D) * (τ • algebraMap (𝓞 F) (𝓞 M) α) ∈ P := by
      have e : τ • algebraMap (𝓞 F) (𝓞 M) (1 + (k : 𝓞 F) * (N * D : ℕ) * α) =
          1 + (k : 𝓞 M) * ((N : 𝓞 M) * D) * (τ • algebraMap (𝓞 F) (𝓞 M) α) := by
        rw [← MulSemiringAction.toRingHom_apply, ← MulSemiringAction.toRingHom_apply]
        simp only [map_add, map_one, map_mul, map_natCast, Nat.cast_mul]
      rwa [e] at h
    have h2 := P.sub_mem h' hx'
    rw [add_sub_add_left_eq_sub, ← mul_sub] at h2
    have h3 := (hP.mem_or_mem h2).resolve_left hkND
    exact hkND (P.mul_mem_left _ (P.mul_mem_left _ (P.mem_of_dvd hD' h3)))

/-- The arithmetic input of Lemma B.6.1.1: a totally positive `a ∈ 𝓞 F` with valuation one at a
prime `𝔭₁ = P ∩ 𝓞 F` (expressed by `p j = a t` with `j ∉ 𝔭₁`) and valuation zero at a second
prime `τ⁻¹ P ∩ 𝓞 F` above the same rational prime `p`. -/
private theorem tfb312_exists_arith (F M : Type*) [Field F] [NumberField F] [Field M]
    [NumberField M]
    [Algebra F M] [IsGalois ℚ M] (hF : 1 < Module.finrank ℚ F) {N : ℕ} (hN : N ≠ 0) :
    ∃ (P : Ideal (𝓞 M)) (τ : Gal(M/ℚ)) (p : ℕ) (a j t : 𝓞 F), P.IsPrime ∧ (N : 𝓞 M) ∉ P ∧
      p.Prime ∧ (p : 𝓞 M) ∈ P ∧ (p : 𝓞 F) * j = a * t ∧ algebraMap (𝓞 F) (𝓞 M) j ∉ P ∧
      algebraMap (𝓞 F) (𝓞 M) a ∈ P ∧ τ • algebraMap (𝓞 F) (𝓞 M) a ∉ P ∧
      ¬ IsSquare (a : F) ∧ ∀ σ : F →+* ℝ, 0 < σ (a : F) := by
  classical
  obtain ⟨P, τ, x, hP, hP0, hNP, hxP, hτx⟩ := tfb312_exists_prime F M hF hN
  have hnz : NeZero P := ⟨hP0⟩
  let p := Ideal.absNorm (P.under ℤ)
  have hp : p.Prime := Nat.absNorm_under_prime P
  have hpP : (p : 𝓞 M) ∈ P := Int.absNorm_under_mem P
  let m := P.under (𝓞 F)
  have hm : m.IsPrime := Ideal.IsPrime.under _ _
  have hpm : (p : 𝓞 F) ∈ m := by
    change algebraMap (𝓞 F) (𝓞 M) p ∈ P
    rwa [map_natCast]
  have hm0 : m ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpm
    exact hp.ne_zero (by exact_mod_cast hpm)
  let φ : 𝓞 F →+* 𝓞 M :=
    (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ).comp (algebraMap (𝓞 F) (𝓞 M))
  let n := P.comap φ
  have hn : n.IsPrime := Ideal.IsPrime.comap _
  have hxm : x ∈ m := hxP
  have hxn : x ∉ n := hτx
  have hpn : (p : 𝓞 F) ∈ n := by
    change φ p ∈ P
    rwa [map_natCast]
  -- an element of `m \ (m ^ 2 ∪ n)`
  obtain ⟨b, hbm, hbm2, hbn⟩ : ∃ b ∈ m, b ∉ m ^ 2 ∧ b ∉ n := by
    obtain ⟨π, hπ, hπ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ m hm0 hm.ne_top 1
    rw [pow_one] at hπ
    by_cases h : π ∈ n
    · have hx2 : x ^ 2 ∈ m ^ 2 := Ideal.pow_mem_pow hxm 2
      refine ⟨π + x ^ 2, m.add_mem hπ (Ideal.pow_le_self two_ne_zero hx2), ?_, ?_⟩
      · rwa [(m ^ 2).add_mem_iff_left hx2]
      · rw [n.add_mem_iff_right h]
        exact fun h' ↦ hxn (hn.mem_of_pow_mem _ h')
    · exact ⟨π, hπ, hπ2, h⟩
  -- make it positive
  have hfin : Finite (F →+* ℝ) := Finite.of_equiv _ (RingHom.equivRatAlgHom (R := F) (S := ℝ)).symm
  have := Fintype.ofFinite (F →+* ℝ)
  obtain ⟨k, hk⟩ := exists_nat_gt (∑ σ : F →+* ℝ, |σ (b : F)|)
  have hpos (σ : F →+* ℝ) : 0 < σ ((b + k * (p : 𝓞 F) ^ 2 : 𝓞 F) : F) := by
    have e : σ ((b + k * (p : 𝓞 F) ^ 2 : 𝓞 F) : F) = σ (b : F) + k * (p : ℝ) ^ 2 := by simp
    have h1 : |σ (b : F)| < k := lt_of_le_of_lt
      (Finset.single_le_sum (f := fun σ : F →+* ℝ ↦ |σ (b : F)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ σ)) hk
    have h2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp.one_le)
    have h3 := neg_abs_le (σ (b : F))
    rw [e]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hkm2 : (k : 𝓞 F) * (p : 𝓞 F) ^ 2 ∈ m ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hpm 2)
  have hkn : (k : 𝓞 F) * (p : 𝓞 F) ^ 2 ∈ n :=
    Ideal.mul_mem_left _ _ (n.pow_mem_of_mem hpn 2 two_pos)
  let a := b + (k : 𝓞 F) * (p : 𝓞 F) ^ 2
  have ham : a ∈ m := m.add_mem hbm (Ideal.pow_le_self two_ne_zero hkm2)
  have ham2 : a ∉ m ^ 2 := by rwa [(m ^ 2).add_mem_iff_left hkm2]
  have han : a ∉ n := by rwa [n.add_mem_iff_left hkn]
  -- split off the `m`-part of `(a)`
  obtain ⟨J, hJ⟩ := (Ideal.dvd_span_singleton (I := m)).mpr ham
  obtain ⟨j, hjJ, hjm⟩ : ∃ j ∈ J, j ∉ m := by
    by_contra! h
    refine ham2 ?_
    have h1 : a ∈ m * J := hJ ▸ Ideal.mem_span_singleton_self a
    rw [sq]
    exact Ideal.mul_mono_right h h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hJ ▸ Ideal.mul_mem_mul hpm hjJ)
  refine ⟨P, τ, p, a, j, t, hP, hNP, hp, hpP, ht, hjm, ham, han, ?_, hpos⟩
  rintro ⟨y, hy⟩
  have hyint : IsIntegral ℤ y := by
    refine IsIntegral.of_pow two_pos ?_
    rw [sq, ← hy]; exact a.2
  have hy' : a = (⟨y, hyint⟩ : 𝓞 F) ^ 2 := by
    refine RingOfIntegers.ext ?_
    exact hy.trans (pow_two y).symm
  have hym : (⟨y, hyint⟩ : 𝓞 F) ∈ m := hm.mem_of_pow_mem 2 (hy' ▸ ham)
  exact ham2 (hy' ▸ Ideal.pow_mem_pow hym 2)

/-- The prime below `P` in the inertia field of `P` is unramified over `ℤ`. -/
private theorem tfb312_ramificationIdx_under {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (p : Ideal ℤ) [p.IsPrime] (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver p] :
    (P.under (𝓞 (FixedPoints.intermediateField (P.inertia Gal(E/ℚ)) :
      IntermediateField ℚ E))).ramificationIdx ℤ = 1 := by
  let I := P.inertia Gal(E/ℚ)
  let K : IntermediateField ℚ E := FixedPoints.intermediateField I
  let q := P.under (𝓞 K)
  have hf : Finite Gal(E/ℚ) := inferInstance
  have : Finite I := inferInstance
  have : IsGaloisGroup Gal(E/ℚ) ℚ E := IsGaloisGroup.of_isGalois _ _
  have : IsGaloisGroup Gal(E/ℚ) ℤ (𝓞 E) := inferInstance
  have : IsGaloisGroup I K E := IsGaloisGroup.subgroup _ _ _ _
  have : IsGaloisGroup I (𝓞 K) (𝓞 E) :=
    (Ideal.IsInertiaRing.of_isFractionRing Gal(E/ℚ) P (𝓞 K) E K).toIsGaloisGroup
  have h1 : Nat.card I = P.ramificationIdx ℤ := by
    rw [← p.ramificationIdxIn_eq_ramificationIdx P Gal(E/ℚ),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ)) p P]
  have h2 : Nat.card (P.inertia I) = P.ramificationIdx (𝓞 K) := by
    rw [← q.ramificationIdxIn_eq_ramificationIdx P I,
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := I) q P]
  have h3 : P.inertia I = ⊤ := eq_top_iff.mpr fun σ _ x ↦ σ.2 x
  rw [h3, Subgroup.card_top, h1] at h2
  have h4 := q.ramificationIdx_tower (R := ℤ) P
  rw [← h2, right_eq_mul₀ (P.ramificationIdx_pos ℤ).ne'] at h4
  exact h4

/-- If `p j = s² t` with `s ∈ P`, `j ∉ P`, then `s`, `j`, `t` cannot all be fixed by the inertia
group of `P`: otherwise `p` would ramify in the inertia field. -/
private theorem tfb312_not_fixed {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 E)) [P.IsPrime] (hpP : (p : 𝓞 E) ∈ P)
    {s j t : 𝓞 E} (hs : s ∈ P) (hj : j ∉ P) (h : (p : 𝓞 E) * j = s ^ 2 * t)
    (hsI : ∀ σ ∈ P.inertia Gal(E/ℚ), σ • s = s) (hjI : ∀ σ ∈ P.inertia Gal(E/ℚ), σ • j = j)
    (htI : ∀ σ ∈ P.inertia Gal(E/ℚ), σ • t = t) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let K : IntermediateField ℚ E := FixedPoints.intermediateField (P.inertia Gal(E/ℚ))
  have lift (x : 𝓞 E) (hx : ∀ σ ∈ P.inertia Gal(E/ℚ), σ • x = x) :
      ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 E) y = x := by
    have hxK : (x : E) ∈ K := fun σ ↦ congrArg ((↑) : 𝓞 E → E) (hx σ.1 σ.2)
    refine ⟨⟨⟨(x : E), hxK⟩, ?_⟩, ?_⟩
    · have hx' : IsIntegral ℤ (algebraMap K E ⟨(x : E), hxK⟩) := x.2
      exact isIntegral_algebraMap_iff.mp hx'
    · ext; rfl
  obtain ⟨s', rfl⟩ := lift s hsI
  obtain ⟨j', rfl⟩ := lift j hjI
  obtain ⟨t', rfl⟩ := lift t htI
  let q := P.under (𝓞 K)
  have hp0 : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by simp [hp.ne_zero]
  have hpp : (Ideal.span {(p : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  have hlies : P.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    have hm : (Ideal.span {(p : ℤ)}).IsMaximal := hpp.isMaximal hp0
    refine hm.eq_of_le (Ideal.IsPrime.under ℤ P).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
    simpa using hpP
  have : P.LiesOver q := P.over_under
  have hliesq : q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.tower_bot P q _
  have hram : q.ramificationIdx ℤ = 1 := tfb312_ramificationIdx_under (Ideal.span {(p : ℤ)}) P
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  have hmap0 : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap]; simp [hp.ne_zero]
  have h' : (p : 𝓞 K) * j' = s' ^ 2 * t' := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 E)
    simpa using h
  have hsq : s' ∈ q := hs
  have hjq : j' ∉ q := hj
  have hmem : (p : 𝓞 K) * j' ∈ q ^ 2 := by
    rw [h']; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hsq 2)
  have hqp : q.IsPrime := Ideal.IsPrime.under _ _
  have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 q
  have hpq : (p : 𝓞 K) ∈ q ^ 2 := by
    rw [mul_comm] at hmem
    exact (hqp.mul_mem_pow _ hmem).resolve_left hjq
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) q hmap0] at hram
  have hd : q ^ 2 ∣ (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) := by
    rw [hmap, Ideal.dvd_span_singleton]; exact hpq
  have hfin : FiniteMultiplicity q ((Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K))) :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hq0 hqp) hmap0
  have := hfin.le_multiplicity_of_pow_dvd hd
  omega

/-- The inertia argument: if the inertia group of `P` commutes with `g`, `g s ∉ P` and `2 ∉ P`,
then inertia fixes the square root `s`, which contradicts `tfb312_not_fixed`. -/
private theorem tfb312_inertia_core {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 E)) [P.IsPrime] (hpP : (p : 𝓞 E) ∈ P)
    (h2 : (2 : 𝓞 E) ∉ P) (g : Gal(E/ℚ)) {s j t : 𝓞 E} (hs : s ∈ P) (hgs : g • s ∉ P) (hj : j ∉ P)
    (h : (p : 𝓞 E) * j = s ^ 2 * t)
    (hcomm : ∀ σ ∈ P.inertia Gal(E/ℚ), σ * g = g * σ)
    (hsI : ∀ σ ∈ P.inertia Gal(E/ℚ), σ • s ^ 2 = s ^ 2)
    (hjI : ∀ σ ∈ P.inertia Gal(E/ℚ), σ • j = j)
    (htI : ∀ σ ∈ P.inertia Gal(E/ℚ), σ • t = t) : False := by
  refine tfb312_not_fixed hp P hpP hs hj h (fun σ hσ ↦ ?_) hjI htI
  have h3 : (σ • s) ^ 2 = s ^ 2 := by rw [← smul_pow', hsI σ hσ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h4 | h4
  · exact h4
  · exfalso
    have h5 : σ • g • s = - (g • s) := by
      rw [← mul_smul, hcomm σ hσ, mul_smul, h4, smul_neg]
    have h6 : σ • g • s - g • s ∈ P := hσ (g • s)
    rw [h5] at h6
    have h7 : (2 : 𝓞 E) * (g • s) ∈ P := by
      have := P.neg_mem h6
      convert this using 1; ring
    exact ((‹P.IsPrime›.mem_or_mem h7).resolve_left h2 |> hgs)

/-- If `Gal(E/M)` is central in `Gal(E/ℚ)`, a square root of the element `a` of
`tfb312_exists_arith` cannot lie in `E`. -/
private theorem tfb312_contra {M E : Type*} [Field M] [NumberField M] [Field E] [NumberField E]
    [Algebra M E] [IsGalois ℚ M] [IsGalois ℚ E] (P : Ideal (𝓞 M)) [P.IsPrime] {N : ℕ}
    (hN : (N : 𝓞 M) ∉ P) (h2 : 2 ∣ N)
    (hbad : ∀ σ : Gal(M/ℚ), σ ≠ 1 → ∃ x : 𝓞 M, σ • x - x ∣ (N : 𝓞 M)) (τ : Gal(M/ℚ))
    {p : ℕ} (hp : p.Prime) (hpP : (p : 𝓞 M) ∈ P) {a j t : 𝓞 M} (h : (p : 𝓞 M) * j = a * t)
    (hj : j ∉ P) (ha : a ∈ P) (hτ : τ • a ∉ P) {s : 𝓞 E}
    (hs : s ^ 2 = algebraMap (𝓞 M) (𝓞 E) a)
    (hcomm : ∀ σ g : Gal(E/ℚ), (∀ x : M, σ (algebraMap M E x) = algebraMap M E x) →
      σ * g = g * σ) : False := by
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp
      (FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 E))]; exact bot_le)
  have hmem (x : 𝓞 M) : algebraMap (𝓞 M) (𝓞 E) x ∈ Q ↔ x ∈ P := by rw [← hQP]; rfl
  have : IsScalarTower ℚ M E := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have hres (σ : Gal(E/ℚ)) (x : 𝓞 M) : σ • algebraMap (𝓞 M) (𝓞 E) x =
      algebraMap (𝓞 M) (𝓞 E) (AlgEquiv.restrictNormalHom M σ • x) := by
    ext
    exact (AlgEquiv.restrictNormal_commutes σ M (x : M)).symm
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := M) E τ
  have hI (σ : Gal(E/ℚ)) (hσ : σ ∈ Q.inertia Gal(E/ℚ)) : AlgEquiv.restrictNormalHom M σ = 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := hbad _ hne
    refine hN (P.mem_of_dvd hx ?_)
    rw [← hmem, map_sub, ← hres]
    exact hσ _
  have hfix (σ : Gal(E/ℚ)) (hσ : σ ∈ Q.inertia Gal(E/ℚ)) (x : 𝓞 M) :
      σ • algebraMap (𝓞 M) (𝓞 E) x = algebraMap (𝓞 M) (𝓞 E) x := by
    rw [hres, hI σ hσ, one_smul]
  refine tfb312_inertia_core hp Q (by simpa using (hmem p).mpr hpP) (fun h2Q ↦ ?_) g (s := s)
    (j := algebraMap (𝓞 M) (𝓞 E) j) (t := algebraMap (𝓞 M) (𝓞 E) t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨c, rfl⟩ := h2
    refine hN ((hmem _).mp ?_)
    have : algebraMap (𝓞 M) (𝓞 E) ((2 * c : ℕ) : 𝓞 M) = 2 * (c : 𝓞 E) := by
      rw [map_natCast, Nat.cast_mul, Nat.cast_ofNat]
    rw [this]
    exact Q.mul_mem_right _ h2Q
  · exact hQ.mem_of_pow_mem 2 (hs ▸ (hmem a).mpr ha)
  · intro hgs
    have h3 : g • s ^ 2 ∈ Q := by
      rw [smul_pow']; exact Q.pow_mem_of_mem hgs 2 two_pos
    rw [hs, hres, hg, hmem] at h3
    exact hτ h3
  · rwa [hmem]
  · rw [hs, ← map_mul, ← h]; simp
  · intro σ hσ
    refine hcomm σ g fun x ↦ ?_
    have := AlgEquiv.restrictNormal_commutes σ M x
    rw [← this]
    have h4 := hI σ hσ
    change σ.restrictNormal M = 1 at h4
    rw [h4]; rfl
  · intro σ hσ
    rw [hs]; exact hfix σ hσ a
  · exact fun σ hσ ↦ hfix σ hσ j
  · exact fun σ hσ ↦ hfix σ hσ t

/-- Adjoining a square root of a nonsquare gives a quadratic extension. -/
private theorem tfb312_quadratic {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {a : F} {s : Ω}
    (hs : s ^ 2 = algebraMap F Ω a) (ha : ¬ IsSquare a) :
    Module.finrank F (IntermediateField.adjoin F {s}) = 2 ∧ IsIntegral F s ∧
      minpoly F s = Polynomial.X ^ 2 - Polynomial.C a := by
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C a).Monic :=
    Polynomial.monic_X_pow_sub_C a two_ne_zero
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C a).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C _
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C a) := by
    rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three hdeg.ge (by rw [hdeg]; decide)]
    refine Multiset.eq_zero_of_forall_notMem fun b hb ↦ ha ⟨b, ?_⟩
    have hb' := (Polynomial.mem_roots'.mp hb).2
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hb'
    rw [← sq]; exact (sub_eq_zero.mp hb').symm
  have hroot : Polynomial.aeval s (Polynomial.X ^ 2 - Polynomial.C a) = 0 := by simp [hs]
  have hint : IsIntegral F s := ⟨_, hmonic, hroot⟩
  have hmin := (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
  refine ⟨?_, hint, hmin⟩
  rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]

/-- Adjoining a square root of a totally positive nonsquare gives an extension which splits at
every real place. -/
private theorem tfb312_splits {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] {a : F} {s : Ω}
    (hs : s ^ 2 = algebraMap F Ω a) (ha : ¬ IsSquare a) (hpos : ∀ σ : F →+* ℝ, 0 < σ a) :
    SplitsAtRealPlaces F Ω (IntermediateField.adjoin F {s}) := by
  intro σ
  obtain ⟨-, hint, hmin⟩ := tfb312_quadratic hs ha
  let := σ.toAlgebra
  have hroot : Real.sqrt (σ a) ∈ (minpoly F s).aroots ℝ := by
    rw [Polynomial.mem_aroots, hmin]
    refine ⟨(Polynomial.monic_X_pow_sub_C a two_ne_zero).ne_zero, ?_⟩
    have : algebraMap F ℝ a = σ a := rfl
    simp [this, Real.sq_sqrt (hpos σ).le]
  let f : IntermediateField.adjoin F {s} →ₐ[F] ℝ :=
    (IntermediateField.algHomAdjoinIntegralEquiv F hint).symm ⟨_, hroot⟩
  exact ⟨f.toRingHom, RingHom.ext fun x ↦ f.commutes x⟩

/-- An element of `L^cyc` lies in `M(μ_m)` for a single `m > 0`, for any `M ⊇ L`. -/
private theorem tfb312_mem_adjoin {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [Algebra ℚ Ω]
    (L : IntermediateField F Ω) (M : IntermediateField ℚ Ω) (hLM : ∀ x ∈ L, x ∈ M) {x : Ω}
    (hx : x ∈ cyclotomicExtension F Ω L) :
    ∃ m : ℕ, 0 < m ∧ x ∈ IntermediateField.adjoin ℚ ((M : Set Ω) ∪ {z : Ω | z ^ m = 1}) := by
  have mono {m n : ℕ} (h : m ∣ n) : IntermediateField.adjoin ℚ ((M : Set Ω) ∪ {z : Ω | z ^ m = 1})
      ≤ IntermediateField.adjoin ℚ ((M : Set Ω) ∪ {z : Ω | z ^ n = 1}) := by
    refine IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union_right _ fun z hz ↦ ?_)
    obtain ⟨c, rfl⟩ := h
    rw [Set.mem_ofPred_eq] at hz ⊢
    rw [pow_mul, hz, one_pow]
  rw [cyclotomicExtension_def] at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨n, hn, hx⟩
    · exact ⟨1, one_pos, IntermediateField.subset_adjoin _ _ (Or.inl (hLM x hx))⟩
    · exact ⟨n, hn, IntermediateField.subset_adjoin _ _ (Or.inr hx)⟩
  | algebraMap x =>
    exact ⟨1, one_pos, IntermediateField.subset_adjoin _ _ (Or.inl (hLM _ (L.algebraMap_mem x)))⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hy⟩ := hy
    exact ⟨m * n, Nat.mul_pos hm hn, add_mem (mono (dvd_mul_right m n) hx)
      (mono (dvd_mul_left n m) hy)⟩
  | inv x _ hx =>
    obtain ⟨m, hm, hx⟩ := hx
    exact ⟨m, hm, inv_mem hx⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hy⟩ := hy
    exact ⟨m * n, Nat.mul_pos hm hn, mul_mem (mono (dvd_mul_right m n) hx)
      (mono (dvd_mul_left n m) hy)⟩

/-- `M(μ_m)` is normal over `ℚ` when `M` is. -/
private theorem tfb312_adjoin_normal {Ω : Type*} [Field Ω] [CharZero Ω] [Normal ℚ Ω]
    (M : IntermediateField ℚ Ω) [Normal ℚ M] (m : ℕ) :
    Normal ℚ (IntermediateField.adjoin ℚ ((M : Set Ω) ∪ {z : Ω | z ^ m = 1})) := by
  rw [IntermediateField.normal_iff_forall_map_le]
  intro σ
  rw [IntermediateField.adjoin_map]
  refine IntermediateField.adjoin.mono _ _ _ ?_
  rintro _ ⟨z, hz | hz, rfl⟩
  · exact Or.inl (IntermediateField.normal_iff_forall_map_le.mp ‹_› σ ⟨z, hz, rfl⟩)
  · refine Or.inr ?_
    rw [Set.mem_ofPred_eq] at hz ⊢
    rw [← map_pow, hz, map_one]

/-- `M(μ_m)` is finite over `ℚ` when `M` is. -/
private theorem tfb312_adjoin_finite {Ω : Type*} [Field Ω] [CharZero Ω]
    (M : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] {m : ℕ} (hm : 0 < m) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((M : Set Ω) ∪ {z : Ω | z ^ m = 1})) := by
  classical
  have hfin : Finite {z : Ω | z ^ m = 1} := by
    refine Set.Finite.subset (Polynomial.nthRoots m (1 : Ω)).toFinset.finite_toSet fun z hz ↦ ?_
    simpa [Polynomial.mem_nthRoots hm] using hz
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z : Ω | z ^ m = 1}) :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦
      IsIntegral.of_pow hm (by rw [Set.mem_ofPred_eq.mp hz]; exact isIntegral_one)
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self]
  infer_instance

/-- `Gal(M(μ_m)/M)` is central in `Gal(M(μ_m)/ℚ)` when `M/ℚ` is normal. -/
private theorem tfb312_comm {Ω : Type*} [Field Ω] [CharZero Ω] (M : IntermediateField ℚ Ω)
    [Normal ℚ M]
    {m : ℕ} (hm : 0 < m) {E : IntermediateField ℚ Ω}
    (hE : E = IntermediateField.adjoin ℚ ((M : Set Ω) ∪ {z : Ω | z ^ m = 1})) (hME : M ≤ E)
    (σ g : Gal(E/ℚ)) (hσ : ∀ x : M, σ (IntermediateField.inclusion hME x) =
      IntermediateField.inclusion hME x) : σ * g = g * σ := by
  have : NeZero m := ⟨hm.ne'⟩
  let := (IntermediateField.inclusion hME).toRingHom.toAlgebra
  have : IsScalarTower ℚ M E := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have hpow (f : Gal(E/ℚ)) {y : E} (hy : y ^ m = 1) : ∃ c : ℕ, f y = y ^ c := by
    simpa using map_rootsOfUnity_eq_pow_self f (rootsOfUnity.mkOfPowEq y hy)
  have key : ((σ * g : Gal(E/ℚ)) : E →ₐ[ℚ] E) = ((g * σ : Gal(E/ℚ)) : E →ₐ[ℚ] E) := by
    refine IntermediateField.algHom_ext_of_eq_adjoin _ hE fun x hx ↦ ?_
    change σ (g _) = g (σ _)
    rcases hx with hx | hx
    · have h1 := hσ ⟨x, hx⟩
      have h2 := AlgEquiv.restrictNormal_commutes g M ⟨x, hx⟩
      change _ = g (IntermediateField.inclusion hME ⟨x, hx⟩) at h2
      change σ (g (IntermediateField.inclusion hME ⟨x, hx⟩)) =
        g (σ (IntermediateField.inclusion hME ⟨x, hx⟩))
      rw [h1, ← h2]
      exact hσ _
    · generalize hy : (⟨x, _⟩ : E) = y
      have hy1 : y ^ m = 1 := by
        rw [← hy]; exact Subtype.ext hx
      obtain ⟨b, hb⟩ := hpow σ hy1
      obtain ⟨c, hc⟩ := hpow g hy1
      rw [hb, hc, map_pow, map_pow, hb, hc, ← pow_mul, ← pow_mul, mul_comm]
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun key x

/-- The existence part of Lemma B.6.1.1. -/
private theorem tfb312_exists (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω]
    [Algebra F Ω]
    [IsAlgClosure F Ω] (hF : 1 < Module.finrank ℚ F) (L : IntermediateField F Ω)
    [FiniteDimensional F L] :
    ∃ K : IntermediateField F Ω, Module.finrank F K = 2 ∧ SplitsAtRealPlaces F Ω K ∧
      ¬ K ≤ cyclotomicExtension F Ω L := by
  have hcl : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have hcz : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have hst : IsScalarTower ℚ F Ω := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have halgF : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
  have halg : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ F Ω
  have hacl : IsAlgClosure ℚ Ω := ⟨hcl, halg⟩
  have hnorm : Normal ℚ Ω := IsAlgClosure.normal ℚ Ω
  let L₀ : IntermediateField ℚ Ω := L.restrictScalars ℚ
  have hL₀ : FiniteDimensional ℚ L₀ := FiniteDimensional.trans ℚ F L
  let M : IntermediateField ℚ Ω := IntermediateField.normalClosure ℚ L₀ Ω
  have hLM : L₀ ≤ M := IntermediateField.le_normalClosure L₀
  have hMn : Normal ℚ M := normalClosure.normal ℚ L₀ Ω
  have hMf : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ L₀ Ω
  have hMN : NumberField M := ⟨⟩
  have hMG : IsGalois ℚ M := ⟨⟩
  let := ((algebraMap F Ω).codRestrict M fun x ↦ hLM (L.algebraMap_mem x)).toAlgebra
  obtain ⟨N, hN, hbad⟩ := tfb312_exists_smul_sub_dvd M
  obtain ⟨P, τ, p, a, j, t, hP, hNP, hp, hpP, h, hj, ha, hτ, hsq, hpos⟩ :=
    tfb312_exists_arith F M hF (mul_ne_zero two_ne_zero hN)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω (a : F)) two_pos
  refine ⟨IntermediateField.adjoin F {s}, (tfb312_quadratic hs hsq).1,
    tfb312_splits hs hsq hpos, fun hK ↦ ?_⟩
  obtain ⟨m, hm, hsE⟩ := tfb312_mem_adjoin L M (fun x hx ↦ hLM hx)
    (hK (IntermediateField.mem_adjoin_simple_self F s))
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField ℚ Ω,
    E = IntermediateField.adjoin ℚ ((M : Set Ω) ∪ {z : Ω | z ^ m = 1}) := ⟨_, rfl⟩
  rw [← hE] at hsE
  have hEn : Normal ℚ E := hE ▸ tfb312_adjoin_normal M m
  have hEf : FiniteDimensional ℚ E := hE ▸ tfb312_adjoin_finite M hm
  have hEN : NumberField E := ⟨⟩
  have hEG : IsGalois ℚ E := ⟨⟩
  have hME : M ≤ E := fun x hx ↦ hE ▸ IntermediateField.subset_adjoin _ _ (Or.inl hx)
  let := (IntermediateField.inclusion hME).toRingHom.toAlgebra
  have hs' : (⟨s, hsE⟩ : E) ^ 2 =
      algebraMap M E ((algebraMap (𝓞 F) (𝓞 M) a : 𝓞 M) : M) := Subtype.ext hs
  have hsint : IsIntegral ℤ (⟨s, hsE⟩ : E) := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hs']
    exact (algebraMap (𝓞 M) (𝓞 E) (algebraMap (𝓞 F) (𝓞 M) a)).2
  refine tfb312_contra (E := E) P hNP (dvd_mul_right 2 N) (fun σ hσ ↦ ?_) τ hp hpP
    (a := algebraMap (𝓞 F) (𝓞 M) a) (j := algebraMap (𝓞 F) (𝓞 M) j)
    (t := algebraMap (𝓞 F) (𝓞 M) t) ?_ hj ha hτ (s := ⟨⟨s, hsE⟩, hsint⟩)
    (RingOfIntegers.ext hs') fun σ g hσ ↦ tfb312_comm M hm hE hME σ g hσ
  · obtain ⟨x, hx⟩ := hbad σ hσ
    exact ⟨x, hx.trans (Nat.cast_dvd_cast (dvd_mul_left N 2))⟩
  · rw [← map_mul, ← h, map_mul, map_natCast]

end QuadraticHelpers

section QuadraticLemma

variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
  [IsAlgClosure F Ω]

/-- Paper: Complete Lemma B.6.1.1, p. 616. For every number field `F ≠ ℚ` and every finite
extension `F ⊆ L ⊂ F̄`, there are infinitely many quadratic extensions of `F` inside `F̄` which
split at every real place of `F` and are not contained in `L^cyc = L·ℚ(μ_∞)`.
Here `F ≠ ℚ` is `1 < [F : ℚ]`. -/
theorem exists_infinitely_many_quadratic_outside_cyclotomic
    (hF : 1 < Module.finrank ℚ F) (L : IntermediateField F Ω) [FiniteDimensional F L] :
    {K : IntermediateField F Ω | Module.finrank F K = 2 ∧ SplitsAtRealPlaces F Ω K ∧
      ¬ K ≤ cyclotomicExtension F Ω L}.Infinite := by
  intro hfin
  have := hfin.to_subtype
  let T := {K : IntermediateField F Ω | Module.finrank F K = 2 ∧ SplitsAtRealPlaces F Ω K ∧
      ¬ K ≤ cyclotomicExtension F Ω L}
  have hT (K : T) : FiniteDimensional F K.1 :=
    Module.finite_of_finrank_pos (by rw [K.2.1]; exact two_pos)
  let L' : IntermediateField F Ω := L ⊔ ⨆ K : T, K.1
  have hL' : FiniteDimensional F (⨆ K : T, K.1 : IntermediateField F Ω) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  have hL'' : FiniteDimensional F L' := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨K, h2, hsp, hK⟩ := tfb312_exists F Ω hF L'
  have hmono : cyclotomicExtension F Ω L ≤ cyclotomicExtension F Ω L' := by
    rw [cyclotomicExtension_def, cyclotomicExtension_def]
    exact IntermediateField.adjoin.mono _ _ _
      (Set.union_subset_union_left _ (le_sup_left : L ≤ L'))
  have hKT : K ∈ T := ⟨h2, hsp, fun h ↦ hK (h.trans hmono)⟩
  exact hK (((le_iSup (fun K : T ↦ K.1) ⟨K, hKT⟩).trans le_sup_right).trans
    (le_cyclotomicExtension F Ω L'))

/-- Paper: Complete Lemma B.6.1.1, p. 616. Non-vacuity of the hypothesis `F ≠ ℚ`: the field
`ℚ(i)` is a number field of degree two over `ℚ`. -/
theorem exists_numberField_one_lt_finrank :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), 1 < Module.finrank ℚ F := by
  refine ⟨CyclotomicField 4 ℚ, inferInstance, inferInstance, ?_⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (n := 4) (by norm_num))]
  decide

end QuadraticLemma

/-! ### §B.6.2: Split tori, torus embeddings, and the field requirements -/

section Torus

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- Paper: Complete §B.6.2, p. 617. The diagonalizable group `Spec k[M]` with character group `M`;
it is the split torus when `M` is a finite free lattice (as in `TorusEmbedding`). -/
@[expose] def splitTorus : Scheme.{u} :=
  Spec (CommRingCat.of (AddMonoidAlgebra k M))

/-- Paper: Complete §B.6.2, p. 617. The structure morphism `Spec k[M] ⟶ Spec k`. -/
@[expose] def splitTorusToSpec : splitTorus k M ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))

/-- Paper: Complete §B.6.2, p. 617. The group-law coaction `k[M] → k[M] ⊗_k k[M]`,
`χ^u ↦ χ^u ⊗ χ^u`, of the split torus. -/
@[expose] def torusComul :
    AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k M :=
  AddMonoidAlgebra.lift k _ M
    { toFun := fun u ↦ AddMonoidAlgebra.single (Multiplicative.toAdd u) (1 : k) ⊗ₜ[k]
        AddMonoidAlgebra.single (Multiplicative.toAdd u) (1 : k)
      map_one' := by
        simp only [toAdd_one]
        exact rfl
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, Algebra.TensorProduct.tmul_mul_tmul,
          AddMonoidAlgebra.single_mul_single, mul_one] }

/-- Paper: Complete §B.6.2, p. 617. The multiplication morphism `T ×_k T ⟶ T` of the split torus. -/
@[expose] def torusMulMap :
    pullback (splitTorusToSpec k M) (splitTorusToSpec k M) ⟶ splitTorus k M :=
  (pullbackSpecIso k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)).hom ≫
    Spec.map (CommRingCat.ofHom (torusComul k M).toRingHom)

/-- Paper: Complete Proposition B.6.3.1, p. 617 (the map `c[q]`). The ring map
`χ^u ↦ c(u) χ^{q u}` of `k[M]` for `c ∈ T(k) = Hom(M, kˣ)`; its spectrum is the map
`x ↦ c · x^q` of the split torus `Spec k[M]`. For `c = 1` it is the power map `[q]`. -/
@[expose] def powerTranslateHom (q : ℕ) (c : Multiplicative M →* kˣ) :
    AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M :=
  AddMonoidAlgebra.lift k _ M
    { toFun := fun u ↦ AddMonoidAlgebra.single (q • Multiplicative.toAdd u) ((c u : kˣ) : k)
      map_one' := by
        simp only [toAdd_one, smul_zero, map_one, Units.val_one]
        exact rfl
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, smul_add, AddMonoidAlgebra.single_mul_single, map_mul,
          Units.val_mul] }

/-- Paper: Complete Proposition B.6.3.1, p. 617. Characterizing lemma: `c[q]` sends the character
`χ^u` to `c(u) χ^{q u}`. -/
theorem powerTranslateHom_single (q : ℕ) (c : Multiplicative M →* kˣ) (u : M) :
    powerTranslateHom k M q c (AddMonoidAlgebra.single u (1 : k)) =
      AddMonoidAlgebra.single (q • u) ((c (Multiplicative.ofAdd u) : kˣ) : k) := by
  simp [powerTranslateHom, AddMonoidAlgebra.lift_single]

/-- Paper: Complete §B.6.2, p. 617. Characterizing lemma: the coaction of `χ^u` is
`χ^u ⊗ χ^u`. -/
theorem torusComul_single (u : M) :
    torusComul k M (AddMonoidAlgebra.single u (1 : k)) =
      AddMonoidAlgebra.single u (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single u (1 : k) := by
  simp [torusComul, AddMonoidAlgebra.lift_single]

end Torus

section TorusEmbeddingSection

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M]

/-- Paper: Complete §B.6.2, p. 617 ("`V` is toric and `T` is a dense torus of this toric
structure"). A torus embedding of the `k`-scheme `p : V ⟶ Spec k` with character lattice `M`:
an open immersion `ι : Spec k[M] ⟶ V` over `k` with dense image, such that the translation
action of the torus on itself extends to an action morphism `T ×_k V ⟶ V` over `k`.
Normality and irreducibility of `V`, which belong to the definition of a toric variety, are not
recorded: they are automatic for the smooth, geometrically connected generic fibres to which
this is applied. The unit and associativity axioms of the action hold automatically because they
hold on the dense open `T`, and `V` is separated and reduced. -/
structure TorusEmbedding [Module.Free ℤ M] [Module.Finite ℤ M]
    (V : Scheme.{u}) (p : V ⟶ Spec (CommRingCat.of k)) where
  /-- The open dense torus. -/
  ι : splitTorus k M ⟶ V
  /-- `ι` is a morphism over `Spec k`. -/
  ι_comp : ι ≫ p = splitTorusToSpec k M
  /-- `ι` is an open immersion. -/
  isOpenImmersion : IsOpenImmersion ι
  /-- The image of `ι` is dense. -/
  dense : Dense (Set.range ι.base)
  /-- The action of `T` on itself by translation extends to an action `T ×_k V ⟶ V`. -/
  extends_action : ∃ act : pullback (splitTorusToSpec k M) p ⟶ V,
    act ≫ p = pullback.fst (splitTorusToSpec k M) p ≫ splitTorusToSpec k M ∧
    pullback.map (splitTorusToSpec k M) (splitTorusToSpec k M)
        (splitTorusToSpec k M) p (𝟙 (splitTorus k M)) ι (𝟙 (Spec (CommRingCat.of k)))
        (by rw [Category.id_comp, Category.comp_id])
        (by rw [Category.comp_id, ι_comp]) ≫ act = torusMulMap k M ≫ ι

variable {k M}

/-- Paper: Complete Theorem B.6.2.1, p. 616 ("`T` is mapped into itself by every `ψ_v`").
The endomorphism `f` of `V` maps the open torus of the embedding `τ` into itself: `f ∘ ι`
factors through `ι`. As `ι` is an open immersion this is equivalent to `f(T) ⊆ T`. -/
@[expose] def TorusEmbedding.Stable {V : Scheme.{u}} {p : V ⟶ Spec (CommRingCat.of k)}
    (τ : TorusEmbedding k M V p) (f : V ⟶ V) : Prop :=
  ∃ φ : splitTorus k M ⟶ splitTorus k M, φ ≫ τ.ι = τ.ι ≫ f

/-- Paper: Complete Theorem B.6.2.1, p. 616. Characterizing lemma for `TorusEmbedding.Stable`. -/
theorem TorusEmbedding.stable_def {V : Scheme.{u}} {p : V ⟶ Spec (CommRingCat.of k)}
    (τ : TorusEmbedding k M V p) (f : V ⟶ V) :
    τ.Stable f ↔ ∃ φ : splitTorus k M ⟶ splitTorus k M, φ ≫ τ.ι = τ.ι ≫ f := by
  rfl

/-- Paper: Complete §B.6.2, p. 617. Non-vacuity of `TorusEmbedding`: the split torus is a torus
embedding into itself (with `ι = 𝟙`), so the structure is inhabited and does not collapse. -/
theorem nonempty_torusEmbedding_self :
    Nonempty (TorusEmbedding k M (splitTorus k M) (splitTorusToSpec k M)) := by
  refine ⟨{ ι := 𝟙 _, ι_comp := Category.id_comp _, isOpenImmersion := inferInstance,
            dense := by simp, extends_action := ?_ }⟩
  refine ⟨torusMulMap k M, ?_, ?_⟩
  · have h := pullbackSpecIso_hom_fst k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)
    have e : Spec.map (CommRingCat.ofHom (torusComul k M).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          AddMonoidAlgebra k M →+* AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k M)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext x
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [AlgHom.commutes]
      rfl
    exact (Category.assoc _ _ _).trans ((congrArg _ e).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)))
  · simp

end TorusEmbeddingSection

/-! ### Fibres of an `A`-scheme and the torus data -/

section Fibres

variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]

/-- Paper: Complete §B.6.2, p. 616. The structure morphism `𝒳_F ⟶ Spec F` of the generic fibre. -/
@[expose] def genericFibreπ (X : Scheme.{u}) [X.Over (specA F)] :
    genericFiber F X ⟶ Spec (CommRingCat.of F) :=
  pullback.snd (X ↘ specA F) (specFToSpecA F)

/-- Paper: Complete §B.4.1, p. 610. The structure morphism `V = 𝒳_{F̄} ⟶ Spec Ω` of the geometric
generic fibre. -/
@[expose] def geomFibreπ (X : Scheme.{u}) [X.Over (specA F)] :
    geomGenericFiber F Ω X ⟶ Spec (CommRingCat.of Ω) :=
  pullback.snd (X ↘ specA F) (specOmegaToSpecA F Ω)

/-- Paper: Complete §B.6.3, p. 617. The endomorphism induced on the generic fibre `𝒳_F` by an
`A`-endomorphism `ψ` of `𝒳`. -/
@[expose] def genericFibreEndo {X : Scheme.{u}} [X.Over (specA F)]
    (ψ : End (X.asOver (specA F))) : genericFiber F X ⟶ genericFiber F X :=
  pullback.map (X ↘ specA F) (specFToSpecA F) (X ↘ specA F) (specFToSpecA F)
    ψ.asHom.left (𝟙 (specF F)) (𝟙 (specA F))
    (by rw [Category.comp_id]; exact (Over.w ψ.asHom).symm)
    (by rw [Category.id_comp, Category.comp_id])

/-- Paper: Complete §B.6.3, p. 617. The projection `𝒳_{F̄} ⟶ 𝒳_F` from the geometric to the
rational generic fibre. -/
@[expose] def geomFibreToGenericFibre (X : Scheme.{u}) [X.Over (specA F)] :
    geomGenericFiber F Ω X ⟶ genericFiber F X :=
  pullback.lift (f := X ↘ specA F) (g := specFToSpecA F)
    (pullback.fst (X ↘ specA F) (specOmegaToSpecA F Ω))
    (pullback.snd (X ↘ specA F) (specOmegaToSpecA F Ω) ≫ specOmegaToSpecF F Ω)
    ((pullback.condition (f := X ↘ specA F) (g := specOmegaToSpecA F Ω)).trans
      (Category.assoc _ _ _).symm)

/-- Paper: Complete §B.6.3, p. 617. Extension of scalars `F[M] → Ω[M]`, `χ^u ↦ χ^u`. -/
@[expose] def torusBaseChange (M : Type u) [AddCommGroup M] :
    AddMonoidAlgebra F M →ₐ[F] AddMonoidAlgebra Ω M :=
  AddMonoidAlgebra.lift F _ M
    { toFun := fun u ↦ AddMonoidAlgebra.single (Multiplicative.toAdd u) (1 : Ω)
      map_one' := by
        simp only [toAdd_one]
        exact rfl
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, AddMonoidAlgebra.single_mul_single, mul_one] }

/-- Paper: Complete §B.6.3, p. 617. The base change of the character-lattice torus is
`Spec Ω[M] ⟶ Spec F[M]`. -/
@[expose] def torusBaseChangeSpec (M : Type u) [AddCommGroup M] :
    splitTorus Ω M ⟶ splitTorus F M :=
  Spec.map (CommRingCat.ofHom (torusBaseChange F Ω M).toRingHom)

/-- Paper: Complete §B.6.3, p. 617 ("split toric generic fibre `X_Σ/F`"). A split toric structure
on the generic fibre `𝒳_F` with character lattice `M`: a torus embedding of `𝒳_F` over `F`, and
the torus embedding of `V = 𝒳_{F̄}` over `Ω` obtained from it by extension of scalars
(compatibility: `ι_Ω` followed by `𝒳_{F̄} ⟶ 𝒳_F` equals `Spec Ω[M] ⟶ Spec F[M]` followed by
`ι_F`, which determines `ι_Ω` since `𝒳_{F̄} = 𝒳_F ×_F Ω`). -/
structure SplitToricStructure (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (X : Scheme.{u}) [X.Over (specA F)] where
  /-- The torus embedding over `F`. -/
  rat : TorusEmbedding F M (genericFiber F X) (genericFibreπ F X)
  /-- The torus embedding of the geometric generic fibre over `Ω`. -/
  geom : TorusEmbedding Ω M (geomGenericFiber F Ω X) (geomFibreπ F Ω X)
  /-- Compatibility of the two embeddings. -/
  compat : geom.ι ≫ geomFibreToGenericFibre F Ω X = torusBaseChangeSpec F Ω M ≫ rat.ι

/-- Paper: Complete Theorem B.6.2.1, p. 616 (hypothesis). The geometric generic fibre `V = 𝒳_{F̄}`
is toric and some dense torus `T` of this toric structure is mapped into itself by every `ψ_v`,
`v` a finite prime of `F`. -/
@[expose] def HasCommonInvariantTorus (X : FullLambdaScheme F) : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module.Free ℤ M) (_ : Module.Finite ℤ M)
    (τ : TorusEmbedding Ω M (geomGenericFiber F Ω X.scheme) (geomFibreπ F Ω X.scheme)),
    ∀ v : HeightOneSpectrum (𝓞 F),
      τ.Stable (geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal v)))

/-- Paper: Complete Theorem B.6.2.1, p. 616. Characterizing lemma for `HasCommonInvariantTorus`. -/
theorem hasCommonInvariantTorus_def (X : FullLambdaScheme F) :
    HasCommonInvariantTorus F Ω X ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module.Free ℤ M) (_ : Module.Finite ℤ M)
        (τ : TorusEmbedding Ω M (geomGenericFiber F Ω X.scheme) (geomFibreπ F Ω X.scheme)),
        ∀ v : HeightOneSpectrum (𝓞 F),
          τ.Stable (geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal v))) := by
  rfl

/-- Paper: Complete Proposition B.6.3.1, p. 617. A split toric structure whose torus is preserved
by every `ψ_w` gives a common invariant torus in the sense of Theorem B.6.2.1. -/
theorem hasCommonInvariantTorus_of_splitToric (X : FullLambdaScheme F)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (S : SplitToricStructure F Ω M X.scheme)
    (h : ∀ w : HeightOneSpectrum (𝓞 F),
      S.geom.Stable (geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal w)))) :
    HasCommonInvariantTorus F Ω X :=
  ⟨M, inferInstance, inferInstance, inferInstance, S.geom, h⟩

end Fibres

/-! ### Divisors on the geometric generic fibre -/

section Divisors

open AlgebraicCycle

variable {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V]

/-- Paper: Complete Proposition B.6.3.1, p. 617 ("complete linear system"). Linear equivalence
of Weil divisors on the integral locally Noetherian scheme `V`: `D` and `E` are Weil divisors
(supported in codimension one, so coefficients away from codimension one are not tested) and
`E = D + div(f)` for a nonzero rational function `f`, where `div(f)` has coefficient `ord_z(f)` at
each codimension-one point `z`. -/
@[expose] def LinearlyEquivalent (D E : AlgebraicCycle V ℤ) : Prop :=
  IsWeilDivisor D ∧ IsWeilDivisor E ∧
    ∃ f : V.functionField, f ≠ 0 ∧ ∀ z : V, Order.coheight z = 1 → E z = D z + Scheme.ord f z

/-- Paper: Complete Proposition B.6.3.1, p. 617. Characterizing lemma for `LinearlyEquivalent`. -/
theorem linearlyEquivalent_def (D E : AlgebraicCycle V ℤ) :
    LinearlyEquivalent D E ↔
      IsWeilDivisor D ∧ IsWeilDivisor E ∧
        ∃ f : V.functionField, f ≠ 0 ∧
          ∀ z : V, Order.coheight z = 1 → E z = D z + Scheme.ord f z := by
  rfl

/-- Paper: Complete Proposition B.6.3.1, p. 617 ("`qD_i` is the sole effective divisor in its
geometric complete linear system"). `D` is an effective Weil divisor and every effective Weil
divisor `E` linearly equivalent to `D` equals `D`. In terms of the complete linear system `|D|`, this says that `|D| = {D}`, i.e.
`H⁰(V, 𝒪(D))` is one-dimensional. -/
@[expose] def IsRigidDivisor (D : AlgebraicCycle V ℤ) : Prop :=
  IsWeilDivisor D ∧ (∀ z, 0 ≤ D z) ∧ ∀ E : AlgebraicCycle V ℤ, IsWeilDivisor E → (∀ z, 0 ≤ E z) → LinearlyEquivalent D E → E = D

/-- Paper: Complete Proposition B.6.3.1, p. 617. Characterizing lemma for `IsRigidDivisor`. -/
theorem isRigidDivisor_def (D : AlgebraicCycle V ℤ) :
    IsRigidDivisor D ↔
      IsWeilDivisor D ∧ (∀ z, 0 ≤ D z) ∧
        ∀ E : AlgebraicCycle V ℤ, IsWeilDivisor E → (∀ z, 0 ≤ E z) → LinearlyEquivalent D E →
          E = D := by
  rfl

/-- Paper: Complete Proposition B.6.3.1, p. 617. The prime divisor with generic point `z`, as the
algebraic cycle with coefficient `1` at `z` and `0` elsewhere. -/
@[expose] def primeDivisor (z : V) : AlgebraicCycle V ℤ :=
  @Function.locallyFinsuppWithin.single V _ ℤ (Classical.decEq V) _ z 1

/-- Paper: Complete Proposition B.6.3.1, p. 617. For `z` of codimension one the cycle
`primeDivisor z` is a Weil divisor. -/
theorem isWeilDivisor_primeDivisor {z : V} (hz : Order.coheight z = 1) :
    IsWeilDivisor (primeDivisor z) := by
  classical
  exact isWeilDivisor_single hz 1

/-- Paper: Complete Proposition B.6.3.1, p. 617. The prime divisor `D_z` as an element of the
group of Weil divisors. -/
@[expose] def primeWeilDivisor (z : V) (hz : Order.coheight z = 1) : weilDivisors V ℤ :=
  ⟨primeDivisor z, isWeilDivisor_primeDivisor hz⟩

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {p : V ⟶ Spec (CommRingCat.of k)}

/-- Paper: Complete Proposition B.6.3.1, p. 617 ("the invariant prime divisors `D_1, …, D_s`
in the complement of `T`"). The points `z` of `V` of codimension one outside the open torus of
`τ`: the generic points of the torus-invariant prime divisors. -/
@[expose] def TorusEmbedding.IsBoundaryPrimeDivisor (τ : TorusEmbedding k M V p) (z : V) : Prop :=
  Order.coheight z = 1 ∧ z ∉ Set.range τ.ι.base

/-- Paper: Complete Proposition B.6.3.1, p. 617. Characterizing lemma for
`TorusEmbedding.IsBoundaryPrimeDivisor`. -/
theorem TorusEmbedding.isBoundaryPrimeDivisor_def (τ : TorusEmbedding k M V p) (z : V) :
    τ.IsBoundaryPrimeDivisor z ↔ Order.coheight z = 1 ∧ z ∉ Set.range τ.ι.base := by
  rfl

end Divisors

/-! ### The field requirements of (Q1) -/

section Q1

variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
  [IsAlgClosure F Ω]

/-- Paper: Complete Theorem B.6.2.1, p. 616 ("the levelwise field requirement of (Q1)"). The
scheme `𝒳` meets the field requirement of `(Q1)` at the infinite part `S`: at every finite part
`I` the field generated by the points of the generic periodic ring is the ray class field
`F(𝔯 I)`. -/
@[expose] def LevelwiseFieldRequirementQ1 (X : FullLambdaScheme F)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : Prop :=
  ∀ I : (Ideal (𝓞 F))⁰,
    allPointField F (GenericPeriodicRing F X.lambda I S) Ω = rayClassField F Ω I S

/-- Paper: Complete Theorem B.6.2.1, p. 616. `(Q1)` holds for `(F, 𝔯)` exactly when some flat
separated finite-type full `Λ_A`-scheme meets the levelwise field requirement. -/
theorem questionQ1_iff_exists_levelwise (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    QuestionQ1 F Ω S ↔ ∃ X : FullLambdaScheme F, LevelwiseFieldRequirementQ1 F Ω X S := by
  rfl

/-- Paper: Complete Theorem B.6.2.1, p. 616. Non-vacuity of `LevelwiseFieldRequirementQ1`: over
`F = ℚ` with `S` all real places, the full `Λ`-scheme `𝔾_m` meets the levelwise field requirement
(this is the positive answer to `(Q1)` over `ℚ`, which follows from `gm_rational_questions_witness`
by unfolding `QuestionQ1`). -/
theorem levelwise_witness :
    ∃ X : FullLambdaScheme ℚ,
      LevelwiseFieldRequirementQ1 ℚ (AlgebraicClosure ℚ) X Set.univ :=
  gm_rational_questions_witness.1

end Q1

/-! ### Theorem B.6.2.1 -/

section

-- Properness makes the affinization surjective. Lift an Ω-point of the affine
-- scheme by taking a closed point of the fibre over Ω.
private theorem tfb354_lift {G : Scheme.{u}} {k Ω : Type u} [Field k] [Field Ω]
    [IsAlgClosed Ω] (p : G ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (φ : Γ(G, ⊤) ⟶ CommRingCat.of Ω) [Algebra k Ω]
    (h : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ φ =
      CommRingCat.ofHom (algebraMap k Ω)) :
    ∃ y : Spec (CommRingCat.of Ω) ⟶ G, y ≫ G.toSpecΓ = Spec.map φ ∧
      y ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
  have : CompactSpace G := (quasiCompact_iff_compactSpace p).mp inferInstance
  have : IsProper (G.toSpecΓ ≫ Spec.map p.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    infer_instance
  have : IsProper G.toSpecΓ := IsProper.of_comp _ (Spec.map p.appTop)
  let f := pullback.snd G.toSpecΓ (Spec.map φ)
  have : CompactSpace (pullback G.toSpecΓ (Spec.map φ) : Scheme.{u}) :=
    (quasiCompact_iff_compactSpace f).mp inferInstance
  obtain ⟨z, -⟩ := f.surjective (IsLocalRing.closedPoint Ω)
  obtain ⟨x, -, hx⟩ := isClosed_univ.exists_closed_singleton
    ⟨z, Set.mem_univ z⟩
  let y := pointOfClosedPoint f x hx ≫ pullback.fst G.toSpecΓ (Spec.map φ)
  have hy : y ≫ G.toSpecΓ = Spec.map φ := by
    dsimp only [y]
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      pointOfClosedPoint_comp f x hx, Category.id_comp]
  refine ⟨y, hy, ?_⟩
  rw [← h, Spec.map_comp, Spec.map_comp, ← hy, Category.assoc (y ≫ G.toSpecΓ),
    Category.assoc y G.toSpecΓ, ← Scheme.toSpecΓ_naturality_assoc p,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

-- A monomorphism into X does not enlarge the field of definition.
private theorem tfb354_values {X G : Scheme.{u}} [X.Over (specA F)] (m : G ⟶ X) [Mono m]
    (y : Spec (CommRingCat.of Ω) ⟶ G) (x : GeomPoint F Ω X) (hy : y ≫ m = x.val)
    (φ : Γ(G, ⊤) ⟶ CommRingCat.of Ω) (hφ : y ≫ G.toSpecΓ = Spec.map φ)
    (b : Γ(G, ⊤)) : φ.hom b ∈ geomPointField F x := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (geomPointField F x)]
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro σ hσ
  let s : CommRingCat.of Ω ⟶ CommRingCat.of Ω := CommRingCat.ofHom σ.toRingEquiv.toRingHom
  have hfix : Spec.map s ≫ x.val = x.val := by
    let e := Scheme.SpecToEquivOfField Ω X x.val
    have he : Spec.map e.2 ≫ X.fromSpecResidueField e.1 = x.val :=
      (Scheme.SpecToEquivOfField Ω X).symm_apply_apply x.val
    have hc : e.2 ≫ s = e.2 := CommRingCat.hom_ext (RingHom.ext fun a ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ (IntermediateField.subset_adjoin F _
        ⟨a, rfl⟩))
    rw [← he, ← Category.assoc, ← Spec.map_comp, hc]
  have hfixy : Spec.map s ≫ y = y := (cancel_mono m).mp (by rw [Category.assoc, hy, hfix])
  have h : φ ≫ s = φ := Spec.map_injective (by
    rw [Spec.map_comp, ← hφ, ← Category.assoc, hfixy])
  exact congrArg (fun f ↦ f.hom b) h

private theorem tfb354_allPointField_le (X : SmoothProjectiveFullLambdaScheme F)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    allPointField F (GenericPeriodicRing F X.lambda I S) Ω ≤ periodicField F Ω X.lambda := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  let P := periodicLocus F X.lambda I S
  let ι := periodicLocusι F X.lambda I S
  have : IsClosedImmersion ι :=
    inferInstanceAs (IsClosedImmersion (periodicIdealSheaf F X.lambda I S).subschemeι)
  have : IsProper (X.scheme ↘ specA F) := SmoothProjectiveFullLambdaScheme.isProper F X
  have : IsProper (P ↘ specA F) := inferInstanceAs (IsProper (ι ≫ (X.scheme ↘ specA F)))
  have : Epi (CommRingCat.ofHom (algebraMap (𝓞 F) F)) := IsLocalization.epi (𝓞 F)⁰ F
  have : Mono (specFToSpecA F) :=
    inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) F)).op))
  let p := pullback.snd (P ↘ specA F) (specFToSpecA F)
  let j := pullback.fst (P ↘ specA F) (specFToSpecA F)
  refine iSup_le fun φ ↦ ?_
  let g : Γ(genericFiber F P, ⊤) ⟶ CommRingCat.of Ω := CommRingCat.ofHom φ.toRingHom
  have hp : IsProper p := (inferInstance : MorphismProperty.IsStableUnderBaseChange
    @IsProper).of_isPullback (IsPullback.of_hasPullback _ _) ‹IsProper (P ↘ specA F)›
  obtain ⟨y, hy, hbase⟩ := @tfb354_lift _ F Ω _ _ _ p hp g _
    (CommRingCat.hom_ext (RingHom.ext fun a ↦ φ.commutes a))
  have hz : (y ≫ j) ≫ (P ↘ specA F) = specOmegaToSpecA F Ω :=
    (Category.assoc y j _).trans ((congrArg (y ≫ ·) (pullback.condition
      (f := P ↘ specA F) (g := specFToSpecA F))).trans
        ((Category.assoc y p (specFToSpecA F)).symm.trans (congrArg (· ≫ specFToSpecA F) hbase)))
  let x : GeomPoint F Ω X.scheme := ⟨(y ≫ j) ≫ ι, (Category.assoc (y ≫ j) ι (X.scheme ↘ specA F)).trans hz⟩
  have hx : x ∈ periodicGeomPoints F Ω X.lambda I S := ⟨⟨y ≫ j, hz⟩, rfl⟩
  have hle : geomPointField F x ≤ periodicFieldAt F Ω X.lambda I S :=
    le_iSup₂ (f := fun (z : GeomPoint F Ω X.scheme)
      (_ : z ∈ periodicGeomPoints F Ω X.lambda I S) ↦ geomPointField F z) x hx
  refine le_trans ?_ (hle.trans (le_iSup₂ (f := periodicFieldAt F Ω X.lambda) I S))
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨b, rfl⟩
  have : Mono j := pullback.fst_of_mono
  exact tfb354_values (F := F) (Ω := Ω) (j ≫ ι) y x (Category.assoc y j ι).symm g hy b

private theorem tfb354_unramified (K : IntermediateField F Ω) [IsGalois F K]
    (hs : SplitsAtRealPlaces F Ω K) (τ : InfinitePlace F) (hr : τ.IsReal) :
    τ.IsUnramifiedIn K := by
  obtain ⟨ρ, hρ⟩ := hs (InfinitePlace.embedding_of_isReal hr)
  let w := InfinitePlace.mk (Complex.ofRealHom.comp ρ)
  have hw : w.IsReal := InfinitePlace.isReal_mk_iff.mpr
    (ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun _ ↦ Complex.conj_ofReal _))
  have he : w.comap (algebraMap F K) = τ := by
    have hc : (Complex.ofRealHom.comp ρ).comp (algebraMap F K) = τ.embedding := by
      rw [RingHom.comp_assoc, hρ]
      exact RingHom.ext (InfinitePlace.embedding_of_isReal_apply hr)
    rw [InfinitePlace.comap_mk, hc, InfinitePlace.mk_embedding]
  rw [← he, InfinitePlace.isUnramifiedIn_comap]
  exact InfinitePlace.isUnramified_iff.mpr (Or.inl hw)

end

section

private theorem tfb354_trivialTorus (k : Type u) [Field k] (M : Type u)
    [AddCommGroup M] [Subsingleton M] :
    IsIso (splitTorusToSpec k M) := by
  let e := (AddMonoidAlgebra.uniqueAlgEquiv k (A := k) M).symm
  have he : algebraMap k (AddMonoidAlgebra k M) = e.toRingEquiv.toRingHom :=
    RingHom.ext fun x ↦ (e.commutes x).symm
  rw [splitTorusToSpec, he]
  exact (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).isIso_hom

private theorem tfb354_torusOfIso {k : Type u} [Field k] (M : Type u)
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [Subsingleton M]
    {V : Scheme.{u}} (p : V ⟶ Spec (CommRingCat.of k)) [IsIso p] :
    ∃ τ : TorusEmbedding k M V p, ∀ f : V ⟶ V, τ.Stable f := by
  let t := splitTorusToSpec k M
  have : IsIso t := tfb354_trivialTorus k M
  let i := t ≫ inv p
  have hi : i ≫ p = t := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hm : torusMulMap k M ≫ t = pullback.fst t t ≫ t := by
    obtain ⟨τ⟩ := nonempty_torusEmbedding_self (k := k) (M := M)
    obtain ⟨a, ha, hact⟩ := τ.extends_action
    have h := congrArg (· ≫ splitTorusToSpec k M) hact
    simp only [Category.assoc, ha, τ.ι_comp, pullback.map, pullback.lift_fst_assoc,
      Category.id_comp] at h
    exact h.symm
  refine ⟨{ ι := i, ι_comp := hi, isOpenImmersion := inferInstance,
            dense := ?_, extends_action := ?_ }, fun f ↦ ⟨i ≫ f ≫ inv i, ?_⟩⟩
  · exact i.surjective.denseRange
  · refine ⟨pullback.fst t p ≫ i, by rw [Category.assoc, hi], ?_⟩
    apply (cancel_mono p).mp
    simp only [Category.assoc, hi, hm]
    simp only [t, pullback.map, pullback.lift_fst_assoc, Category.comp_id]
  · simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem tfb354_projectiveIso {V S : Scheme.{u}} [IsAffine S]
    (p : V ⟶ S) [IsIso p] : IsProjective p := by
  obtain ⟨n, i, hi, h⟩ :=
    Stacks.FiniteMorphismProjective.isHProjective_of_isFinite_of_isAffine p
  exact AlgebraicGeometry.IsProjectiveMorphism.isProjective ⟨n, i, hi, h⟩

end

/-! ### The two charts of the projective-line witness

Use the same pair of formulas on the polynomial charts for the lifts and the action.
On the first chart the substitution is `t ↦ d t^q`. Inverting the chart parameter
forces the substitution with `d⁻¹` on the other chart. Taking `d = 1` gives the norm
powers. Over the Laurent ring, taking `q = 1` and the universal unit for `d` gives
the action of the multiplicative group. -/

section ProjectiveLine

open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.AlgebraicGeometry.ProjBaseChange
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type) [CommRing R]

-- Adapted from the chart computations in StacksFrontier.AlgebraicGeometry.Scheme.Glueing
-- (ProjectiveLineProjModel and ProjectiveLineChartMorphisms). Here we need the formulas
-- for the actual Proj chart inclusions used by isP1.
private def projectiveLineOverlapInverseCoordinate (k : Type) [CommRing k] :
    Polynomial k →ₐ[k] LaurentPolynomial k :=
  Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial k)

private theorem lineSpecComp {A B C : Type} [CommRing A] [CommRing B]
    [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

private def projectiveLineProjChartVar (i : Fin (1 + 1)) : {j : Fin (1 + 1) // j ≠ i} :=
  ⟨i.rev, by fin_cases i <;> decide⟩

private theorem eq_projectiveLineProjChartVar (i : Fin (1 + 1)) (j : {j : Fin (1 + 1) // j ≠ i}) :
    j = projectiveLineProjChartVar i := by
  obtain ⟨j, hj⟩ := j
  exact Subtype.ext (by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hj)

private def projectiveLineProjChartVarEquiv (i : Fin (1 + 1)) :
    Polynomial R ≃+* MvPolynomial {j : Fin (1 + 1) // j ≠ i} R :=
  RingEquiv.ofRingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (projectiveLineProjChartVar i)))
    (MvPolynomial.eval₂Hom Polynomial.C fun _ ↦ Polynomial.X)
    (MvPolynomial.ringHom_ext (fun r ↦ by simp) fun j ↦ by
      rw [eq_projectiveLineProjChartVar i j]; simp)
    (Polynomial.ringHom_ext (fun r ↦ by simp) (by simp))

private def projectiveLineProjChartRingEquiv (i : Fin (1 + 1)) :
    Polynomial R ≃+* Away (polyGrading R 1) (MvPolynomial.X i) :=
  (projectiveLineProjChartVarEquiv R i).trans (chartEquiv R 1 i)

@[local simp]
private theorem projectiveLineProjChartRingEquiv_C (i : Fin (1 + 1)) (r : R) :
    projectiveLineProjChartRingEquiv R i (Polynomial.C r) = coeffToAway R 1 i r := by
  simp [projectiveLineProjChartRingEquiv, projectiveLineProjChartVarEquiv]

@[local simp]
private theorem projectiveLineProjChartRingEquiv_X (i : Fin (1 + 1)) :
    projectiveLineProjChartRingEquiv R i Polynomial.X =
      chartCoord R 1 i (projectiveLineProjChartVar i) := by
  simp [projectiveLineProjChartRingEquiv, projectiveLineProjChartVarEquiv]

-- Restrict both affine charts to the overlap D₊(T₀ T₁).

private def projectiveLineProjOverlapElem : MvPolynomial (Fin (1 + 1)) R :=
  MvPolynomial.X 0 * MvPolynomial.X 1

private theorem projectiveLineProjOverlapElem_eq (i : Fin (1 + 1)) :
    projectiveLineProjOverlapElem R = MvPolynomial.X i * MvPolynomial.X i.rev := by
  fin_cases i
  · rfl
  · exact mul_comm _ _

private def projectiveLineProjChartToOverlap (i : Fin (1 + 1)) :
    Away (polyGrading R 1) (MvPolynomial.X i) →+*
      Away (polyGrading R 1) (projectiveLineProjOverlapElem R) :=
  awayMap (polyGrading R 1) (X_mem_one R 1 i.rev) (projectiveLineProjOverlapElem_eq R i)

private def projectiveLineProjDehomogenize : MvPolynomial (Fin (1 + 1)) R →+* LaurentPolynomial R :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C ![1, LaurentPolynomial.T 1]

@[local simp]
private theorem projectiveLineProjDehomogenize_X_zero :
    projectiveLineProjDehomogenize R (MvPolynomial.X 0) = 1 := by
  rw [projectiveLineProjDehomogenize, MvPolynomial.eval₂Hom_X']
  rfl

@[local simp]
private theorem projectiveLineProjDehomogenize_X_one :
    projectiveLineProjDehomogenize R (MvPolynomial.X 1) = LaurentPolynomial.T 1 := by
  rw [projectiveLineProjDehomogenize, MvPolynomial.eval₂Hom_X']
  rfl

private theorem projectiveLineProjDehomogenize_overlapElem_mul :
    projectiveLineProjDehomogenize R (projectiveLineProjOverlapElem R) *
      LaurentPolynomial.T (-1) = 1 := by
  rw [projectiveLineProjOverlapElem, map_mul, projectiveLineProjDehomogenize_X_zero,
    projectiveLineProjDehomogenize_X_one, one_mul, ← LaurentPolynomial.T_add]
  norm_num

private def projectiveLineProjOverlapToLaurent :
    Away (polyGrading R 1) (projectiveLineProjOverlapElem R) →+* LaurentPolynomial R :=
  (Localization.awayLift (projectiveLineProjDehomogenize R) _
    (isUnit_iff_exists_inv.mpr ⟨_, projectiveLineProjDehomogenize_overlapElem_mul R⟩)).comp
    (algebraMap _ (Localization.Away (projectiveLineProjOverlapElem R)))

@[local simp]
private theorem projectiveLineProjOverlapToLaurent_mk {d : ℕ}
    (hx : projectiveLineProjOverlapElem R ∈ polyGrading R 1 d) (n : ℕ)
    (a : MvPolynomial (Fin (1 + 1)) R) (ha : a ∈ polyGrading R 1 (n • d)) :
    projectiveLineProjOverlapToLaurent R (Away.mk _ hx n a ha) =
      projectiveLineProjDehomogenize R a * LaurentPolynomial.T (-1) ^ n := by
  rw [projectiveLineProjOverlapToLaurent, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  exact Localization.awayLift_mk _ _ _ _ (projectiveLineProjDehomogenize_overlapElem_mul R) n

private theorem projectiveLineProjOverlapToLaurent_chartToOverlap_chartCoord (i : Fin (1 + 1)) :
    projectiveLineProjOverlapToLaurent R (projectiveLineProjChartToOverlap R i
      (chartCoord R 1 i (projectiveLineProjChartVar i))) =
      projectiveLineProjDehomogenize R (MvPolynomial.X i.rev) ^ 2 * LaurentPolynomial.T (-1) := by
  simp only [chartCoord, projectiveLineProjChartToOverlap, awayMap_mk,
    projectiveLineProjOverlapToLaurent_mk]
  change projectiveLineProjDehomogenize R (MvPolynomial.X i.rev * MvPolynomial.X i.rev ^ 1) *
    LaurentPolynomial.T (-1) ^ 1 = _
  rw [map_mul, map_pow, pow_one, pow_one, sq]

private theorem projectiveLineProjOverlapToLaurent_comp_zero :
    ((projectiveLineProjOverlapToLaurent R).comp (projectiveLineProjChartToOverlap R 0)).comp
      (projectiveLineProjChartRingEquiv R 0).toRingHom = Polynomial.toLaurent := by
  refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
  · simp [coeffToAway_eq_mk, projectiveLineProjChartToOverlap, projectiveLineProjDehomogenize]
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      projectiveLineProjChartRingEquiv_X,
      projectiveLineProjOverlapToLaurent_chartToOverlap_chartCoord]
    change projectiveLineProjDehomogenize R (MvPolynomial.X 1) ^ 2 * _ = _
    rw [projectiveLineProjDehomogenize_X_one, Polynomial.toLaurent_X, sq, mul_assoc,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    norm_num

private theorem projectiveLineProjOverlapToLaurent_comp_one :
    ((projectiveLineProjOverlapToLaurent R).comp (projectiveLineProjChartToOverlap R 1)).comp
      (projectiveLineProjChartRingEquiv R 1).toRingHom =
      (projectiveLineOverlapInverseCoordinate R).toRingHom := by
  refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
  · simp [coeffToAway_eq_mk, projectiveLineProjChartToOverlap, projectiveLineProjDehomogenize,
      projectiveLineOverlapInverseCoordinate]
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      projectiveLineProjChartRingEquiv_X,
      projectiveLineProjOverlapToLaurent_chartToOverlap_chartCoord]
    change projectiveLineProjDehomogenize R (MvPolynomial.X 0) ^ 2 * _ = _
    simp [projectiveLineOverlapInverseCoordinate]

private theorem projectiveLineProjOverlapElem_mem : projectiveLineProjOverlapElem R ∈ polyGrading R 1 2 :=
  SetLike.mul_mem_graded (X_mem_one R 1 0) (X_mem_one R 1 1)

private def projectiveLineProjChart (i : Fin (1 + 1)) :
    Spec (.of (Polynomial R)) ⟶ Proj (polyGrading R 1) :=
  Spec.map (CommRingCat.ofHom (projectiveLineProjChartRingEquiv R i).symm.toRingHom) ≫
    Proj.awayι (polyGrading R 1) (MvPolynomial.X i) (X_mem_one R 1 i) Nat.one_pos

private theorem Spec_map_projectiveLineProjChartToOverlap_comp_awayι (i : Fin (1 + 1)) :
    Spec.map (CommRingCat.ofHom (projectiveLineProjChartToOverlap R i)) ≫
        Proj.awayι (polyGrading R 1) (MvPolynomial.X i) (X_mem_one R 1 i) Nat.one_pos =
      Proj.awayι (polyGrading R 1) (projectiveLineProjOverlapElem R)
        (projectiveLineProjOverlapElem_mem R) two_pos :=
  Proj.SpecMap_awayMap_awayι (polyGrading R 1) (X_mem_one R 1 i) Nat.one_pos
    (X_mem_one R 1 i.rev) (projectiveLineProjOverlapElem_eq R i)

private theorem projectiveLinePuncturedChart_comp_projectiveLineProjChart :
    Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := R))) ≫ projectiveLineProjChart R 0 =
      Spec.map (CommRingCat.ofHom (projectiveLineOverlapInverseCoordinate R).toRingHom) ≫
        projectiveLineProjChart R 1 := by
  have h (i : Fin (1 + 1)) (φ : Polynomial R →+* LaurentPolynomial R)
      (hφ : ((projectiveLineProjOverlapToLaurent R).comp
        (projectiveLineProjChartToOverlap R i)).comp
          (projectiveLineProjChartRingEquiv R i).toRingHom = φ) :
      Spec.map (CommRingCat.ofHom φ) ≫ projectiveLineProjChart R i =
        Spec.map (CommRingCat.ofHom (projectiveLineProjOverlapToLaurent R)) ≫
          Proj.awayι (polyGrading R 1) (projectiveLineProjOverlapElem R)
            (projectiveLineProjOverlapElem_mem R) two_pos := by
    have hφ' : φ.comp (projectiveLineProjChartRingEquiv R i).symm.toRingHom =
        (projectiveLineProjOverlapToLaurent R).comp (projectiveLineProjChartToOverlap R i) := by
      rw [← hφ]
      ext a
      simp
    rw [projectiveLineProjChart, ← Category.assoc, lineSpecComp, hφ',
      ← lineSpecComp, Category.assoc,
      Spec_map_projectiveLineProjChartToOverlap_comp_awayι]
  rw [h 0 _ (projectiveLineProjOverlapToLaurent_comp_zero R),
    h 1 _ (projectiveLineProjOverlapToLaurent_comp_one R)]

private theorem projectiveLineProjChart_comp_projToSpecCoeff (i : Fin (1 + 1)) :
    projectiveLineProjChart R i ≫ projToSpecCoeff R 1 =
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) := by
  rw [projectiveLineProjChart, projToSpecCoeff, Category.assoc, Proj.awayι_toSpecZero_assoc,
    lineSpecComp, lineSpecComp]
  congr 2
  refine RingHom.ext fun r ↦ (projectiveLineProjChartRingEquiv R i).injective ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply, projectiveLineProjChartRingEquiv_C, coeffToAway,
    HomogeneousLocalization.algebraMap_eq]
  congr 1
  exact Subtype.ext (DirectSum.decompose_of_mem_same _ (C_mem_zero R 1 r))

local notation "P(" A ")" => AlgebraicGeometry.Proj (polyGrading A 1)

local notation "sp(" a ")" => Spec.map (CommRingCat.ofHom a)
local notation "Cₚ" => Polynomial.C
local notation "Xₚ" => Polynomial.X

private theorem chartOpen (i : Fin 2) : IsOpenImmersion (projectiveLineProjChart R i) := by
  have : IsIso (sp((projectiveLineProjChartRingEquiv R i).symm.toRingHom)) :=
    (Scheme.Spec.mapIso (projectiveLineProjChartRingEquiv R i).symm.toCommRingCatIso.op).isIso_hom
  dsimp only [projectiveLineProjChart]
  infer_instance

private def lineCover : Scheme.OpenCover.{0} P(R) where
  I₀ := Fin 2
  X _ := Spec (.of (Polynomial R))
  f i := projectiveLineProjChart R i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, chartOpen R⟩
    obtain ⟨i, y, hy⟩ := (affineChartCover R 1).openCover.exists_eq x
    let e := Scheme.Spec.mapIso (projectiveLineProjChartRingEquiv R i).symm.toCommRingCatIso.op
    refine ⟨i, e.inv y, ?_⟩
    exact (Scheme.Hom.comp_apply e.inv (projectiveLineProjChart R i) y).symm.trans
      ((congrArg (fun f ↦ f y) (e.inv_hom_id_assoc ((affineChartCover R 1).openCover.f i))).trans hy)

private theorem lineExt {Y : Scheme.{0}} {f g : P(R) ⟶ Y}
    (h : ∀ i : Fin 2, projectiveLineProjChart R i ≫ f = projectiveLineProjChart R i ≫ g) : f = g :=
  (lineCover R).hom_ext f g h

private theorem lineProj : IsProjective (projToSpecCoeff R 1) :=
  IsProjectiveMorphism.isProjective ⟨1, projCompare R 1, inferInstance, projCompare_fst R 1⟩

private theorem lineDominant {T W C : Scheme.{u}} (t : T ⟶ W) (j : W ⟶ C)
    [IsOpenImmersion j] (h : IsDominant (t ≫ j)) : IsDominant t := by
  refine ⟨dense_iff_inter_open.mpr ?_⟩
  rintro U hU ⟨w, hw⟩
  obtain ⟨_, ⟨w', hw', rfl⟩, ⟨x, hx⟩⟩ := dense_iff_inter_open.mp h.denseRange _
    (j.isOpenEmbedding.isOpenMap U hU) ⟨j w, w, hw, rfl⟩
  have e : t x = w' := j.isOpenEmbedding.injective
    ((Scheme.Hom.comp_apply t j x).symm.trans hx)
  exact ⟨t x, e ▸ hw', x, rfl⟩

-- Agreement on the dense punctured line suffices by separatedness.
private theorem lineGlue [IsDomain R] (f : Fin 2 → (Spec (.of (Polynomial R)) ⟶ P(R)))
    (hs : ∀ i, f i ≫ projToSpecCoeff R 1 = projectiveLineProjChart R i ≫ projToSpecCoeff R 1)
    (ht : sp((Polynomial.toLaurent (R := R))) ≫ f 0 =
      sp((projectiveLineOverlapInverseCoordinate R).toRingHom) ≫ f 1) :
    ∃ g : P(R) ⟶ P(R), ∀ i, projectiveLineProjChart R i ≫ g = f i := by
  have := (lineProj R).isProper
  have h0 := chartOpen R 0
  have h1 := chartOpen R 1
  have key : pullback.fst (projectiveLineProjChart R 0) (projectiveLineProjChart R 1) ≫ f 0 =
      pullback.snd _ _ ≫ f 1 := by
    let t := pullback.lift (f := projectiveLineProjChart R 0) (g := projectiveLineProjChart R 1)
      _ _ (projectiveLinePuncturedChart_comp_projectiveLineProjChart R)
    have : IsReduced (pullback (projectiveLineProjChart R 0) (projectiveLineProjChart R 1)) :=
      isReduced_of_isOpenImmersion (pullback.fst _ _)
    have : IsDominant t := by
      apply lineDominant t (pullback.fst _ _)
      rw [pullback.lift_fst]
      exact ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
        (((RingHom.injective_iff_ker_eq_bot _).mp Polynomial.toLaurent_injective).le.trans bot_le)⟩
    refine ext_of_isDominant_of_isSeparated (projToSpecCoeff R 1) ?_ t ?_
    · rw [Category.assoc, Category.assoc, hs, hs, pullback.condition_assoc]
    · simp only [t, pullback.lift_fst_assoc, pullback.lift_snd_assoc, ht]
  have h (a b : Fin 2) : pullback.fst (projectiveLineProjChart R a) (projectiveLineProjChart R b) ≫ f a =
      pullback.snd _ _ ≫ f b := by
    fin_cases a <;> fin_cases b
    · exact congrArg (· ≫ f 0) ((cancel_mono (projectiveLineProjChart R 0)).mp pullback.condition)
    · exact key
    · rw [← cancel_epi (pullbackSymmetry _ _).hom]
      simpa using key.symm
    · exact congrArg (· ≫ f 1) ((cancel_mono (projectiveLineProjChart R 1)).mp pullback.condition)
  exact ⟨(lineCover R).glueMorphisms f h, (lineCover R).ι_glueMorphisms f h⟩

private def substLine (q : ℕ) (d : Rˣ) : Polynomial R →+* Polynomial R :=
  Polynomial.eval₂RingHom Cₚ (Cₚ (d : R) * Xₚ ^ q)

private theorem lineEndo [IsDomain R] (q : ℕ) (d : Rˣ) :
    ∃ g : P(R) ⟶ P(R), g ≫ projToSpecCoeff R 1 = projToSpecCoeff R 1 ∧
      ∀ i : Fin 2, projectiveLineProjChart R i ≫ g =
        sp(substLine R q (![d, d⁻¹] i)) ≫ projectiveLineProjChart R i := by
  let f (i : Fin 2) := sp(substLine R q (![d, d⁻¹] i)) ≫ projectiveLineProjChart R i
  have hs (i : Fin 2) : f i ≫ projToSpecCoeff R 1 = projectiveLineProjChart R i ≫ projToSpecCoeff R 1 := by
    dsimp only [f]
    rw [Category.assoc, projectiveLineProjChart_comp_projToSpecCoeff, lineSpecComp]
    congr 2
    exact RingHom.ext fun r ↦ by simp [substLine]
  refine (lineGlue R f hs ?_).imp fun g hg ↦ ⟨lineExt R fun i ↦ by
    rw [← Category.assoc, hg, hs], hg⟩
  let u : (LaurentPolynomial R)ˣ := Units.map LaurentPolynomial.C.toMonoidHom d *
    (⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by rw [← LaurentPolynomial.T_add]; simp,
      by rw [← LaurentPolynomial.T_add]; simp⟩ : (LaurentPolynomial R)ˣ) ^ q
  let e := LaurentPolynomial.eval₂ (LaurentPolynomial.C : R →+* LaurentPolynomial R) u
  have h0 : Polynomial.toLaurent.comp (substLine R q d) = e.comp Polynomial.toLaurent := by
    refine Polynomial.ringHom_ext (fun r ↦ by simp [e, substLine]) ?_
    simp [substLine, e, u]
  have h1 : (projectiveLineOverlapInverseCoordinate R).toRingHom.comp (substLine R q d⁻¹) =
      e.comp (projectiveLineOverlapInverseCoordinate R).toRingHom := by
    refine Polynomial.ringHom_ext (fun r ↦ by simp [e, substLine,
      projectiveLineOverlapInverseCoordinate, ← LaurentPolynomial.C_eq_algebraMap]) ?_
    have hu := LaurentPolynomial.eval₂_T_neg_n LaurentPolynomial.C u 1
    simp only [Nat.cast_one, pow_one] at hu
    simp only [RingHom.comp_apply, substLine, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, projectiveLineOverlapInverseCoordinate,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← LaurentPolynomial.C_eq_algebraMap,
      e, hu]
    dsimp only [u]
    rw [mul_inv, ← inv_pow, ← map_inv, Units.val_mul, Units.val_pow_eq_pow_val]; rfl
  dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Category.assoc, ← Category.assoc, lineSpecComp, lineSpecComp, h0, h1, ← lineSpecComp, ← lineSpecComp,
    Category.assoc, Category.assoc, projectiveLinePuncturedChart_comp_projectiveLineProjChart]

variable {R} {S : Type} [CommRing S] (c : R →+* S)
private def lineMap : P(S) ⟶ P(R) :=
  Proj.map (coeffGradedHom R 1 c) (irrelevant_le_map_coeffGradedHom R 1 c)

private theorem chartPb (i : Fin 2) :
    IsPullback ((affineChartCover S 1).openCover.f i) (sp(chartBaseChange R 1 c i))
      (lineMap c) ((affineChartCover R 1).openCover.f i) :=
  isPullback_awayι_projMap (polyGrading R 1) (polyGrading S 1)
    (coeffGradedHom R 1 c) (irrelevant_le_map_coeffGradedHom R 1 c) Nat.one_pos
    (X_mem_one R 1 i) (X_mem_one S 1 i) (by simp) (chartBaseChange R 1 c i)
    fun k a ha ha' ↦ chartBaseChange_mk R 1 c i k a ha ha'

-- The standard chart squares are pullbacks, so Proj commutes with this base change.
private theorem linePb :
    IsPullback (lineMap c) (projToSpecCoeff S 1) (projToSpecCoeff R 1) (sp(c)) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (affineChartCover R 1).openCover fun i ↦ ?_
  have H := chartPb c i
  have h := (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_chartBaseChange c 1 i)).flip
  have hS : (affineChartCover S 1).openCover.f i ≫ projToSpecCoeff S 1 =
      sp(coeffToAway S 1 i) := awayι_comp_projToSpecCoeff S 1 i
  have hR : (affineChartCover R 1).openCover.f i ≫ projToSpecCoeff R 1 =
      sp(coeffToAway R 1 i) := awayι_comp_projToSpecCoeff R 1 i
  refine h.of_iso H.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
  · exact (Category.comp_id _).trans H.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans (hS.symm.trans
      (H.isoPullback_hom_fst_assoc (projToSpecCoeff S 1)).symm)
  · exact (Category.comp_id _).trans (hR.symm.trans (Category.id_comp _).symm)

private theorem lineMapChart (i : Fin 2) :
    projectiveLineProjChart S i ≫ lineMap c = sp(Polynomial.mapRingHom c) ≫ projectiveLineProjChart R i := by
  have h : (projectiveLineProjChartRingEquiv S i).symm.toRingHom.comp
      (chartBaseChange R 1 c i) = (Polynomial.mapRingHom c).comp
        (projectiveLineProjChartRingEquiv R i).symm.toRingHom := by
    suffices (chartBaseChange R 1 c i).comp (projectiveLineProjChartRingEquiv R i).toRingHom =
        (projectiveLineProjChartRingEquiv S i).toRingHom.comp (Polynomial.mapRingHom c) by
      apply RingHom.ext
      intro a
      obtain ⟨b, rfl⟩ := (projectiveLineProjChartRingEquiv R i).surjective a
      apply (projectiveLineProjChartRingEquiv S i).injective
      simpa using RingHom.congr_fun this b
    exact Polynomial.ringHom_ext (fun r ↦ by simp [chartBaseChange_coeffToAway])
      (by simp [chartBaseChange_chartCoord])
  have hw := (chartPb c i).w
  rw [affineChartCover_openCover_f, affineChartCover_openCover_f] at hw
  let a := (projectiveLineProjChartRingEquiv S i).symm.toRingHom
  let b := (projectiveLineProjChartRingEquiv R i).symm.toRingHom
  let u := (affineChartCover R 1).openCover.f i
  let v := (affineChartCover S 1).openCover.f i
  have hw' : v ≫ lineMap c = sp(chartBaseChange R 1 c i) ≫ u := hw
  have hc : sp(a) ≫ sp(chartBaseChange R 1 c i) = sp(Polynomial.mapRingHom c) ≫ sp(b) :=
    (lineSpecComp _ _).trans ((congrArg (fun f ↦ sp(f)) h).trans (lineSpecComp _ _).symm)
  exact (Category.assoc (sp(a)) v _).trans ((congrArg (sp(a) ≫ ·) hw').trans
    ((Category.assoc _ _ u).symm.trans ((congrArg (· ≫ u) hc).trans (Category.assoc _ _ _))))

private theorem lineConn (R : Type) [CommRing R] : GeometricallyConnected (projToSpecCoeff R 1) := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  let e := (linePb φ.hom).isoIsPullback _ _ h
  exact (show ObjectProperty Scheme from fun W ↦ ConnectedSpace W).prop_of_iso e inferInstance

private theorem linePower (R : Type) [CommRing R] [IsDomain R] :
    ∃ g : ℕ → (P(R) ⟶ P(R)), (∀ q, g q ≫ projToSpecCoeff R 1 = projToSpecCoeff R 1) ∧
      (∀ q i, projectiveLineProjChart R i ≫ g q = sp(substLine R q 1) ≫ projectiveLineProjChart R i) ∧
      g 1 = 𝟙 _ ∧ ∀ a b, g (a * b) = g b ≫ g a := by
  choose g h using fun q ↦ lineEndo R q 1
  have hc (q i) : projectiveLineProjChart R i ≫ g q =
      sp(substLine R q 1) ≫ projectiveLineProjChart R i := by
    rw [(h q).2]
    fin_cases i <;> simp
  refine ⟨g, fun q ↦ (h q).1, hc, lineExt R fun i ↦ ?_, fun a b ↦ lineExt R fun i ↦ ?_⟩
  · have he : substLine R 1 1 = RingHom.id _ :=
      Polynomial.ringHom_ext (fun r ↦ by simp [substLine]) (by simp [substLine])
    rw [hc, he, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id]
  · have he : (substLine R b 1).comp (substLine R a 1) = substLine R (a * b) 1 := by
      refine Polynomial.ringHom_ext (fun r ↦ by simp [substLine]) ?_
      simp [substLine, ← pow_mul, mul_comm]
    rw [hc, ← Category.assoc, hc, Category.assoc, hc, ← Category.assoc, lineSpecComp, he]

-- Specialize the Frobenius argument of Toricity.lean to the polynomial charts.
section

/-- The power Frobenius commutes with morphisms between schemes on which it exists. -/
private theorem line_frob_natural {X Y : Scheme.{0}} {q : ℕ}
    {f : X ⟶ X} {g : Y ⟶ Y} (hf : IsPowerFrobenius q f) (hg : IsPowerFrobenius q g)
    (h : X ⟶ Y) : f ≫ h = h ≫ g := by
  obtain ⟨hf, hfApp⟩ := hf
  obtain ⟨hg, hgApp⟩ := hg
  have hbase : (f ≫ h).base = (h ≫ g).base := by
    apply TopCat.ext
    intro x
    exact (Scheme.Hom.comp_apply f h x).trans
      ((congrArg h (hf x)).trans ((hg (h x)).symm.trans (Scheme.Hom.comp_apply h g x).symm))
  apply Scheme.Hom.ext hbase
  intro U
  let V := (h ≫ g) ⁻¹ᵁ U
  have e : V = h ⁻¹ᵁ U := by
    ext x
    change (h ≫ g) x ∈ U ↔ h x ∈ U
    rw [Scheme.Hom.comp_apply, hg]
  have hv : V ≤ h ⁻¹ᵁ U := e.le
  have hfV : V ≤ f ⁻¹ᵁ V := fun x hx ↦ show f x ∈ V by rw [hf]; exact hx
  have hgU : U ≤ g ⁻¹ᵁ U := fun x hx ↦ show g x ∈ U by rw [hg]; exact hx
  have preEq : V = (f ≫ h) ⁻¹ᵁ U :=
    congrArg (fun b : (X : TopCat) ⟶ (Y : TopCat) ↦ (TopologicalSpace.Opens.map b).obj U)
      hbase.symm
  have hleft := Scheme.Hom.appLE_comp_appLE f h U V V hv hfV
  have hright := Scheme.Hom.appLE_comp_appLE h g U U V hgU hv
  have heq : (f ≫ h).appLE U V preEq.le = (h ≫ g).appLE U V le_rfl := by
    rw [← hleft, ← hright]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hfApp, hgApp, map_pow]
  rw [← Scheme.Hom.appLE_eq_app (f := h ≫ g)]
  exact heq

/-- The absolute Frobenius in characteristic `p` has the stated section maps for all iterates. -/
private theorem line_exists_frob_iterate (X : Scheme.{0}) (p : ℕ) [Fact p.Prime]
    (hX : Stacks.Frobenius.IsInCharacteristic X p) (n : ℕ) :
    ∃ f : X ⟶ X, IsPowerFrobenius (p ^ n) f := by
  induction n with
  | zero =>
    refine ⟨𝟙 X, fun x ↦ show (𝟙 X) x = x from rfl, fun U s ↦ ?_⟩
    have heq : (𝟙 X : X ⟶ X).appLE U U le_rfl = 𝟙 _ := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (Category.id_comp _).trans (X.presheaf.map_id _)
    rw [pow_zero, pow_one, heq, CommRingCat.id_apply]
  | succ n ih =>
    obtain ⟨f, hf, hfApp⟩ := ih
    let g : X ⟶ X := Stacks.Frobenius.absoluteFrobenius X p hX
    have hg : ∀ x : X, g x = x := Stacks.Frobenius.absoluteFrobenius_apply X p hX
    refine ⟨f ≫ g, fun x ↦ by rw [Scheme.Hom.comp_apply, hg, hf], fun U s ↦ ?_⟩
    have hfU : U ≤ f ⁻¹ᵁ U := fun x hx ↦ show f x ∈ U by rw [hf]; exact hx
    have hgU : U ≤ g ⁻¹ᵁ U := fun x hx ↦ show g x ∈ U by rw [hg]; exact hx
    have hgApp (t : Γ(X, U)) : g.appLE U U hgU t = t ^ p :=
      Stacks.Frobenius.absoluteFrobenius_appLE_apply X p hX U hgU t
    rw [← Scheme.Hom.appLE_comp_appLE f g U U U hgU hfU, CommRingCat.comp_apply,
      hgApp, hfApp, ← pow_mul, mul_comm p, ← pow_succ]

/-- A power Frobenius raises global functions to the given power. -/
private theorem line_frob_appTop {Z : Scheme.{0}} {q : ℕ} {g : Z ⟶ Z} (hg : IsPowerFrobenius q g)
    (x : Γ(Z, ⊤)) : g.appTop.hom x = x ^ q := by
  obtain ⟨_, h⟩ := hg
  refine Eq.trans ?_ (h ⊤ x)
  exact congrArg (fun k ↦ k.hom x) (Scheme.Hom.appLE_eq_app (f := g) (U := ⊤)).symm

/-- The ring map of global functions attached to a morphism to an affine scheme. -/
private def line_global {Z : Scheme.{0}} {B : CommRingCat.{0}} (c : Z ⟶ Spec B) :
    B →+* Γ(Z, ⊤) :=
  ((Scheme.ΓSpecIso B).inv ≫ c.appTop).hom

private theorem line_global_comp {Z : Scheme.{0}} {A B : CommRingCat.{0}} (c : Z ⟶ Spec B)
    (φ : A ⟶ B) : line_global (c ≫ Spec.map φ) = (line_global c).comp φ.hom := by
  unfold line_global
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

private theorem line_global_ext {Z : Scheme.{0}} {B : CommRingCat.{0}} {c c' : Z ⟶ Spec B}
    (h : line_global c = line_global c') : c = c' :=
  ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso B).inv).mp (CommRingCat.hom_ext h))

private theorem line_global_frob {Z : Scheme.{0}} {B : CommRingCat.{0}} (c : Z ⟶ Spec B) {q : ℕ}
    {g : Z ⟶ Z} (hg : IsPowerFrobenius q g) (b : B) :
    line_global (g ≫ c) b = line_global c b ^ q := by
  unfold line_global
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  exact line_frob_appTop hg _

variable (F : Type) [Field F] [NumberField F]

private theorem line_residue_pow (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F ⧸ v.asIdeal) :
    x ^ Ideal.absNorm v.asIdeal = x := by
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

/-- The power Frobenius is a morphism over the residue field. -/
private theorem line_frob_residue (v : HeightOneSpectrum (𝓞 F)) {Z : Scheme.{0}} {g : Z ⟶ Z}
    (hg : IsPowerFrobenius (Ideal.absNorm v.asIdeal) g) (t : Z ⟶ specResidue F v) : g ≫ t = t := by
  refine line_global_ext (B := CommRingCat.of (𝓞 F ⧸ v.asIdeal)) (RingHom.ext fun x ↦ ?_)
  refine (line_global_frob (B := CommRingCat.of (𝓞 F ⧸ v.asIdeal)) t hg x).trans ?_
  rw [← map_pow]
  exact congrArg _ (line_residue_pow F v x)

/-- A scheme over a residue field has a power Frobenius at the norm of the prime. -/
private theorem line_exists_frob (v : HeightOneSpectrum (𝓞 F)) {Z : Scheme.{0}}
    (t : Z ⟶ specResidue F v) : ∃ g : Z ⟶ Z, IsPowerFrobenius (Ideal.absNorm v.asIdeal) g := by
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  let : Fact p.Prime := ⟨hp⟩
  have hq : Ideal.absNorm v.asIdeal = p ^ (n : ℕ) := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, hcard]
  rw [hq]
  exact line_exists_frob_iterate _ p (Stacks.Frobenius.isInCharacteristic_of_over (Over.mk t)) n

private theorem line_frob_chart (v : HeightOneSpectrum (𝓞 F)) {Z : Scheme.{0}} {g : Z ⟶ Z}
    (hg : IsPowerFrobenius (Ideal.absNorm v.asIdeal) g) (t : Z ⟶ specResidue F v)
    (c : Z ⟶ Spec (.of (Polynomial (𝓞 F))))
    (hc : c ≫ sp((Cₚ : 𝓞 F →+* Polynomial (𝓞 F))) = t ≫ specResidueToSpecA F v) :
    c ≫ sp(substLine (𝓞 F) (Ideal.absNorm v.asIdeal) 1) = g ≫ c := by
  let B := CommRingCat.of (Polynomial (𝓞 F))
  have hκ (r : 𝓞 F) : line_global (B := B) c (Cₚ r) =
      line_global (B := CommRingCat.of (𝓞 F ⧸ v.asIdeal)) t (Ideal.Quotient.mk _ r) := by
    have h1 := line_global_comp (B := B) c (CommRingCat.ofHom (Cₚ : 𝓞 F →+* Polynomial (𝓞 F)))
    have h2 := line_global_comp (B := CommRingCat.of (𝓞 F ⧸ v.asIdeal)) t
      (CommRingCat.ofHom (Ideal.Quotient.mk v.asIdeal))
    exact congrArg (fun k : 𝓞 F →+* Γ(Z, ⊤) ↦ k r) (h1.symm.trans ((congrArg _ hc).trans h2))
  have hsub (r : 𝓞 F) : substLine (𝓞 F) (Ideal.absNorm v.asIdeal) 1 (Cₚ r) = Cₚ r := by
    simp [substLine]
  have hx : substLine (𝓞 F) (Ideal.absNorm v.asIdeal) 1 Xₚ = Xₚ ^ Ideal.absNorm v.asIdeal := by
    simp [substLine]
  refine line_global_ext (B := B) ((line_global_comp (B := B) c _).trans ?_)
  refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
  · refine (congrArg (line_global (B := B) c) (hsub r)).trans
      (Eq.trans ?_ (line_global_frob (B := B) c hg _).symm)
    rw [hκ, ← map_pow, line_residue_pow]
  · exact (congrArg (line_global (B := B) c) hx).trans
      ((map_pow _ _ _).trans (line_global_frob (B := B) c hg _).symm)

local notation "Y₁" => P(𝓞 F)
local notation "π₁" => projToSpecCoeff (𝓞 F) 1
local notation "ι₁" => projectiveLineProjChart (𝓞 F)

private theorem line_frobenius (v : HeightOneSpectrum (𝓞 F)) (h : Y₁ ⟶ Y₁)
    (hh : ∀ i, ι₁ i ≫ h = sp(substLine (𝓞 F) (Ideal.absNorm v.asIdeal) 1) ≫ ι₁ i) :
    letI : (Y₁).Over (specA F) := ⟨π₁⟩
    ∀ ψ : End ((Y₁).asOver (specA F)), ψ.asHom.left = h →
      IsPowerFrobenius (Ideal.absNorm v.asIdeal) (residueFiberEndo F ψ v) := by
  let _ : (Y₁).Over (specA F) := ⟨π₁⟩
  intro ψ hψ
  let π : residueFiber F Y₁ v ⟶ Y₁ :=
    pullback.fst (Y₁ ↘ specA F) (specResidueToSpecA F v)
  let t : residueFiber F Y₁ v ⟶ specResidue F v :=
    pullback.snd (Y₁ ↘ specA F) (specResidueToSpecA F v)
  have hcond : π ≫ π₁ = t ≫ specResidueToSpecA F v := pullback.condition
  obtain ⟨g, hg⟩ := line_exists_frob F v t
  suffices residueFiberEndo F ψ v = g from this ▸ hg
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans ?_
    rw [hψ]
    change π ≫ h = g ≫ π
    have key (i : Fin 2) : pullback.fst π (ι₁ i) ≫ π ≫ h = pullback.fst π (ι₁ i) ≫ g ≫ π := by
      let j : pullback π (ι₁ i) ⟶ residueFiber F Y₁ v := pullback.fst π (ι₁ i)
      let c : pullback π (ι₁ i) ⟶ Spec (CommRingCat.of (Polynomial (𝓞 F))) :=
        pullback.snd π (ι₁ i)
      have hjc : j ≫ π = c ≫ ι₁ i := pullback.condition
      obtain ⟨g', hg'⟩ := line_exists_frob F v (j ≫ t)
      have h1 : g' ≫ j = j ≫ g := line_frob_natural hg' hg j
      have h2 := line_frob_chart F v hg' (j ≫ t) c (by
        rw [← projectiveLineProjChart_comp_projToSpecCoeff (𝓞 F) i, ← Category.assoc, ← hjc, Category.assoc, hcond]
        exact (Category.assoc _ _ _).symm)
      change j ≫ π ≫ h = j ≫ g ≫ π
      rw [← Category.assoc j, hjc, Category.assoc, hh, ← Category.assoc, h2, ← Category.assoc, ← h1,
        Category.assoc, Category.assoc, hjc]
    exact Scheme.Cover.hom_ext ((lineCover (𝓞 F)).pullback₁ π) _ _ key
  · exact (pullback.lift_snd _ _ _).trans
      ((Category.comp_id _).trans (line_frob_residue F v hg t).symm)

private theorem chartNorm (R : Type) [CommRing R] (h : P(R) ⟶ P(R)) (q : ℕ)
    (hh : ∀ i, projectiveLineProjChart R i ≫ h =
      sp(substLine R q 1) ≫ projectiveLineProjChart R i) (i : Fin 2) :
    let chart := sp((chartEquiv R 1 i).symm.toRingHom) ≫ (affineChartCover R 1).openCover.f i
    let power := MvPolynomial.eval₂Hom
        (MvPolynomial.C : R →+* MvPolynomial {j : Fin 2 // j ≠ i} R)
        (fun j ↦ MvPolynomial.X j ^ q)
    chart ≫ h = sp(power) ≫ chart := by
  intro chart power
  let e := projectiveLineProjChartVarEquiv R i
  have he : chart = sp(e.toRingHom) ≫ projectiveLineProjChart R i := by
    dsimp only [chart, projectiveLineProjChart]
    rw [affineChartCover_openCover_f, ← Category.assoc, lineSpecComp]
    congr 3
    exact RingHom.ext fun a ↦ (e.apply_symm_apply ((chartEquiv R 1 i).symm a)).symm
  have hc : e.toRingHom.comp (substLine R q 1) = power.comp e.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [e, projectiveLineProjChartVarEquiv, substLine, power]
    · simp [e, projectiveLineProjChartVarEquiv, substLine, power]
  rw [he, Category.assoc, hh, ← Category.assoc, ← Category.assoc, lineSpecComp, lineSpecComp, hc]

private theorem line_proj_eq : Masullo.ADIV.PrimeComparison.projectiveLineMap (𝓞 F) = π₁ := by
  let gr := polyGrading (𝓞 F) 1
  have he : (GradedRing.projZeroRingHom' gr).comp (algebraMap (𝓞 F) (MvPolynomial (Fin 2) (𝓞 F))) =
      algebraMap (𝓞 F) (gr 0) := by
    ext t
    rw [RingHom.comp_apply, ← SetLike.GradeZero.coe_algebraMap gr t,
      GradedRing.projZeroRingHom'_apply_coe]
  rw [projToSpecCoeff, he]
  rfl

end

local notation "Jₚ" => projectiveLineProjChart
local notation "Lₚ" => LaurentPolynomial
local notation "Tₚ" => LaurentPolynomial.T

-- On the product of two punctured charts, the base parameter is the first
-- tensor generator and the chart coordinate is the second one.
private theorem lineActionCoordinates (k : Type) [Field k] :
    let A := LaurentPolynomial k
    let κ := algebraMap k A
    let d : Aˣ := ⟨Tₚ 1, Tₚ (-1), by rw [← LaurentPolynomial.T_add]; simp,
      by rw [← LaurentPolynomial.T_add]; simp⟩
    let D := A ⊗[k] A
    let a : A →+* D := Algebra.TensorProduct.includeLeftRingHom
    let b : A →+* D := (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toRingHom
    ∃ φ : Polynomial A →+* D,
      φ.comp (Polynomial.mapRingHom κ) = b.comp (Polynomial.toLaurent (R := k)) ∧
      φ.comp (Cₚ : A →+* Polynomial A) = a ∧
      (φ.comp (substLine A 1 d)).comp (Polynomial.mapRingHom κ) =
        (torusComul k ℤ).toRingHom.comp (Polynomial.toLaurent (R := k)) := by
  intro A κ d D a b
  let φ := Polynomial.eval₂RingHom a (b (Tₚ 1))
  have hφ : φ.comp (Polynomial.mapRingHom κ) = b.comp (Polynomial.toLaurent (R := k)) := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_C, Polynomial.toLaurent_C]
      have hC : φ (Cₚ (κ r)) = a (κ r) := by simp [φ]
      exact hC.trans
        (((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).commutes r).trans
          ((Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).commutes r).symm)
    · simp only [φ, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact congrArg b (Polynomial.toLaurent_X (R := k)).symm
  have hf : φ.comp (Cₚ : A →+* Polynomial A) = a :=
    RingHom.ext fun r ↦ by simp [φ]
  have hm : (φ.comp (substLine A 1 d)).comp (Polynomial.mapRingHom κ) =
      (torusComul k ℤ).toRingHom.comp (Polynomial.toLaurent (R := k)) := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · have ha : a (κ r) = algebraMap k D r :=
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).commutes r
      have hc : torusComul k ℤ (LaurentPolynomial.C r) = algebraMap k D r :=
        (torusComul k ℤ).commutes r
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.toLaurent_C, substLine, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        φ, ha, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc]
    · have hc : torusComul k ℤ (Tₚ 1) = a (Tₚ 1) * b (Tₚ 1) := by
        refine (torusComul_single k ℤ 1).trans ?_
        exact ((Algebra.TensorProduct.tmul_mul_tmul (R := k) (Tₚ 1 : A) 1 1 (Tₚ 1 : A)).trans
          (by rw [mul_one, one_mul]; rfl)).symm
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        Polynomial.toLaurent_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc, substLine,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, pow_one, φ, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, d]
  exact ⟨φ, hφ, hf, hm⟩

private theorem lineAction (k : Type) [Field k] {V : Scheme.{0}} (p : V ⟶ Spec (.of k))
    (e : P(k) ≅ V) (he : e.hom ≫ p = projToSpecCoeff k 1) :
    ∃ τ : TorusEmbedding k ℤ V p,
      τ.ι = sp((Polynomial.toLaurent (R := k))) ≫ Jₚ k 0 ≫ e.hom := by
  let A := LaurentPolynomial k
  let κ := algebraMap k A
  let t := sp(κ)
  let i := sp((Polynomial.toLaurent (R := k))) ≫ Jₚ k 0 ≫ e.hom
  have hi : i ≫ p = t := by
    dsimp only [i]
    rw [Category.assoc, Category.assoc, he, projectiveLineProjChart_comp_projToSpecCoeff,
      lineSpecComp]
    exact congrArg (fun f : k →+* Lₚ k ↦ sp(f)) (RingHom.ext fun r ↦ Polynomial.toLaurent_C r)
  have h0 := chartOpen k 0
  have ht : IsOpenImmersion (sp((Polynomial.toLaurent (R := k)))) :=
    IsOpenImmersion.of_isLocalization Polynomial.X
  have ho : IsOpenImmersion i := by dsimp only [i]; infer_instance
  have hir : IrreducibleSpace V :=
    (show ObjectProperty Scheme from fun W ↦ IrreducibleSpace W).prop_of_iso e inferInstance
  have : IsDomain A := NoZeroDivisors.to_isDomain _
  refine ⟨{ ι := i, ι_comp := hi, isOpenImmersion := ho,
            dense := i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _),
            extends_action := ?_ }, rfl⟩
  have H := linePb κ
  obtain ⟨l, hl₁, hl₂⟩ := H.exists_lift (pullback.snd t p ≫ e.inv) (pullback.fst t p) (by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
    exact pullback.condition.symm)
  let d : Aˣ := ⟨Tₚ 1, Tₚ (-1), by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩
  obtain ⟨g, hg, hgc⟩ := lineEndo A 1 d
  refine ⟨l ≫ g ≫ lineMap κ ≫ e.hom, ?_, ?_⟩
  · have hw : lineMap κ ≫ projToSpecCoeff k 1 = projToSpecCoeff A 1 ≫ t := H.w
    have hbase : (l ≫ g ≫ lineMap κ ≫ e.hom) ≫ p = pullback.fst t p ≫ t := by
      rw [Category.assoc, Category.assoc, Category.assoc, he, hw, ← Category.assoc g,
        hg, ← Category.assoc, hl₂]
    exact hbase
  · let D := A ⊗[k] A
    let a : A →+* D := Algebra.TensorProduct.includeLeftRingHom
    let b : A →+* D := (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toRingHom
    obtain ⟨φ, hφ, hf, hm⟩ := lineActionCoordinates k
    let w := pullback.map t t t p (𝟙 _) i (𝟙 _) (by simp) ((Category.comp_id t).trans hi.symm)
    let E := pullbackSpecIso k A A
    have hw : w ≫ l = E.hom ≫ sp(φ) ≫ Jₚ A 0 := by
      refine H.hom_ext ?_ ?_
      · have hw' : w ≫ pullback.snd t p = pullback.snd t t ≫ i := pullback.lift_snd _ _ _
        have he' : E.hom ≫ sp(b) = pullback.snd t t := pullbackSpecIso_hom_snd k A A
        rw [Category.assoc, hl₁, ← Category.assoc, hw', Category.assoc,
          Category.assoc E.hom, Category.assoc (sp(φ)), lineMapChart, ← Category.assoc (sp(φ)),
          lineSpecComp, hφ, ← lineSpecComp (Polynomial.toLaurent (R := k)) b,
          Category.assoc (sp(b)), ← Category.assoc E.hom, he']
        simp only [i, Category.assoc, e.hom_inv_id, Category.comp_id]
      · have hw' : w ≫ pullback.fst t p = pullback.fst t t :=
          (pullback.lift_fst _ _ _).trans (Category.comp_id _)
        have he' : E.hom ≫ sp(a) = pullback.fst t t := pullbackSpecIso_hom_fst k A A
        rw [Category.assoc, hl₂, hw', Category.assoc E.hom, Category.assoc,
          projectiveLineProjChart_comp_projToSpecCoeff, lineSpecComp, hf, he']
    have hgc' : Jₚ A 0 ≫ g = sp(substLine A 1 d) ≫ Jₚ A 0 := hgc 0
    let Δ : A →+* D := (torusComul k ℤ).toRingHom
    have hm' : (φ.comp (substLine A 1 d)).comp (Polynomial.mapRingHom κ) =
        Δ.comp (Polynomial.toLaurent (R := k)) := hm
    have hchart : (sp(φ) ≫ Jₚ A 0) ≫ g ≫ lineMap κ ≫ e.hom = sp(Δ) ≫ i := by
      dsimp only [i]
      rw [Category.assoc, ← Category.assoc (Jₚ A 0), hgc', Category.assoc (sp(substLine A 1 d)),
        ← Category.assoc (Jₚ A 0), lineMapChart, Category.assoc (sp(Polynomial.mapRingHom κ)),
        ← Category.assoc (sp(φ)), lineSpecComp, ← Category.assoc (sp(φ.comp (substLine A 1 d))),
        lineSpecComp, hm', ← lineSpecComp, Category.assoc]
    exact (Category.assoc w l _).symm.trans ((congrArg (· ≫ g ≫ lineMap κ ≫ e.hom) hw).trans
      ((Category.assoc E.hom _ _).trans ((congrArg (E.hom ≫ ·) hchart).trans
        (Category.assoc E.hom (sp(Δ)) i).symm)))

-- The Laurent power map and the first polynomial chart commute after base change.
private theorem lineStable (k : Type) [Field k] (R : Type) [CommRing R] (c : R →+* k)
    (q : ℕ) (g : P(R) ⟶ P(R))
    (hg : Jₚ R 0 ≫ g = sp(substLine R q 1) ≫ Jₚ R 0) :
    let p := projToSpecCoeff R 1
    let e := (linePb c).isoPullback
    let i := sp((Polynomial.toLaurent (R := k))) ≫ Jₚ k 0 ≫ e.hom
    ∀ f : pullback p (sp(c)) ⟶ pullback p (sp(c)),
      f ≫ pullback.fst p (sp(c)) = pullback.fst p (sp(c)) ≫ g →
      f ≫ pullback.snd p (sp(c)) = pullback.snd p (sp(c)) →
      ∃ φ : splitTorus k ℤ ⟶ splitTorus k ℤ, φ ≫ i = i ≫ f := by
  intro p e i f hf hs
  let φ : LaurentPolynomial k →+* LaurentPolynomial k := (powerTranslateHom k ℤ q 1).toRingHom
  have hφ : φ.comp (Polynomial.toLaurent (R := k)) = Polynomial.toLaurent.comp (substLine k q 1) := by
    apply Polynomial.ringHom_ext
    · intro r
      have hc : φ (LaurentPolynomial.C r) = LaurentPolynomial.C r :=
        (powerTranslateHom k ℤ q 1).commutes r
      simp only [RingHom.comp_apply, Polynomial.toLaurent_C, hc, substLine,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    · have ht : φ (Tₚ 1) = (Tₚ 1) ^ q := by
        refine (powerTranslateHom_single k ℤ q 1 1).trans ?_
        rw [LaurentPolynomial.T_pow, MonoidHom.one_apply, Units.val_one, nsmul_eq_mul]
        rfl
      simp only [RingHom.comp_apply, Polynomial.toLaurent_X, ht, substLine,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Units.val_one, map_one, one_mul, map_pow]
  have he : (substLine k q 1).comp (Polynomial.mapRingHom c) =
      (Polynomial.mapRingHom c).comp (substLine R q 1) :=
    Polynomial.ringHom_ext (fun r ↦ by simp [substLine]) (by simp [substLine])
  have he₁ : e.hom ≫ pullback.fst p (sp(c)) = lineMap c := (linePb c).isoPullback_hom_fst
  have he₂ : e.hom ≫ pullback.snd p (sp(c)) = projToSpecCoeff k 1 := (linePb c).isoPullback_hom_snd
  dsimp only [p] at hf hs he₁ he₂
  have heq : sp(φ) ≫ i = i ≫ f := by
    apply pullback.hom_ext
    · dsimp only [i]
      simp only [Category.assoc, hf, he₁]
      rw [← Category.assoc e.hom, he₁, ← Category.assoc (sp(φ)), lineSpecComp, hφ,
        ← lineSpecComp, Category.assoc, lineMapChart, ← Category.assoc (Jₚ k 0),
        lineMapChart, Category.assoc (sp(Polynomial.mapRingHom c)), hg,
        ← Category.assoc (sp(substLine k q 1)), ← Category.assoc (sp(Polynomial.mapRingHom c)),
        lineSpecComp, lineSpecComp, he]
    · dsimp only [i]
      simp only [Category.assoc, hs, he₂, projectiveLineProjChart_comp_projToSpecCoeff]
      rw [← Category.assoc, lineSpecComp, hφ, ← lineSpecComp, Category.assoc, lineSpecComp]
      have hh : (substLine k q 1).comp (Cₚ : k →+* Polynomial k) = Cₚ :=
        RingHom.ext fun r ↦ by simp [substLine]
      rw [hh]
  exact ⟨sp(φ), heq⟩

private theorem lineModel (K : Type) [Field K] [NumberField K] :
    ∃ X : SmoothProjectiveFullLambdaScheme K, isP1 K X ∧
      ∃ τ : TorusEmbedding (AlgebraicClosure K) ℤ
          (geomGenericFiber K (AlgebraicClosure K) X.scheme)
          (geomFibreπ K (AlgebraicClosure K) X.scheme),
        ∀ v : HeightOneSpectrum (𝓞 K),
          τ.Stable (geomGenericFiberEndo K (AlgebraicClosure K)
            (X.lambda.psi (primeIdeal v))) := by
  let R := 𝓞 K
  let k := AlgebraicClosure K
  let p := projToSpecCoeff R 1
  have hs : Smooth p := smooth_projToSpecCoeff R 1
  have hp : IsProjective p := lineProj R
  have hpr : IsProper p := hp.isProper
  let _ : (P(R)).Over (specA K) := ⟨p⟩
  obtain ⟨g, hb, hc, h1, hm⟩ := linePower R
  let ψ : (Ideal (𝓞 K))⁰ →* End ((P(R)).asOver (specA K)) :=
    { toFun := fun a ↦ .of (Over.homMk (g (Ideal.absNorm a.val)) (hb _))
      map_one' := End.ext (Over.OverMorphism.ext (by
        exact (congrArg g (map_one (Ideal.absNorm : Ideal (𝓞 K) →*₀ ℕ))).trans h1))
      map_mul' := fun a b ↦ End.ext (Over.OverMorphism.ext (by
        exact (congrArg g (map_mul Ideal.absNorm a.val b.val)).trans (hm _ _))) }
  have hflat : Flat p := inferInstance
  have hsep : IsSeparated p := inferInstance
  have hft : LocallyOfFiniteType p := inferInstance
  have hqc : QuasiCompact p := inferInstance
  let X : SmoothProjectiveFullLambdaScheme K :=
    { scheme := P(R)
      «over» := ⟨p⟩
      flat := hflat
      separated := hsep
      locallyOfFiniteType := hft
      quasiCompact := hqc
      lambda := ⟨hflat, hsep, ψ, fun v ↦ line_frobenius K v _ (hc _) (ψ (primeIdeal v)) rfl⟩
      smooth := hs
      projective := hp
      geometricallyConnected := lineConn R }
  refine ⟨X, ?_, ?_⟩
  · rw [isP1, line_proj_eq]
    refine ⟨Iso.refl (Over.mk p), fun a i ↦ ?_⟩
    let j := sp((chartEquiv R 1 i).symm.toRingHom) ≫ (affineChartCover R 1).openCover.f i
    have hj : sp((chartEquiv R 1 i).symm.toRingHom) ≫ (affineChartCover R 1).openCover.f i ≫
        𝟙 P(R) = j := congrArg (_ ≫ ·) (Category.comp_id _)
    exact (congrArg (· ≫ g (Ideal.absNorm a.val)) hj).trans
      ((chartNorm R _ _ (hc (Ideal.absNorm a.val)) i).trans (congrArg (_ ≫ ·) hj.symm))
  · let c := (algebraMap K k).comp (algebraMap (𝓞 K) K)
    obtain ⟨τ, ht⟩ := lineAction k (pullback.snd p (sp(c))) (linePb c).isoPullback
      (linePb c).isoPullback_hom_snd
    have he : specOmegaToSpecA K k = sp(c) := lineSpecComp (algebraMap (𝓞 K) K) (algebraMap K k)
    have htor : ∃ τ : TorusEmbedding k ℤ (pullback p (sp(c))) (pullback.snd p (sp(c))),
        ∀ v : HeightOneSpectrum (𝓞 K), τ.Stable (pullback.map p (sp(c)) p (sp(c))
          (g (Ideal.absNorm v.asIdeal)) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hb])
            (by rw [Category.id_comp, Category.comp_id])) := by
      refine ⟨τ, fun v ↦ ?_⟩
      rw [TorusEmbedding.stable_def, ht]
      exact lineStable k R c _ _ (hc (Ideal.absNorm v.asIdeal) 0) _
        (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
    have transport (y : Spec (.of k) ⟶ Spec (.of R)) (hy : y = sp(c)) :
        ∃ τ : TorusEmbedding k ℤ (pullback p y) (pullback.snd p y),
          ∀ v : HeightOneSpectrum (𝓞 K), τ.Stable (pullback.map p y p y
            (g (Ideal.absNorm v.asIdeal)) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hb])
              (by rw [Category.id_comp, Category.comp_id])) := by
      subst y
      exact htor
    exact transport _ he

end ProjectiveLine

section MainTheorem

variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
  [IsAlgClosure F Ω]

/-- Paper: Complete Theorem B.6.2.1, p. 616 (first assertion). Let `𝒳/𝒪_F` be smooth and projective
with geometrically connected fibres and a full `Λ`-structure, with `V = 𝒳_{F̄}` toric and some
dense torus of the toric structure mapped into itself by every `ψ_v`. Then there is a finite
extension `L/F` with `F_Per(𝒳) ⊆ L^cyc`. -/
theorem torus_periodicField_le_cyclotomic (X : SmoothProjectiveFullLambdaScheme F)
    (hT : HasCommonInvariantTorus F Ω X.toFullLambdaScheme) :
    ∃ L : IntermediateField F Ω, FiniteDimensional F L ∧
      periodicField F Ω X.lambda ≤ cyclotomicExtension F Ω L := by
  sorry

/-- Paper: Complete Theorem B.6.2.1, p. 616 (second assertion). In the situation of the theorem
and for `F ≠ ℚ` (`1 < [F : ℚ]`), there are infinitely many quadratic extensions of `F`, split at
all real places, which are missing from `F_Per(𝒳)`. -/
theorem torus_missing_quadratic_extensions (hF : 1 < Module.finrank ℚ F)
    (X : SmoothProjectiveFullLambdaScheme F)
    (hT : HasCommonInvariantTorus F Ω X.toFullLambdaScheme) :
    {K : IntermediateField F Ω | Module.finrank F K = 2 ∧ SplitsAtRealPlaces F Ω K ∧
      ¬ K ≤ periodicField F Ω X.lambda}.Infinite := by
  obtain ⟨L, hLfin, hLle⟩ := torus_periodicField_le_cyclotomic F Ω X hT
  have := hLfin
  refine (exists_infinitely_many_quadratic_outside_cyclotomic F Ω hF L).mono ?_
  rintro K ⟨h2, hsplit, hnot⟩
  exact ⟨h2, hsplit, fun hle ↦ hnot (hle.trans hLle)⟩

/-- Paper: Complete Theorem B.6.2.1, p. 616 (third assertion, (Q1)). For `F ≠ ℚ`, in the
situation of the theorem and for every choice `S` of the infinite part `𝔯`, the scheme `𝒳` fails
the levelwise field requirement of `(Q1)`. -/
theorem torus_fails_levelwiseFieldRequirementQ1 (hF : 1 < Module.finrank ℚ F)
    (X : SmoothProjectiveFullLambdaScheme F)
    (hT : HasCommonInvariantTorus F Ω X.toFullLambdaScheme)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ¬ LevelwiseFieldRequirementQ1 F Ω X.toFullLambdaScheme S := by
  intro h
  obtain ⟨K, h2, hs, hnot⟩ := (torus_missing_quadratic_extensions F Ω hF X hT).nonempty
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [h2]; exact two_pos)
  have : Algebra.IsQuadraticExtension F K := ⟨h2⟩
  have : Algebra.IsSeparable F K := Algebra.IsSeparable.of_integral F K
  have : IsAbelianGalois F K := IsAbelianGalois.of_isCyclic F K
  obtain ⟨I, -, hI⟩ := exists_le_rayField_of_isUnramifiedIn S K
    (fun τ _ ↦ tfb354_unramified K hs τ.val τ.property)
  have hle := (hI I _ (rayClassField_spec F Ω I S)).mpr dvd_rfl
  rw [← h I] at hle
  exact hnot (hle.trans (tfb354_allPointField_le X I S))

/-- Paper: Complete Theorem B.6.2.1, p. 616 (fourth assertion, (Q4)). For `F ≠ ℚ`, in the
situation of the theorem, `F_Per(𝒳)` does not contain `F^ab`, so `𝒳` cannot realize `F^ab` in
`(Q4)`. -/
theorem torus_not_realizes_maxAbelian (hF : 1 < Module.finrank ℚ F)
    (X : SmoothProjectiveFullLambdaScheme F)
    (hT : HasCommonInvariantTorus F Ω X.toFullLambdaScheme) :
    ¬ maxAbelian F Ω ≤ periodicField F Ω X.lambda := by
  intro hle
  obtain ⟨K, h2, -, hnot⟩ := (torus_missing_quadratic_extensions F Ω hF X hT).nonempty
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [h2]; exact two_pos)
  have : Algebra.IsQuadraticExtension F K := ⟨h2⟩
  have : Algebra.IsSeparable F K := Algebra.IsSeparable.of_integral F K
  have : IsAbelianGalois F K := IsAbelianGalois.of_isCyclic F K
  exact hnot ((le_maxAbelian K).trans hle)

/-- Paper: Complete Theorem B.6.2.1, p. 616. Mere existence: some smooth projective full
`Λ`-scheme has a common invariant torus. The definition of `HasCommonInvariantTorus` allows the
character lattice to have rank zero, where `Spec 𝒪_F` with all lifts the identity qualifies; for
the nontrivial witness with the projective line and `𝔾_m` see `projectiveLine_joint_witness`. -/
theorem hasCommonInvariantTorus_witness :
    ∃ X : SmoothProjectiveFullLambdaScheme F,
      HasCommonInvariantTorus F Ω X.toFullLambdaScheme := by
  obtain ⟨Y, e, he, -⟩ := specA_fullLambdaScheme_witness F
  have : IsIso (Y.scheme ↘ specA F) := he ▸ e.isIso_hom
  have : IsAffine (specA F) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (𝓞 F))))
  have hc : GeometricallyConnected (Y.scheme ↘ specA F) := by
    refine ⟨fun K _ y Z fst snd hp ↦ ?_⟩
    have : IsIso snd := hp.isIso_snd_of_isIso
    exact (show ObjectProperty Scheme from fun W ↦ ConnectedSpace W).prop_of_iso
      (asIso snd).symm inferInstance
  have hs : Smooth (Y.scheme ↘ specA F) := inferInstance
  refine ⟨⟨Y, hs, tfb354_projectiveIso (Y.scheme ↘ specA F), hc⟩, ?_⟩
  have hp : IsIso (geomFibreπ F Ω Y.scheme) :=
    (IsPullback.of_hasPullback (Y.scheme ↘ specA F) (specOmegaToSpecA F Ω)).isIso_snd_of_isIso
  let M := Fin 0 → ULift.{u} ℤ
  have : Module.Free ℤ M := Module.Free.of_subsingleton _ _
  obtain ⟨τ, ht⟩ := tfb354_torusOfIso M (geomFibreπ F Ω Y.scheme)
  exact ⟨M, inferInstance, inferInstance, inferInstance, τ, fun _ ↦ ht _⟩

/-- Paper: Complete Theorem B.6.2.1, p. 616. Nontrivial non-vacuity witness for every number field
`K`: the projective line over `𝒪_K` with every `ψ_a` the `N(a)`-th power map on both standard
charts (`isP1`) is a smooth projective full `Λ`-scheme whose geometric generic fibre carries a rank-one
(`M = ℤ`) torus embedding `𝔾_m ⊂ ℙ¹` stable under every `ψ_v`. -/
theorem projectiveLine_joint_witness (K : Type) [Field K] [NumberField K] :
    ∃ X : SmoothProjectiveFullLambdaScheme K, isP1 K X ∧
      ∃ τ : TorusEmbedding (AlgebraicClosure K) ℤ
          (geomGenericFiber K (AlgebraicClosure K) X.scheme)
          (geomFibreπ K (AlgebraicClosure K) X.scheme),
        ∀ v : HeightOneSpectrum (𝓞 K),
          τ.Stable (geomGenericFiberEndo K (AlgebraicClosure K)
            (X.lambda.psi (primeIdeal v))) := by
  exact lineModel K

end MainTheorem

/-! ### Proposition B.6.3.1 -/

section Rigid

variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
  [IsAlgClosure F Ω]

/-- Paper: Complete Proposition B.6.3.1, p. 617. The map `c[q] : Spec F[M] ⟶ Spec F[M]`,
`x ↦ c · x^q`, of the split torus. -/
@[expose] def powerTranslateSpec (M : Type u) [AddCommGroup M] (q : ℕ)
    (c : Multiplicative M →* Fˣ) : splitTorus F M ⟶ splitTorus F M :=
  Spec.map (CommRingCat.ofHom (powerTranslateHom F M q c).toRingHom)

/-- Paper: Complete Proposition B.6.3.1, p. 617. Characterizing lemma for `c[q]`. -/
theorem powerTranslateSpec_def (M : Type u) [AddCommGroup M] (q : ℕ)
    (c : Multiplicative M →* Fˣ) :
    powerTranslateSpec F M q c =
      Spec.map (CommRingCat.ofHom (powerTranslateHom F M q c).toRingHom) := by
  rfl

/-- Paper: Complete Proposition B.6.3.1, p. 617 (first assertion). Let `𝒳/𝒪_F` be smooth and
projective with geometrically connected fibres and a full `Λ`-structure, with split toric generic
fibre `X_Σ/F`. Suppose that at one finite prime `v`, with `q = q_v`, the divisor `q D_i` is the sole
effective divisor in its geometric complete linear system for each invariant prime divisor `D_i`.
Then `ψ_v = c[q]` with `c ∈ T(F)`: on the open torus `T = Spec F[M]` the map `ψ_v` is `x ↦ c · x^q`.
Since `𝒳_F` is separated and reduced, this identifies `ψ_v` with `c[q]` on the complete variety.
The instance arguments record that the smooth, geometrically connected, proper `V = 𝒳_{F̄}` is
integral and Noetherian, as needed to speak of divisors. -/
theorem rigid_boundary_psi_eq_powerTranslate (X : SmoothProjectiveFullLambdaScheme F)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (S : SplitToricStructure F Ω M X.scheme)
    [IsIntegral (geomGenericFiber F Ω X.scheme)]
    [IsLocallyNoetherian (geomGenericFiber F Ω X.scheme)]
    (v : HeightOneSpectrum (𝓞 F))
    (hrigid : ∀ z, S.geom.IsBoundaryPrimeDivisor z →
      IsRigidDivisor (((Ideal.absNorm v.asIdeal : ℕ) : ℤ) • primeDivisor z)) :
    ∃ c : Multiplicative M →* Fˣ,
      S.rat.ι ≫ genericFibreEndo F (X.lambda.psi (primeIdeal v)) =
        powerTranslateSpec F M (Ideal.absNorm v.asIdeal) c ≫ S.rat.ι := by
  sorry

end Rigid

section

open AddMonoidAlgebra PrimeSpectrum

variable {k M : Type u} [Field k] [AddCommGroup M] [Module.Free ℤ M]

private theorem tfb354_coeff {q : ℕ} (hq : 0 < q) (c : Multiplicative M →* kˣ)
    (f : AddMonoidAlgebra k M) (m : M) :
    (powerTranslateHom k M q c f).coeff (q • m) =
      (c (.ofAdd m) : k) * f.coeff m := by
  classical
  induction f using AddMonoidAlgebra.induction_on with
  | of a =>
    have hinj : q • a = q • m ↔ a = m := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      let b := Module.Free.chooseBasis ℤ M
      apply b.ext_elem
      intro i
      have he := congrArg (b.coord i) h
      rw [map_nsmul, map_nsmul] at he
      exact nsmul_right_injective hq.ne' he
    rw [of_apply, toAdd_ofAdd, powerTranslateHom_single, coeff_single,
      coeff_single, Finsupp.single_apply, Finsupp.single_apply, hinj]
    split
    · subst a
      rw [mul_one]
    · rw [mul_zero]
  | add x y hx hy =>
    simp only [map_add, coeff_add, Finsupp.add_apply, hx, hy, mul_add]
  | smul r x hx =>
    rw [map_smul (powerTranslateHom k M q c) r x, coeff_smul_apply, coeff_smul_apply,
      hx, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem tfb354_surj {q : ℕ} (hq : 0 < q) (c : Multiplicative M →* kˣ) :
    Function.Surjective (comap (powerTranslateHom k M q c).toRingHom) := by
  let φ := (powerTranslateHom k M q c).toRingHom
  have hi : φ.IsIntegral := by
    intro f
    induction f using AddMonoidAlgebra.induction_on with
    | of m =>
      rw [of_apply, toAdd_ofAdd]
      apply @_root_.IsIntegral.of_pow _ _ _ _ φ.toAlgebra _ _ hq
      have he : (single m (1 : k)) ^ q =
          φ ((↑(c (.ofAdd m))⁻¹ : k) • single m (1 : k)) := by
        change _ = powerTranslateHom k M q c ((↑(c (.ofAdd m))⁻¹ : k) • single m (1 : k))
        rw [map_smul, powerTranslateHom_single, smul_single', Units.inv_mul, single_pow, one_pow]
      rw [he]
      exact φ.isIntegralElem_map
    | add x y hx hy => exact RingHom.IsIntegralElem.add φ hx hy
    | smul r x hx =>
      rw [Algebra.smul_def]
      apply RingHom.IsIntegralElem.mul φ _ hx
      exact (powerTranslateHom k M q c).commutes r ▸
        (φ.isIntegralElem_map (x := algebraMap k (AddMonoidAlgebra k M) r))
  apply hi.comap_surjective
  intro f g h
  apply AddMonoidAlgebra.ext
  ext m
  apply mul_left_cancel₀ (c (.ofAdd m)).ne_zero
  rw [← tfb354_coeff hq c, ← tfb354_coeff hq c]
  exact congrArg (fun a : AddMonoidAlgebra k M ↦ a.coeff (q • m)) h

private theorem tfb354_twist {q : ℕ} (c d : Multiplicative M →* kˣ)
    (p : PrimeSpectrum (AddMonoidAlgebra k M)) :
    comap (powerTranslateHom k M q c).toRingHom (comap (powerTranslateHom k M 1 d).toRingHom p) =
      comap (powerTranslateHom k M 1 (d ^ q)).toRingHom
        (comap (powerTranslateHom k M q c).toRingHom p) := by
  have he : (powerTranslateHom k M 1 d).comp (powerTranslateHom k M q c) =
      (powerTranslateHom k M q c).comp (powerTranslateHom k M 1 (d ^ q)) := by
    apply AlgHom.ext
    intro f
    induction f using AddMonoidAlgebra.induction_on with
    | of m =>
      have hs (a : k) (m : M) : single m a = a • single m (1 : k) := by
        rw [smul_single', mul_one]
      have hd : d (.ofAdd (q • m)) = (d ^ q) (.ofAdd m) := by
        rw [ofAdd_nsmul, map_pow, MonoidHom.pow_apply]
      simp only [AlgHom.comp_apply, of_apply, toAdd_ofAdd, powerTranslateHom_single, one_smul]
      rw [hs, map_smul, powerTranslateHom_single, one_smul, hd,
        hs (↑((d ^ q) (.ofAdd m)) : k) m, map_smul, powerTranslateHom_single,
        smul_single', smul_single', mul_comm]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | smul r a ha => rw [map_smul, map_smul, ha]
  exact congrArg (fun f : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M ↦ comap f.toRingHom p) he

private theorem tfb354_iterate {q : ℕ} (c d : Multiplicative M →* kˣ)
    (n : ℕ) (hd : d ^ (q ^ n) = 1) (p : PrimeSpectrum (AddMonoidAlgebra k M)) :
    (comap (powerTranslateHom k M q c).toRingHom)^[n]
      (comap (powerTranslateHom k M 1 d).toRingHom p) =
      (comap (powerTranslateHom k M q c).toRingHom)^[n] p := by
  induction n generalizing d p with
  | zero =>
    rw [pow_zero, pow_one] at hd
    subst d
    have he : powerTranslateHom k M 1 1 = AlgHom.id k _ := by
      apply AlgHom.ext
      intro f
      induction f using AddMonoidAlgebra.induction_on with
      | of m => simp only [of_apply, toAdd_ofAdd, powerTranslateHom_single, one_smul,
          MonoidHom.one_apply, Units.val_one, AlgHom.id_apply]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | smul r x hx => rw [map_smul, map_smul, hx]
    rw [he]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, tfb354_twist]
    exact ih _ (by rw [← pow_mul, ← pow_succ', hd]) _

variable [IsAlgClosed k] [CharZero k]

private theorem tfb354_separate (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {q : ℕ} (hq : 1 < q) {m a : M} (hma : m ≠ a) :
    ∃ (n : ℕ) (d : Multiplicative M →* kˣ), d ^ (q ^ n) = 1 ∧ d (.ofAdd m) ≠ d (.ofAdd a) := by
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨i, hi⟩ := not_forall.mp (mt b.ext_elem hma)
  let l := b.coord i
  have h : l m - l a ≠ 0 := sub_ne_zero.mpr hi
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (l m - l a).natAbs hq
  have : NeZero q := ⟨by omega⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (q ^ n)
  let u := (hz.isUnit (NeZero.ne _)).unit
  have hu : IsPrimitiveRoot u (q ^ n) := IsPrimitiveRoot.coe_units_iff.mp
    (by rw [show (u : k) = z from (hz.isUnit (NeZero.ne _)).unit_spec]; exact hz)
  let d : Multiplicative M →* kˣ :=
    { toFun := fun x ↦ u ^ l x.toAdd
      map_one' := by rw [toAdd_one, map_zero, zpow_zero]
      map_mul' := fun x y ↦ by rw [toAdd_mul, map_add, zpow_add] }
  refine ⟨n, d, ?_, ?_⟩
  · apply MonoidHom.ext
    intro x
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    change (u ^ l x.toAdd) ^ (q ^ n) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hu.zpow_eq_one, one_zpow]
  · intro he
    have he' : u ^ (l m - l a) = 1 := by
      rw [zpow_sub, ← div_eq_mul_inv, div_eq_one]
      exact he
    have hd := Int.natAbs_dvd_natAbs.mpr ((hu.zpow_eq_one_iff_dvd _).mp he')
    exact hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd)

private theorem tfb354_monomial (Z : Set (PrimeSpectrum (AddMonoidAlgebra k M)))
    (hz : Z.Nonempty) (f : AddMonoidAlgebra k M) (hf : f ∈ vanishingIdeal Z)
    (m : M) (hm : m ∈ f.coeff.support) : ¬ ∀ a ∈ f.coeff.support, a = m := by
  classical
  intro ha
  have hm' := Finsupp.mem_support_iff.mp hm
  have he : f = single m (f.coeff m) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro a
    rw [coeff_single, Finsupp.single_apply]
    split
    · next h => rw [h]
    · next h => exact not_ne_iff.mp fun hn ↦ h (ha a (Finsupp.mem_support_iff.mpr hn)).symm
  obtain ⟨p, hp⟩ := hz
  apply p.asIdeal.notMem_of_isUnit _ ((mem_vanishingIdeal Z f).mp hf p hp)
  rw [he]
  apply IsUnit.of_mul_eq_one (single (-m) (f.coeff m)⁻¹)
  rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ hm']
  rfl

private theorem tfb354_backward {A : Type*} (P : A → A) (Z : Set A)
    (hb : ∀ p, P p ∈ Z → p ∈ Z) (n : ℕ) :
    (P^[n] ⁻¹' Z) ⊆ Z ∧ ∀ p, P p ∈ P^[n] ⁻¹' Z → p ∈ P^[n] ⁻¹' Z := by
  constructor
  · suffices ∀ j : ℕ, ∀ p, P^[j] p ∈ Z → p ∈ Z from fun p ↦ this n p
    intro j
    induction j with
    | zero => exact fun _ h ↦ h
    | succ j hj => exact fun p h ↦ hb p (hj (P p) h)
  · intro p hp
    change P^[n] p ∈ Z
    apply hb
    rw [← Function.iterate_succ_apply' P n p, Function.iterate_succ_apply]
    exact hp

-- Passing to a deeper inverse image allows torsion translations. Subtracting a suitable
-- multiple of the original Laurent polynomial strictly decreases its support.
private theorem tfb354_dense {q : ℕ} (hq : 1 < q) (c : Multiplicative M →* kˣ)
    (Z : Set (PrimeSpectrum (AddMonoidAlgebra k M))) (hz : Z.Nonempty)
    (hb : ∀ p, comap (powerTranslateHom k M q c).toRingHom p ∈ Z → p ∈ Z) :
    Dense Z := by
  classical
  let P := comap (powerTranslateHom k M q c).toRingHom
  have hzero : vanishingIdeal Z = ⊥ := by
    refine eq_bot_iff.mpr fun f hf ↦ Ideal.mem_bot.mpr ?_
    induction hs : f.coeff.support using Finset.strongInductionOn generalizing Z f with
    | _ s ih =>
      subst s
      by_cases h : f.coeff.support.Nonempty
      swap
      · exact AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
      obtain ⟨m, hm⟩ := h
      have ha := tfb354_monomial Z hz f hf m hm
      push Not at ha
      obtain ⟨a, ha, hne⟩ := ha
      obtain ⟨n, d, hd, hda⟩ := tfb354_separate k hq hne
      let W := P^[n] ⁻¹' Z
      have hw : W.Nonempty := hz.preimage (tfb354_surj (by omega : 0 < q) c |>.iterate n)
      obtain ⟨hsub, hbw⟩ := tfb354_backward P Z hb n
      let t := powerTranslateHom k M 1 d
      let r := (d (.ofAdd m) : k)
      let g := t f - r • f
      have hg : g ∈ vanishingIdeal W := by
        apply (mem_vanishingIdeal W g).mpr
        intro p hp
        have htp : comap t.toRingHom p ∈ W := by
          change P^[n] (comap t.toRingHom p) ∈ Z
          exact (congrArg (· ∈ Z) (tfb354_iterate c d n hd p)).mpr hp
        have htf : t f ∈ p.asIdeal := (mem_vanishingIdeal Z f).mp hf (comap t.toRingHom p) (hsub htp)
        exact p.asIdeal.sub_mem htf
          (p.asIdeal.smul_of_tower_mem r ((mem_vanishingIdeal Z f).mp hf _ (hsub hp)))
      have hc (i : M) : g.coeff i = ((d (.ofAdd i) : k) - r) * f.coeff i := by
        have hi := tfb354_coeff (by decide : 0 < 1) d f i
        rw [one_smul] at hi
        dsimp only [g, t]
        rw [coeff_sub_apply, coeff_smul_apply, smul_eq_mul, sub_mul, hi]
      have hlt : g.coeff.support ⊂ f.coeff.support := by
        apply (Finset.ssubset_iff_of_subset _).mpr
        · exact ⟨m, hm, by
            simp only [Finsupp.mem_support_iff, hc, r, sub_self, zero_mul, ne_eq,
              not_true_eq_false, not_false_eq_true]⟩
        · intro i hi
          rw [Finsupp.mem_support_iff, hc] at hi
          exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
      have he := ih _ hlt W hw hbw g hg rfl
      have hne' : g.coeff a ≠ 0 := by
        rw [hc]
        exact mul_ne_zero (sub_ne_zero.mpr (mt Units.ext hda)) (Finsupp.mem_support_iff.mp ha)
      exact False.elim (hne' (by rw [he]; rfl))
  rw [dense_iff_closure_eq, ← zeroLocus_vanishingIdeal_eq_closure, hzero, zeroLocus_bot]

end

section

variable {F Ω M : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
  [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

private theorem tfb354_extend (Ω : Type u) [Field Ω] [Algebra F Ω] (q : ℕ)
    (c : Multiplicative M →* Fˣ) :
    ∃ d : Multiplicative M →* Ωˣ, powerTranslateSpec Ω M q d ≫ torusBaseChangeSpec F Ω M =
      torusBaseChangeSpec F Ω M ≫ powerTranslateSpec F M q c := by
  let d := (Units.map (algebraMap F Ω).toMonoidHom).comp c
  refine ⟨d, ?_⟩
  simp only [powerTranslateSpec, torusBaseChangeSpec, splitTorus]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  have hb (m : M) : torusBaseChange F Ω M (AddMonoidAlgebra.single m 1) =
      AddMonoidAlgebra.single m 1 := by
    simp [torusBaseChange, AddMonoidAlgebra.lift_single]
  have he : ((powerTranslateHom Ω M q d).restrictScalars F).comp (torusBaseChange F Ω M) =
      (torusBaseChange F Ω M).comp (powerTranslateHom F M q c) := by
    apply AlgHom.ext
    intro f
    induction f using AddMonoidAlgebra.induction_on with
    | of m =>
      simp only [AlgHom.comp_apply, AddMonoidAlgebra.of_apply, toAdd_ofAdd, hb,
        AlgHom.restrictScalars_apply, powerTranslateHom_single]
      have hs (a : F) : AddMonoidAlgebra.single (q • m) a =
          a • AddMonoidAlgebra.single (q • m) (1 : F) := by
        rw [AddMonoidAlgebra.smul_single', mul_one]
      rw [hs, map_smul, hb, AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, hx]
  exact congrArg (fun a ↦ CommRingCat.ofHom (AlgHom.toRingHom a)) he

private theorem tfb354_geo {X : Scheme.{u}} [X.Over (specA F)]
    (S : SplitToricStructure F Ω M X) (a : End (X.asOver (specA F))) (q : ℕ)
    (c : Multiplicative M →* Fˣ)
    (h : S.rat.ι ≫ genericFibreEndo F a = powerTranslateSpec F M q c ≫ S.rat.ι) :
    ∃ d : Multiplicative M →* Ωˣ, S.geom.ι ≫ geomGenericFiberEndo F Ω a =
      powerTranslateSpec Ω M q d ≫ S.geom.ι := by
  obtain ⟨d, hd⟩ := tfb354_extend Ω q c
  let j : geomGenericFiber F Ω X ⟶ X := pullback.fst (X ↘ specA F) (specOmegaToSpecA F Ω)
  let i : genericFiber F X ⟶ X := pullback.fst (X ↘ specA F) (specFToSpecA F)
  have hι : S.geom.ι ≫ j = torusBaseChangeSpec F Ω M ≫ S.rat.ι ≫ i := by
    rw [← Category.assoc, ← S.compat, Category.assoc]
    have hj : geomFibreToGenericFibre F Ω X ≫ i = j := pullback.lift_fst _ _ _
    rw [hj]
  let ψ : X ⟶ X := a.asHom.left
  have he : geomGenericFiberEndo F Ω a ≫ j = j ≫ ψ := pullback.lift_fst _ _ _
  have hi : genericFibreEndo F a ≫ i = i ≫ ψ := pullback.lift_fst _ _ _
  have hs : geomGenericFiberEndo F Ω a ≫ geomFibreπ F Ω X = geomFibreπ F Ω X :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have ht : powerTranslateSpec Ω M q d ≫ splitTorusToSpec Ω M = splitTorusToSpec Ω M := by
    simp only [powerTranslateSpec, splitTorusToSpec, splitTorus]
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (powerTranslateHom Ω M q d).commutes)
  refine ⟨d, (IsPullback.of_hasPullback (X ↘ specA F) (specOmegaToSpecA F Ω)).hom_ext ?_ ?_⟩
  · change (S.geom.ι ≫ geomGenericFiberEndo F Ω a) ≫ j = (powerTranslateSpec Ω M q d ≫ S.geom.ι) ≫ j
    rw [Category.assoc, he, ← Category.assoc, hι, Category.assoc, Category.assoc, ← hi,
      ← Category.assoc S.rat.ι, h, Category.assoc (powerTranslateSpec F M q c),
      Category.assoc (powerTranslateSpec Ω M q d), hι, ← Category.assoc (powerTranslateSpec Ω M q d),
      hd, Category.assoc]
  · change (_ ≫ _) ≫ geomFibreπ F Ω X = (_ ≫ _) ≫ geomFibreπ F Ω X
    rw [Category.assoc, hs, Category.assoc, S.geom.ι_comp, ht]

private theorem tfb354_psi_comm {X : Scheme.{u}} [X.Over (specA F)]
    (Ω : Type u) [Field Ω] [Algebra F Ω] (L : FullLambdaStructure F X)
    (a b : (Ideal (𝓞 F))⁰) :
    geomGenericFiberEndo F Ω (L.psi a) ≫ geomGenericFiberEndo F Ω (L.psi b) =
      geomGenericFiberEndo F Ω (L.psi b) ≫ geomGenericFiberEndo F Ω (L.psi a) := by
  let P := Over.pullback (specOmegaToSpecA F Ω) ⋙ Over.forget _
  have hm (z : (Ideal (𝓞 F))⁰) :
      geomGenericFiberEndo F Ω (L.psi z) = P.map (L.psi z).asHom := by
    simp only [geomGenericFiberEndo, pullback.map, P, Functor.comp_map, Over.forget_map,
      Over.pullback_map_left, Category.comp_id]
    rfl
  have he : (L.psi a).asHom ≫ (L.psi b).asHom = (L.psi b).asHom ≫ (L.psi a).asHom := by
    have h := congrArg L.psi (mul_comm b a)
    rw [map_mul, map_mul] at h
    exact congrArg End.asHom h
  rw [hm, hm]
  exact (P.map_comp _ _).symm.trans ((congrArg P.map he).trans (P.map_comp _ _))

private theorem tfb354_stable [IsAlgClosed Ω] [CharZero Ω]
    {V : Scheme.{u}} {p : V ⟶ Spec (CommRingCat.of Ω)} (T : TorusEmbedding Ω M V p)
    (f g : V ⟶ V) (hg : Function.Surjective g) (hcomm : f ≫ g = g ≫ f)
    {q : ℕ} (hq : 1 < q) (d : Multiplicative M →* Ωˣ)
    (h : T.ι ≫ f = powerTranslateSpec Ω M q d ≫ T.ι) : T.Stable g := by
  have : IsOpenImmersion T.ι := T.isOpenImmersion
  let U := Set.range T.ι
  let P := powerTranslateSpec Ω M q d
  let Z := (T.ι ≫ g) ⁻¹' Uᶜ
  suffices hsub : Set.range (T.ι ≫ g) ⊆ U from
    ⟨IsOpenImmersion.lift T.ι _ hsub, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨x, rfl⟩
  by_contra hx
  have hb (z : splitTorus Ω M) (hz : P z ∈ Z) : z ∈ Z := by
    rintro ⟨y, hy⟩
    apply hz
    refine ⟨P y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply, hy,
      ← Scheme.Hom.comp_apply, Category.assoc, ← hcomm, ← Category.assoc, h,
      Category.assoc, Scheme.Hom.comp_apply]
  have hd : Dense Z := tfb354_dense hq d Z ⟨x, hx⟩ hb
  have hc : IsClosed Z := (IsOpenImmersion.isOpen_range T.ι).isClosed_compl.preimage
    (T.ι ≫ g).continuous
  have hdr : DenseRange (T.ι ≫ g) := hg.denseRange.comp (show DenseRange T.ι from T.dense) g.continuous
  obtain ⟨z, hz⟩ := hdr.exists_mem_open (IsOpenImmersion.isOpen_range T.ι)
    ⟨T.ι x, x, rfl⟩
  exact hc.closure_subset (hd z) hz

end

section Rigid

variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
  [IsAlgClosure F Ω]

/-- Paper: Complete Proposition B.6.3.1, p. 617 (second assertion). In the situation of
`rigid_boundary_psi_eq_powerTranslate`, every `ψ_w`, `w` a finite prime of `F`, preserves the same
open torus of `V = 𝒳_{F̄}`. -/
theorem rigid_boundary_torus_stable (X : SmoothProjectiveFullLambdaScheme F)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (S : SplitToricStructure F Ω M X.scheme)
    [IsIntegral (geomGenericFiber F Ω X.scheme)]
    [IsLocallyNoetherian (geomGenericFiber F Ω X.scheme)]
    (v : HeightOneSpectrum (𝓞 F))
    (hrigid : ∀ z, S.geom.IsBoundaryPrimeDivisor z →
      IsRigidDivisor (((Ideal.absNorm v.asIdeal : ℕ) : ℤ) • primeDivisor z))
    (w : HeightOneSpectrum (𝓞 F)) :
    S.geom.Stable (geomGenericFiberEndo F Ω (X.lambda.psi (primeIdeal w))) := by
  obtain ⟨c, hc⟩ := rigid_boundary_psi_eq_powerTranslate F Ω X M S v hrigid
  obtain ⟨d, hd⟩ := tfb354_geo S _ _ c hc
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have hn : 1 < Ideal.absNorm v.asIdeal := by
    have hn0 : 0 < Ideal.absNorm v.asIdeal := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
    have hn1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
    omega
  exact tfb354_stable S.geom _ _ (geomGenericFiberEndo_finite_surjective F Ω X w).2
    (tfb354_psi_comm Ω X.lambda (primeIdeal v) (primeIdeal w)) hn d hd

/-- Paper: Complete Proposition B.6.3.1, p. 617 (third assertion). In the situation of
`rigid_boundary_psi_eq_powerTranslate`, if `q = q_v = 2` we can take `L = F` in the cyclotomic
bound: `F_Per(𝒳) ⊆ F^cyc`. (For general `q` one has a finite `L ∋ b` with `b^{q-1} = c^{-1}`; this
is Theorem B.6.2.1 applied to the invariant torus of the second assertion, see
`rigid_boundary_periodicField_le_cyclotomic`.) -/
theorem rigid_boundary_periodicField_le_cyclotomic_of_norm_two
    (X : SmoothProjectiveFullLambdaScheme F)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (S : SplitToricStructure F Ω M X.scheme)
    [IsIntegral (geomGenericFiber F Ω X.scheme)]
    [IsLocallyNoetherian (geomGenericFiber F Ω X.scheme)]
    (v : HeightOneSpectrum (𝓞 F)) (hv : Ideal.absNorm v.asIdeal = 2)
    (hrigid : ∀ z, S.geom.IsBoundaryPrimeDivisor z →
      IsRigidDivisor (((Ideal.absNorm v.asIdeal : ℕ) : ℤ) • primeDivisor z)) :
    periodicField F Ω X.lambda ≤ cyclotomicExtension F Ω ⊥ := by
  sorry

/-- Paper: Complete Proposition B.6.3.1, p. 617 (the passage to Theorem B.6.2.1 in the text
preceding it). With a rigid boundary at one prime, the fields of all periodic points of `X_Σ`,
including those on the boundary, lie in a single `L^cyc` for a finite extension `L/F`. -/
theorem rigid_boundary_periodicField_le_cyclotomic (X : SmoothProjectiveFullLambdaScheme F)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (S : SplitToricStructure F Ω M X.scheme)
    [IsIntegral (geomGenericFiber F Ω X.scheme)]
    [IsLocallyNoetherian (geomGenericFiber F Ω X.scheme)]
    (v : HeightOneSpectrum (𝓞 F))
    (hrigid : ∀ z, S.geom.IsBoundaryPrimeDivisor z →
      IsRigidDivisor (((Ideal.absNorm v.asIdeal : ℕ) : ℤ) • primeDivisor z)) :
    ∃ L : IntermediateField F Ω, FiniteDimensional F L ∧
      periodicField F Ω X.lambda ≤ cyclotomicExtension F Ω L :=
  torus_periodicField_le_cyclotomic F Ω X
    (hasCommonInvariantTorus_of_splitToric F Ω X.toFullLambdaScheme M S
      (rigid_boundary_torus_stable F Ω X M S v hrigid))

end Rigid

/-! ### Example B.6.3.2: the hexagon -/

section

-- An automorphism of F extends to Ω. On F^cyc its extension commutes with
-- every automorphism over F, since both act by powers on roots of unity.
private theorem tfb354_commute {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
    (σ : F ≃+* F) (s : Ω ≃+* Ω)
    (hs : ∀ b, s (algebraMap F Ω b) = algebraMap F Ω (σ b)) (g : Gal(Ω/F))
    {x : Ω} (hx : x ∈ cyclotomicExtension F Ω ⊥) : g (s x) = s (g x) := by
  have hb (b : F) : g (s (algebraMap F Ω b)) = s (g (algebraMap F Ω b)) := by
    rw [g.commutes, hs, g.commutes]
  rw [cyclotomicExtension_def] at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    rcases hy with h | ⟨n, hn, hy⟩
    · obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp h
      exact hb b
    · have : NeZero n := ⟨hn.ne'⟩
      obtain ⟨i, hi⟩ : ∃ i : ℕ, g y = y ^ i :=
        map_rootsOfUnity_eq_pow_self g (rootsOfUnity.mkOfPowEq y hy)
      obtain ⟨j, hj⟩ : ∃ j : ℕ, s y = y ^ j :=
        map_rootsOfUnity_eq_pow_self s (rootsOfUnity.mkOfPowEq y hy)
      rw [hi, hj, map_pow, map_pow, hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  | algebraMap b => exact hb b
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | inv a _ ha => rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀, ha]

private theorem tfb354_square_product {F Ω : Type u} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (σ : Gal(F/ℚ))
    {b : F} {x : Ω} (hx : x ^ 2 = algebraMap F Ω b)
    (hc : x ∈ cyclotomicExtension F Ω ⊥) : IsSquare (b * σ b) := by
  let s := IsAlgClosure.equivOfEquiv Ω Ω σ.toRingEquiv
  have hs (a : F) : s (algebraMap F Ω a) = algebraMap F Ω (σ a) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω σ.toRingEquiv a
  have ht : x * s x ∈ (⊥ : IntermediateField F Ω) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F Ω)]
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro g _
    have hg : g x ^ 2 = x ^ 2 := by rw [← map_pow, hx, g.commutes]
    rw [map_mul, tfb354_commute σ.toRingEquiv s hs g hc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg with h | h
    · rw [h]
    · rw [h, map_neg, neg_mul_neg]
  obtain ⟨t, ht⟩ := IntermediateField.mem_bot.mp ht
  refine ⟨t, (algebraMap F Ω).injective ?_⟩
  rw [← sq, map_pow, ht, mul_pow, ← map_pow, hx, hs, map_mul]

-- In ℚ(√2) the only possible rational square classes becoming squares
-- are 1 and 2. In the anti-invariant case multiply the root by √2.
private theorem tfb354_conjugation {F : Type u} [Field F] [NumberField F]
    {a : F} (ha : a ^ 2 = 2) (hd : Module.finrank ℚ F = 2) :
    ∃ σ : Gal(F/ℚ), σ a = -a ∧
      ∀ d : ℚ, ¬ IsSquare d → ¬ IsSquare (2 * d) → ¬ IsSquare (algebraMap ℚ F d) := by
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hd⟩
  have : Algebra.IsSeparable ℚ F := Algebra.IsSeparable.of_integral ℚ F
  have hcard : Nat.card Gal(F/ℚ) = 2 := (IsGalois.card_aut_eq_finrank ℚ F).trans hd
  obtain ⟨σ, _, hσ⟩ := (Nat.card_eq_two_iff' 1).mp hcard
  have fixed (t : F) (ht : σ t = t) (d : ℚ) (h : t ^ 2 = algebraMap ℚ F d) : IsSquare d := by
    have hmem : t ∈ (⊥ : IntermediateField ℚ F) := by
      rw [← IsGalois.fixedField_top]
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      intro g _
      by_cases he : g = 1
      · rw [he]; rfl
      · rw [hσ g he, ht]
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hmem
    refine ⟨r, (algebraMap ℚ F).injective ?_⟩
    rw [← sq, map_pow, hr, h]
  have hneg : σ a = -a := by
    have hsa : σ a ^ 2 = a ^ 2 := by rw [← map_pow, ha, map_ofNat]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsa).resolve_left fun he ↦ ?_
    have hn : ¬ IsSquare (2 : ℚ) := by norm_num
    exact hn (fixed a he 2 (by rw [ha, map_ofNat]))
  refine ⟨σ, hneg, fun d h1 h2 ⟨t, ht⟩ ↦ ?_⟩
  have ht' : t ^ 2 = algebraMap ℚ F d := by rw [sq, ht]
  have hst : σ t ^ 2 = t ^ 2 := by rw [← map_pow, ht', σ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hst with he | he
  · exact h1 (fixed _ he d ht')
  · exact h2 (fixed (a * t) (by rw [map_mul, hneg, he, neg_mul_neg]) _
      (by rw [mul_pow, ha, ht', map_mul, map_ofNat]))

private theorem tfb354_fourth_root {F Ω : Type u} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {a : F} (ha : a ^ 2 = 2)
    (hd : Module.finrank ℚ F = 2) {x : Ω} (hx : x ^ 4 = 2) :
    x ∉ cyclotomicExtension F Ω ⊥ := by
  have hs : (x ^ 2) ^ 2 = (algebraMap F Ω a) ^ 2 := by
    rw [← pow_mul, ← map_pow, ha, map_ofNat]
    exact hx
  obtain ⟨b, hb, hb'⟩ : ∃ b : F, b ^ 2 = 2 ∧ x ^ 2 = algebraMap F Ω b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact ⟨a, ha, h⟩
    · exact ⟨-a, (neg_sq _).trans ha, by rw [map_neg, h]⟩
  obtain ⟨σ, hσ, hn⟩ := tfb354_conjugation hb hd
  intro hc
  have h := tfb354_square_product σ hb' hc
  rw [hσ, mul_neg, ← sq, hb] at h
  apply hn (-2) (not_isSquare_of_neg (by norm_num)) (not_isSquare_of_neg (by norm_num))
  rw [map_neg, map_ofNat]
  exact h

private theorem tfb354_norm_two {F : Type u} [Field F] [NumberField F]
    {a : F} (ha : a ^ 2 = 2) (hd : Module.finrank ℚ F = 2) :
    ∃ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal = 2 := by
  have h : a ^ 2 = algebraMap ℤ F (2 : ℤ) := by rw [ha, map_ofNat]
  let b := NumberField.integralSqrt h
  let P := Ideal.span {b}
  have hs : P ^ 2 = Ideal.span {((2 : ℕ) : 𝓞 F)} := by
    dsimp only [P, b]
    rw [Ideal.span_singleton_pow, NumberField.integralSqrt_sq, map_ofNat, Nat.cast_ofNat]
  have hn : Ideal.absNorm P = 2 := by
    have hh := congrArg Ideal.absNorm hs
    rw [map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank, hd] at hh
    exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hh
  have hp : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hn]; exact Nat.prime_two)
  have hne : P ≠ ⊥ := fun hP ↦ (by decide : (0 : ℕ) ≠ 2) (by rwa [hP, Ideal.absNorm_bot] at hn)
  exact ⟨⟨P, hp, hne⟩, hn⟩

end

section Hexagon

open AlgebraicCycle

variable {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V]

/-- Paper: Complete Example B.6.3.2, p. 618 (the intersection numbers `D' · D`). An abstract
intersection pairing on the Weil divisors of the integral scheme `V` (a smooth projective surface
in the example), with exactly the properties used in the example: it is symmetric and bilinear,
invariant under linear equivalence, and nonnegative on two distinct prime divisors.
Deviation: Mathlib has no intersection theory. The genuine intersection numbers of a smooth
projective surface are an instance of this structure, and the argument of the example uses only
these properties, so universal statements over all such pairings are the printed statements. -/
structure IntersectionPairing (V : Scheme.{u}) [IsIntegral V] [IsLocallyNoetherian V] where
  /-- The intersection number on Weil divisors. -/
  pair : weilDivisors V ℤ →+ weilDivisors V ℤ →+ ℤ
  /-- Symmetry. -/
  pair_comm : ∀ D E : weilDivisors V ℤ, pair D E = pair E D
  /-- Invariance under linear equivalence. -/
  pair_linearlyEquivalent : ∀ D D' E : weilDivisors V ℤ,
    LinearlyEquivalent (D : AlgebraicCycle V ℤ) (D' : AlgebraicCycle V ℤ) → pair D E = pair D' E
  /-- Distinct prime divisors have nonnegative intersection number. -/
  pair_nonneg : ∀ (z w : V) (hz : Order.coheight z = 1) (hw : Order.coheight w = 1), z ≠ w →
    0 ≤ pair (primeWeilDivisor z hz) (primeWeilDivisor w hw)

section

open Function.locallyFinsuppWithin

-- The affine Hartogs argument, using the intersection of the height-one
-- localizations of a normal Noetherian domain (Stacks, Tag 031T).
private theorem tfb354_local {A B K : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [Field K] [Algebra A B] [Algebra A K] [Algebra B K] [IsScalarTower A B K]
    [IsFractionRing A K] (q : PrimeSpectrum A) [IsLocalization.AtPrime B q.asIdeal]
    {f : K} (hf : ∃ b : B, algebraMap B K b = f) :
    f ∈ Localization.subalgebra.ofField K _ q.asIdeal.primeCompl_le_nonZeroDivisors := by
  let g := Localization.mapToFractionRing K _ B q.asIdeal.primeCompl_le_nonZeroDivisors
  have he : g.toRingHom = algebraMap B K := IsLocalization.ringHom_ext q.asIdeal.primeCompl
    ((g.comp_algebraMap).trans (IsScalarTower.algebraMap_eq A B K))
  obtain ⟨b, rfl⟩ := hf
  exact (Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField K _
    q.asIdeal.primeCompl_le_nonZeroDivisors B _).mp ⟨b, RingHom.congr_fun he b⟩

private theorem tfb354_affine [IsNormal V] (U : V.affineOpens) [Nonempty U.val]
    {f : V.functionField} (h : ∀ z, Order.coheight z = 1 → 0 ≤ Scheme.ord f z) :
    ∃ a : Γ(V, U.val), V.germToFunctionField U.val a = f := by
  have hU : IsAffineOpen U.val := U.property
  have : IsDomain Γ(V, U.val) := AlgebraicGeometry.IsIntegral.component_integral U.val
  have : IsNoetherianRing Γ(V, U.val) := IsLocallyNoetherian.component_noetherian U
  have : IsIntegrallyClosed Γ(V, U.val) :=
    (isNormal_iff_forall_affineOpen_normal V).mp inferInstance U inferInstance
  have : IsFractionRing Γ(V, U.val) V.functionField :=
    functionField_isFractionRing_of_isAffineOpen V _ hU
  suffices f ∈ (⊥ : Subalgebra Γ(V, U.val) V.functionField) from Algebra.mem_bot.mp this
  rw [← (associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot
    (R := Γ(V, U.val)) V.functionField).2.1]
  refine Algebra.mem_iInf.mpr fun q ↦ Algebra.mem_iInf.mpr fun hq ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x : U.val, hU.primeIdealOf x = q := by
    let y : ↥(Spec Γ(V, U.val)) := q
    refine ⟨hU.isoSpec.inv.base y, ?_⟩
    exact congrArg (fun g : Spec Γ(V, U.val) ⟶ Spec Γ(V, U.val) ↦ g y)
      hU.isoSpec.inv_hom_id
  have hc : Order.coheight (x : V) = 1 := by
    rw [show (x : V) = U.val.ι.base x from rfl,
      coheight_eq_of_isOpenImmersion U.val.ι (x := x),
      ← coheight_eq_of_isOpenImmersion hU.isoSpec.hom (x := x),
      ← idealHeight_eq_coheight, show hU.isoSpec.hom.base x = q from hx, hq]
  have : IsLocalization.AtPrime (V.presheaf.stalk x.val) q.asIdeal := by
    rw [← hx]
    exact hU.isLocalization_stalk x
  have hd : ringKrullDim (V.presheaf.stalk x.val) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hc]
    rfl
  let R := V.presheaf.stalk x.val
  have hR : IsNoetherianRing R ∧ IsLocalRing R ∧ IsDomain R ∧ IsIntegrallyClosed R ∧
      ringKrullDim R = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, IsNormal.stalk_normal _, hd⟩
  have hdvr : ∃ _ : IsDomain R, IsDiscreteValuationRing R :=
    ((isDiscreteValuationRing_tfae R).out 5 1).mp hR
  have : IsDiscreteValuationRing (V.presheaf.stalk x.val) := hdvr.choose_spec
  exact tfb354_local (B := V.presheaf.stalk x.val) q
    ((Scheme.exists_algebraMap_eq_iff_ord_nonneg f).mpr (h _ hc))

private theorem tfb354_noZeros {k : Type u} [Field k] (p : V ⟶ Spec (CommRingCat.of k))
    [IsProper p] [Smooth p] {f : V.functionField} (hf : f ≠ 0)
    (h : ∀ z, Order.coheight z = 1 → 0 ≤ Scheme.ord f z) (z : V) : Scheme.ord f z = 0 := by
  have : IsNormal V := isNormal_of_isRegular V (isRegular_of_smooth_over_field p)
  have : Nonempty (⊤ : V.Opens) := ⟨⟨z, trivial⟩⟩
  have hglob : ∃ a : Γ(V, ⊤), V.germToFunctionField ⊤ a = f := by
    apply exists_germToFunctionField_eq_of_forall_mem_range
    intro x
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x.val) (U := ⊤) trivial
    have : Nonempty U := ⟨⟨_, hx⟩⟩
    obtain ⟨a, ha⟩ := tfb354_affine (V := V) ⟨U, hU⟩ h
    exact ⟨_, (Scheme.algebraMap_germ_eq_germToFunctionField V hx a).trans ha⟩
  obtain ⟨a, rfl⟩ := hglob
  have ha : a ≠ 0 := fun he ↦ hf (by rw [he]; exact map_zero (V.germToFunctionField ⊤).hom)
  exact Scheme.ord_of_isUnit (isUnit_iff_exists_inv.mpr
    ((isField_of_universallyClosed k p).mul_inv_cancel ha)) (x := z) trivial

open scoped Classical in
private theorem tfb354_prime_apply (x z : V) (n : ℤ) :
    (n • primeDivisor x) z = if z = x then n else 0 := by
  classical
  simp only [primeDivisor, coe_zsmul, Pi.smul_apply, single_apply, zsmul_eq_mul,
    mul_ite, mul_one, mul_zero, Int.cast_id]

-- Apply the functional D ↦ D · D_z + D(z) to the expansion into prime divisors.
private theorem tfb354_positive [CompactSpace V] (E : weilDivisors V ℤ)
    (he : ∀ z, 0 ≤ E.val z) (φ : weilDivisors V ℤ →+ ℤ)
    (hφ : ∀ z hz, 0 ≤ φ (primeWeilDivisor z hz)) : 0 ≤ φ E := by
  classical
  let s := E.val.finite_support.toFinset
  let D (x : V) : weilDivisors V ℤ :=
    if h : Order.coheight x = 1 then E.val x • primeWeilDivisor x h else 0
  have hD : ∑ x ∈ s, D x = E := by
    apply (weilDivisors V ℤ).subtype_injective
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) (sum_apply_smul_single_eq_self_on_univ
      E.val.finite_support)
    intro x hx
    have h : Order.coheight x = 1 := IsWeilDivisor.coheight_eq_one E.property
      (E.val.finite_support.mem_toFinset.mp hx)
    simp only [D, h, ↓reduceDIte]
    apply Function.locallyFinsuppWithin.ext
    intro y
    exact (tfb354_prime_apply x y (E.val x)).trans single_apply.symm
  rw [← hD, map_sum]
  apply Finset.sum_nonneg
  intro x _
  dsimp only [D]
  split
  · rw [map_zsmul, zsmul_eq_mul]
    exact mul_nonneg (he _) (hφ _ _)
  · rw [map_zero]

end

/-- Paper: Complete Example B.6.3.2, p. 618 ("If `D` is one of the six curves and `D' ∈ |qD|` is
effective, `D'·D = -q < 0` forces `D` to occur in `D'`. Repetition on `D' - D` gives `D' = qD`").
On a smooth proper integral scheme `V` over a field, a prime divisor `D` of self-intersection
`-1` is rigid in every multiple: `qD` is the sole effective divisor in its complete linear
system. -/
theorem isRigidDivisor_of_selfIntersection {k : Type u} [Field k]
    (p : V ⟶ Spec (CommRingCat.of k)) (hp : IsProper p) (hs : Smooth p)
    (ip : IntersectionPairing V) (z : V) (hz : Order.coheight z = 1)
    (hself : ip.pair (primeWeilDivisor z hz) (primeWeilDivisor z hz) = -1) (q : ℕ) :
    IsRigidDivisor ((q : ℤ) • primeDivisor z) := by
  classical
  have : CompactSpace V := (quasiCompact_iff_compactSpace p).mp inferInstance
  let D := primeWeilDivisor z hz
  have hD : IsWeilDivisor ((q : ℤ) • primeDivisor z) :=
    (weilDivisors V ℤ).zsmul_mem D.property _
  refine ⟨hD, fun y ↦ ?_, fun E hE he hlin ↦ ?_⟩
  · rw [tfb354_prime_apply]
    split <;> simp only [Int.natCast_nonneg, le_refl]
  let B : weilDivisors V ℤ := ⟨E, hE⟩
  let ev : weilDivisors V ℤ →+ ℤ :=
    { toFun := fun A ↦ A.val z
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hpos : 0 ≤ (ip.pair D + ev) B := by
    apply tfb354_positive B he
    intro y hy
    by_cases heq : z = y
    · subst y
      have h1 : ev D = 1 := Function.locallyFinsuppWithin.single_apply.trans (ite_eq_left rfl)
      exact (show 0 ≤ ip.pair D D + ev D by rw [h1, hself]; decide)
    · have h0 : ev (primeWeilDivisor y hy) = 0 :=
        Function.locallyFinsuppWithin.single_apply.trans (ite_eq_right heq)
      rw [AddMonoidHom.add_apply, h0, add_zero]
      exact ip.pair_nonneg _ _ _ _ heq
  have hpair := ip.pair_linearlyEquivalent ((q : ℤ) • D) B D hlin
  have hb : ev B = E z := rfl
  rw [AddMonoidHom.add_apply, hb, ip.pair_comm D, ← hpair, map_zsmul,
    AddMonoidHom.zsmul_apply, zsmul_eq_mul, Int.cast_id, hself] at hpos
  obtain ⟨-, -, f, hf, h⟩ := hlin
  have hord (y) (hy : Order.coheight y = 1) : 0 ≤ Scheme.ord f y := by
    have heq := h y hy
    rw [tfb354_prime_apply] at heq
    split at heq
    · subst y
      omega
    · rw [zero_add] at heq
      exact heq ▸ he y
  apply Function.locallyFinsuppWithin.ext
  intro y
  by_cases hy : Order.coheight y = 1
  · rw [h y hy, tfb354_noZeros p hf hord y, add_zero]
  · exact (not_ne_iff.mp (mt hE.coheight_eq_one hy)).trans
      (not_ne_iff.mp (mt hD.coheight_eq_one hy)).symm

variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
  [IsAlgClosure F Ω]

/-- Paper: Complete Example B.6.3.2, p. 618, (B:eq:hexagon-field). Let `F = ℚ(√2)` and let
`𝒳/𝒪_F` be a smooth projective scheme with geometrically connected fibres and a full
`Λ`-structure, whose generic fibre is a split toric surface (character lattice of rank two) with
exactly six invariant prime divisors, each of self-intersection `-1` (the split del Pezzo surface of
degree six, the hexagon of `(-1)`-curves `E_i`, `L_{ij}`). Then `F_Per(𝒳) ⊆ F^cyc` and no
`F(x)` with `x⁴ = 2` is contained in `F_Per(𝒳)`; in particular `F(∜2) ⊄ F_Per(𝒳)`.
The statement holds for every full `Λ`-structure on `𝒳`, since `𝒳.lambda` is arbitrary.
Deviation: this is the abstract helper. It is stated for every smooth projective model whose
generic fibre is a split toric surface with six boundary curves of self-intersection `-1` for an
intersection pairing in the sense of `IntersectionPairing`; it does not identify the model. The
printed example is the specialization `hexagon_all_lifts` to the blow-up of `ℙ²_{𝒪_F}` at the
three coordinate sections, and `hexagon_joint_witness` shows the hypotheses are jointly satisfiable
for that blow-up. The adjacency of the hexagon is not used by the argument. -/
theorem hexagon_periodicField_bound
    (hF : ∃ a : F, a ^ 2 = 2) (hdeg : Module.finrank ℚ F = 2)
    (X : SmoothProjectiveFullLambdaScheme F)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (hM : Module.finrank ℤ M = 2)
    (S : SplitToricStructure F Ω M X.scheme)
    [IsIntegral (geomGenericFiber F Ω X.scheme)]
    [IsLocallyNoetherian (geomGenericFiber F Ω X.scheme)]
    (ip : IntersectionPairing (geomGenericFiber F Ω X.scheme))
    (hsix : {z | S.geom.IsBoundaryPrimeDivisor z}.ncard = 6)
    (hself : ∀ (z : geomGenericFiber F Ω X.scheme) (hz : S.geom.IsBoundaryPrimeDivisor z),
      ip.pair (primeWeilDivisor z hz.1) (primeWeilDivisor z hz.1) = -1) :
    periodicField F Ω X.lambda ≤ cyclotomicExtension F Ω ⊥ ∧
      ∀ x : Ω, x ^ 4 = 2 → ¬ IntermediateField.adjoin F {x} ≤ periodicField F Ω X.lambda := by
  -- Rigidity only uses the self-intersections, independently of the boundary count and rank.
  clear hM hsix
  obtain ⟨a, ha⟩ := hF
  obtain ⟨v, hv⟩ := tfb354_norm_two ha hdeg
  have hsq := IsPullback.of_hasPullback (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)
  have hp : IsProper (geomFibreπ F Ω X.scheme) :=
    MorphismProperty.of_isPullback (P := @IsProper) hsq (SmoothProjectiveFullLambdaScheme.isProper F X)
  have hs : Smooth (geomFibreπ F Ω X.scheme) :=
    MorphismProperty.of_isPullback (P := @Smooth) hsq X.smooth
  have hle := rigid_boundary_periodicField_le_cyclotomic_of_norm_two F Ω X M S v hv
    (fun z hz ↦ isRigidDivisor_of_selfIntersection _ hp hs ip z hz.1 (hself z hz) _)
  exact ⟨hle, fun x hx hxle ↦ tfb354_fourth_root ha hdeg hx
    (hle (hxle (IntermediateField.mem_adjoin_simple_self F x)))⟩

end Hexagon

/-! ### Example B.6.3.2 on the actual blow-up -/

section HexagonBlowup

open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Paper: Complete Example B.6.3.2, p. 618. The blow-up of `ℙ²_{𝒪_F}` at the three coordinate
sections, as a scheme over `Spec 𝒪_F`. On chart `i` of `ℙ²`, setting both ratios `X_j / X_i` to
zero gives the `i`-th coordinate section `s i`; the intersection of the three kernels cuts out
their union, and the blow-up is taken along it. -/
@[expose] def coordinateBlowup (F : Type) [Field F] [NumberField F] :
    Over (specA F) :=
  let R := 𝓞 F
  let s (i : Fin 3) :=
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval (R := R) (fun _ : {j : Fin 3 // j ≠ i} ↦ (0 : R)))) ≫
    Spec.map (CommRingCat.ofHom (chartEquiv R 2 i).symm.toRingHom) ≫
    (affineChartCover R 2).openCover.f i
  Over.mk (blowUpToBase (⨅ i : Fin 3, (s i).ker) ≫ projToSpecCoeff R 2)

/-- Paper: Complete Example B.6.3.2, p. 618. Joint non-vacuity of `hexagon_periodicField_bound`:
for `F = ℚ(√2)` there is a smooth projective full `Λ`-scheme isomorphic over `𝒪_F` to the blow-up
`coordinateBlowup F`, with a split toric structure of rank two (the six boundary curves in cyclic
order `E₁, L₁₂, E₂, L₂₃, E₃, L₁₃` with self-intersection `-1`, adjacent products `1`, others `0`),
a finite prime of norm `2`, toric power lifts `ψ_a = [N a]`, stability of the torus under every
`ψ_w`, and rigid `2 D_i` for every boundary divisor. -/
theorem hexagon_joint_witness :
    letI := realQuadraticTwo_numberField
    let K := ↥realQuadraticTwo
    let C := AlgebraicClosure K
    (∃ a : K, a ^ 2 = 2) ∧ Module.finrank ℚ K = 2 ∧
    ∃ (X : SmoothProjectiveFullLambdaScheme K)
      (_ : X.scheme.asOver (specA K) ≅ coordinateBlowup K)
      (S : SplitToricStructure K C (ℤ × ℤ) X.scheme)
      (_ : IsIntegral (geomGenericFiber K C X.scheme))
      (_ : IsLocallyNoetherian (geomGenericFiber K C X.scheme))
      (ip : IntersectionPairing (geomGenericFiber K C X.scheme))
      (v : HeightOneSpectrum (𝓞 K)),
      Module.finrank ℤ (ℤ × ℤ) = 2 ∧
      IsProper (geomFibreπ K C X.scheme) ∧ Smooth (geomFibreπ K C X.scheme) ∧
      Ideal.absNorm v.asIdeal = 2 ∧
      {z | S.geom.IsBoundaryPrimeDivisor z}.ncard = 6 ∧
      (∀ z (hz : S.geom.IsBoundaryPrimeDivisor z),
        ip.pair (primeWeilDivisor z hz.1) (primeWeilDivisor z hz.1) = -1) ∧
      (∃ e : Fin 6 ≃ {z // S.geom.IsBoundaryPrimeDivisor z},
        let D := fun i ↦ primeWeilDivisor (e i).val (e i).property.1
        ∀ i j, i ≠ j → ip.pair (D i) (D j) =
          if i + 1 = j ∨ j + 1 = i then 1 else 0) ∧
      (∀ a : (Ideal (𝓞 K))⁰,
        S.rat.ι ≫ genericFibreEndo K (X.lambda.psi a) =
          powerTranslateSpec K (ℤ × ℤ) (Ideal.absNorm a.val) 1 ≫ S.rat.ι) ∧
      (∀ w : HeightOneSpectrum (𝓞 K),
        S.geom.Stable (geomGenericFiberEndo K C (X.lambda.psi (primeIdeal w)))) ∧
      (∀ z, S.geom.IsBoundaryPrimeDivisor z →
        IsRigidDivisor ((2 : ℤ) • primeDivisor z)) := by
  sorry

section

private theorem tfb354_frobenius {X Y : Scheme.{u}} (e : X ≅ Y) {q : ℕ} {g : Y ⟶ Y}
    (hg : IsPowerFrobenius q g) :
    IsPowerFrobenius q (e.hom ≫ g ≫ e.inv) := by
  obtain ⟨hg, hgApp⟩ := hg
  have h : ∀ x : X, (e.hom ≫ g ≫ e.inv) x = x := by
    intro x
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hg, ← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  refine ⟨h, fun U s ↦ ?_⟩
  let V := e.inv ⁻¹ᵁ U
  have hi : V ≤ e.inv ⁻¹ᵁ U := le_rfl
  have hh : U ≤ e.hom ⁻¹ᵁ V := by
    intro x hx
    change (e.hom ≫ e.inv) x ∈ U
    rw [e.hom_inv_id]
    exact hx
  have hgV : V ≤ g ⁻¹ᵁ V := fun y hy ↦ show g y ∈ V by rw [hg]; exact hy
  have hgi : V ≤ (g ≫ e.inv) ⁻¹ᵁ U := hgV
  have he : e.inv.appLE U V hi ≫ e.hom.appLE V U hh = 𝟙 _ := by
    have hid (f : X ⟶ X) (hf : f = 𝟙 X) (hU : U ≤ f ⁻¹ᵁ U) :
        f.appLE U U hU = 𝟙 _ := by
      subst f
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (Category.id_comp _).trans (X.presheaf.map_id _)
    exact (Scheme.Hom.appLE_comp_appLE e.hom e.inv U V U hi hh).trans (hid _ e.hom_inv_id _)
  rw [← Scheme.Hom.appLE_comp_appLE e.hom (g ≫ e.inv) U V U hgi hh,
    ← Scheme.Hom.appLE_comp_appLE g e.inv U V V hi hgV,
    CommRingCat.comp_apply, CommRingCat.comp_apply, hgApp, map_pow,
    ← CommRingCat.comp_apply, he, CommRingCat.id_apply]

variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
  {X Y : Scheme.{u}} [X.Over (specA F)] [Y.Over (specA F)]

private theorem tfb354_residue (v : HeightOneSpectrum (𝓞 F))
    (φ : End (X.asOver (specA F))) :
    residueFiberEndo F φ v =
      ((Over.pullback (specResidueToSpecA F v) ⋙ Over.forget _).map φ.asHom) := by
  simp only [residueFiberEndo, pullback.map, Functor.comp_map, Over.forget_map,
    Over.pullback_map_left, Category.comp_id]
  rfl

private theorem tfb354_conj_frob (e : X.asOver (specA F) ≅ Y.asOver (specA F))
    (L : FullLambdaStructure F Y) (v : HeightOneSpectrum (𝓞 F)) :
    IsPowerFrobenius (Ideal.absNorm v.asIdeal)
      (residueFiberEndo F (e.symm.conj (L.psi (primeIdeal v))) v) := by
  have hg := L.frobenius v
  rw [tfb354_residue] at hg
  rw [tfb354_residue, Iso.conj_apply_asHom, Functor.map_comp, Functor.map_comp]
  exact tfb354_frobenius
    ((Over.pullback (specResidueToSpecA F v) ⋙ Over.forget _).mapIso e) hg

private theorem tfb354_pointField (x : GeomPoint F Ω X) (y : GeomPoint F Ω Y)
    (f : X ⟶ Y) (h : x.val ≫ f = y.val) :
    geomPointField F y ≤ geomPointField F x := by
  let g : Spec (CommRingCat.of Ω) ⟶ X := x.val
  have hcomp := (Scheme.SpecToEquivOfField_apply_snd Ω Y (g ≫ f)).trans
    ((Scheme.descResidueField_stalkClosedPointTo_comp f g).trans
      (congrArg (f.residueFieldMap (g (IsLocalRing.closedPoint Ω)) ≫ ·)
        (Scheme.SpecToEquivOfField_apply_snd Ω X g).symm))
  rw [geomPointField, geomPointField, ← h]
  refine IntermediateField.adjoin_le_iff.mpr fun z ⟨b, hb⟩ ↦
    IntermediateField.subset_adjoin F _ ⟨(f.residueFieldMap (g (IsLocalRing.closedPoint Ω))).hom b, ?_⟩
  exact (congrArg (fun k ↦ k.hom b) hcomp).symm.trans hb

private theorem tfb354_transport (e : X.asOver (specA F) ≅ Y.asOver (specA F))
    (L : FullLambdaStructure F Y) (hflat : Flat (X ↘ specA F))
    (hsep : IsSeparated (X ↘ specA F)) :
    ∃ L' : FullLambdaStructure F X, periodicField F Ω L ≤ periodicField F Ω L' := by
  let L' : FullLambdaStructure F X :=
    ⟨hflat, hsep, e.symm.conj.toMonoidHom.comp L.psi, tfb354_conj_frob e L⟩
  refine ⟨L', iSup_le fun I ↦ iSup_le fun S ↦ iSup_le fun y ↦ iSup_le fun hy ↦ ?_⟩
  have : IsSeparated (Y ↘ specA F) := L.separated_over
  let i : X ⟶ Y := e.hom.left
  let j : Y ⟶ X := e.inv.left
  have hj : j ≫ (X ↘ specA F) = Y ↘ specA F := Over.w e.inv
  let x : GeomPoint F Ω X := ⟨y.val ≫ j, (Category.assoc y.val j (X ↘ specA F)).trans
    ((congrArg (y.val ≫ ·) hj).trans y.property)⟩
  have he : j ≫ i = 𝟙 Y := congrArg (fun m ↦ m.left) e.inv_hom_id
  have hxy : x.val ≫ i = y.val :=
    (Category.assoc y.val j i).trans ((congrArg (y.val ≫ ·) he).trans (Category.comp_id _))
  have hx : x ∈ periodicGeomPoints F Ω L' I S := by
    apply (mem_periodicGeomPoints_iff F Ω L' I S x).mpr
    intro b c hbc
    have h (a) : x.val ≫ (L'.psi a).asHom.left =
        (y.val ≫ (L.psi a).asHom.left) ≫ j := by
      let f : Y ⟶ Y := (L.psi a).asHom.left
      exact (Category.assoc x.val i (f ≫ j)).symm.trans
        ((congrArg (· ≫ f ≫ j) hxy).trans (Category.assoc y.val f j).symm)
    rw [h, h, (mem_periodicGeomPoints_iff F Ω L I S y).mp hy b c hbc]
  have hle : geomPointField F x ≤ periodicFieldAt F Ω L' I S :=
    le_iSup₂ (f := fun z (_ : z ∈ periodicGeomPoints F Ω L' I S) ↦ geomPointField F z) x hx
  exact (tfb354_pointField x y _ hxy).trans
    (hle.trans (le_iSup₂ (f := periodicFieldAt F Ω L') I S))

end

/-- Paper: Complete Example B.6.3.2, p. 618. For `F = ℚ(√2)` (`realQuadraticTwo`) and the blow-up
of `ℙ²_{𝒪_F}` at the three coordinate sections, **every** full `Λ`-structure on it satisfies
`F_Per ⊆ F^cyc` and `F(x) ⊄ F_Per` for every `x` with `x⁴ = 2`; in particular `F(∜2) ⊄ F_Per`. -/
theorem hexagon_all_lifts :
    letI := realQuadraticTwo_numberField
    let K := ↥realQuadraticTwo
    let C := AlgebraicClosure K
    let B := coordinateBlowup K
    letI : B.left.Over (specA K) := ⟨B.hom⟩
    ∀ L : FullLambdaStructure K B.left,
      periodicField K C L ≤ cyclotomicExtension K C ⊥ ∧
      ∀ x : C, x ^ 4 = 2 → ¬ IntermediateField.adjoin K {x} ≤ periodicField K C L := by
  let := realQuadraticTwo_numberField
  let K := ↥realQuadraticTwo
  let C := AlgebraicClosure K
  let B := coordinateBlowup K
  let : B.left.Over (specA K) := ⟨B.hom⟩
  refine fun L ↦ ?_
  obtain ⟨hF, hd, X, e, S, hint, hnoeth, ip, v, hr, _, _, _, hsix, hself, _⟩ :=
    hexagon_joint_witness
  obtain ⟨L', hle⟩ := tfb354_transport (F := K) (Ω := C) (X := X.scheme) (Y := B.left)
    e L X.flat X.separated
  let X' : SmoothProjectiveFullLambdaScheme K := { X with lambda := L' }
  have hbound := hexagon_periodicField_bound K C hF hd X' (ℤ × ℤ) hr S ip hsix hself
  exact ⟨hle.trans hbound.1, fun x hx he ↦ hbound.2 x hx (he.trans hle)⟩

end HexagonBlowup

/-! ### Joint witness for Lemma B.6.1.1 -/

/-- Paper: Complete Lemma B.6.1.1, p. 616. Joint non-vacuity of the hypotheses of the lemma for the
printed worked example, with `L = F`: for `F = ℚ(√2)` (degree `2 > 1` over `ℚ`) and `a = √2` the
field `E = F(√(3 - a))` has degree two over `F`, splits at both real places of `F` (`3 ± √2 > 0`),
and is not contained in `F^cyc`. -/
theorem quadratic_joint_witness :
    letI := realQuadraticTwo_numberField
    let K := ↥realQuadraticTwo
    let C := AlgebraicClosure K
    ∃ (a : K) (x : C), a ^ 2 = 2 ∧ x ^ 2 = algebraMap K C (3 - a) ∧
      let E := IntermediateField.adjoin K {x}
      1 < Module.finrank ℚ K ∧ Module.finrank K E = 2 ∧
      SplitsAtRealPlaces K C E ∧ ¬ E ≤ cyclotomicExtension K C ⊥ := by
  let := realQuadraticTwo_numberField
  let K := ↥realQuadraticTwo
  let C := AlgebraicClosure K
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  let a : K := ⟨α, IntermediateField.subset_adjoin ℚ _ hα⟩
  have ha : a ^ 2 = 2 := Subtype.ext hα
  have hd : Module.finrank ℚ K = 2 := realQuadraticTwo_degree
  obtain ⟨σ, hσ, hn⟩ := tfb354_conjugation ha hd
  have hprod : ¬ IsSquare ((3 - a) * σ (3 - a)) := by
    have he : (3 - a) * σ (3 - a) = algebraMap ℚ K 7 := by
      rw [map_sub, map_ofNat, hσ, sub_neg_eq_add, mul_comm, ← sq_sub_sq, ha, map_ofNat]
      norm_num
    rw [he]
    exact hn 7 (by norm_num) (by norm_num)
  have hns : ¬ IsSquare (3 - a) := by
    rintro ⟨y, hy⟩
    apply hprod
    rw [hy, map_mul, mul_mul_mul_comm]
    exact ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K C (3 - a)) two_pos
  refine ⟨a, x, ha, hx, by rw [hd]; decide, (tfb312_quadratic hx hns).1,
    tfb312_splits hx hns ?_, fun h ↦ hprod (tfb354_square_product σ hx
      (h (IntermediateField.mem_adjoin_simple_self K x)))⟩
  intro ρ
  have hρ : ρ a ^ 2 = 2 := by rw [← map_pow, ha, map_ofNat]
  rw [map_sub, map_ofNat]
  nlinarith [sq_nonneg (ρ a - 1)]

end Masullo.AppendixB.TorusFieldBound
