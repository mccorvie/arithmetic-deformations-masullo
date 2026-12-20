module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField_Datum
import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §8.1, pp. 28–29 (TeX lines 2729–2833), first part. The local fields and the
two parts of the level (Definition 8.1, (8.1.1)) and the local division field and its
Lubin–Tate reciprocity (Definition 8.2, (8.1.2)–(8.1.3)). The complementary division labels,
the sign torsor and the unramified factors (Definition 8.3, Lemma 8.4) and §§8.2–8.3 are in
Sec8b; the integral orders of §8.4 are in Sec8.

The literature input of (8.1.3) is isolated on an abstract local interface
(`RelativeLubinTateDatum`, `relativeLubinTate_reciprocity`) that mentions none of the global
objects `Ground`, `CoherentGenerators`, `IntegralModel` or `normParameter`; the statements
about the division field of an integral model (`localDivisionField_isAbelianGalois`, …) are
project theorems, to be derived from it through the local formal module of Sec1 and the norm
parameter of Sec2a.

Encoding.
* K = F_v and L = H_w are `v.adicCompletion F` and `w.adicCompletion H`; their integers are
  the adic completion integers, and the inclusion of integers is the continuous map
  `LocalGround.intMap`. An `Algebra K L` is compatible when it extends that map
  (`IsCompatibleCompletion`).
* An algebraic closure L̄ of L is a field Ω with `[Algebra L Ω] [IsAlgClosure L Ω]`. The
  geometric generic points of G_w[𝔭^m] are the L-algebra maps L ⊗_{𝒪_L} D → Ω out of the
  division algebra D = 𝒪_L⟦X⟧/([𝔭^m]) of Definition 3.1 (as in Lemma 3.2). The scalar
  [a]P of a point is recorded by its coordinate, P evaluated at the series [a](X)
  (`IsScalarDivisionPoint`).
* Local class field theory is not in Mathlib. The local reciprocity map is the interface
  `IsLocalArtinMap`: a choice rec(x) ∈ Gal(Ω/K) of lifts, multiplicative on every finite
  abelian subextension, killing the norms from each such subextension on it, and acting on
  the residue field as arithmetic Frobenius at each uniformizer. These conditions determine
  rec on every finite abelian extension (`IsLocalArtinMap.eq_on_abelian`). The residue
  action is read on the integral closure of 𝒪_K in Ω through its non-units
  (`IsLocalNonunit`), since that closure is local.
* Functoriality of local reciprocity under norms (rec_L(x) = rec_K(N_{L/K} x) on abelian
  extensions of K) is the separate standard result `IsLocalArtinMap.norm_functorial`, since
  `IsLocalArtinMap` concerns one field at a time. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

universe uF uH

section Sec8aHelpers

open HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

/-- The valuation of a global integer in the completion is its integral valuation. -/
private theorem sec8a_valued_coe (x : 𝓞 K) :
    Valued.v (algebraMap K (u.adicCompletion K) (x : K)) = u.intValuation x := by
  change Valued.v (↑((x : 𝓞 K) : K) : u.adicCompletion K) = _
  rw [valuedAdicCompletion_eq_valuation', show ((x : K)) = algebraMap (𝓞 K) K x from rfl,
    valuation_of_algebraMap]

/-- The same for the image in the completed integers. -/
private theorem sec8a_valued_int (x : 𝓞 K) :
    Valued.v ((algebraMap (𝓞 K) (u.adicCompletionIntegers K) x : u.adicCompletionIntegers K) :
      u.adicCompletion K) = u.intValuation x :=
  sec8a_valued_coe u x

/-- An element of normalized valuation one generates the maximal ideal of the completed
integers. -/
private theorem sec8a_maximalIdeal_eq_span {d : u.adicCompletionIntegers K}
    (hval : Valued.v (d : u.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    IsLocalRing.maximalIdeal (u.adicCompletionIntegers K) = Ideal.span {d} := by
  have hd : (d : u.adicCompletion K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx' : ¬ IsUnit x := (IsLocalRing.notMem_maximalIdeal (x := x)).not.mp (not_not_intro hx)
    have hle : Valued.v (x : u.adicCompletion K) ≤ 1 := x.property
    have hlt : Valued.v (x : u.adicCompletion K) < 1 :=
      lt_of_le_of_ne hle (adicCompletionIntegers.isUnit_iff_valued_eq_one.not.mp hx')
    have hdiv : (x : u.adicCompletion K) / (d : u.adicCompletion K) ∈
        u.adicCompletionIntegers K := by
      rw [mem_adicCompletionIntegers, map_div₀, div_le_one₀, hval]
      · rcases eq_or_ne (Valued.v (x : u.adicCompletion K)) 0 with h | h
        · rw [h]
          exact zero_le
        · rw [← WithZero.exp_log h, WithZero.exp_lt_one_iff] at hlt
          rw [← WithZero.exp_log h, WithZero.exp_le_exp]
          omega
      · rw [hval]
        exact WithZero.exp_pos
    exact Ideal.mem_span_singleton'.mpr ⟨⟨_, hdiv⟩, Subtype.ext (div_mul_cancel₀ _ hd)⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Classical.not_not.mp
    apply (IsLocalRing.notMem_maximalIdeal (x := d)).not.mpr
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, hval]
    exact ((WithZero.exp_lt_one_iff).mpr (by decide : (-1 : ℤ) < 0)).ne

end Sec8aHelpers

section Sec8aLocalHelpers

open HeightOneSpectrum

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

/-- A global uniformizer at v stays a uniformizer at w under the inclusion of integers
(L/K is unramified). -/
private theorem sec8a_intMap_uniformizer (s : LocalGround g v w) :
    ∃ ϖ : 𝓞 F,
      Valued.v ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ :
        v.adicCompletionIntegers F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ) ∧
      Valued.v ((s.intMap (algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ) :
        w.adicCompletionIntegers H) : w.adicCompletion H) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  refine ⟨ϖ, ?_, ?_⟩
  · rw [sec8a_valued_int v ϖ, hϖ]
  · have hc := sec8a_valued_int w (algebraMap (𝓞 F) (𝓞 H) ϖ)
    have h : v.intValuation ϖ = w.intValuation (algebraMap (𝓞 F) (𝓞 H) ϖ) := by
      let := s.liesOver
      let := g.unramified w
      have h := intValuation_liesOver v w ϖ
      rwa [Ideal.ramificationIdx_eq_one, pow_one] at h
    rw [s.intMap_extends, hc, ← h, hϖ]

end Sec8aLocalHelpers

section Sec8aCompletionGalois

/-! The Galois group of the completed extension H_w/F_v, read on H: the argument of
Lemma 2.3 (Sec2a), here used for the degree. -/

open IsDedekindDomain.HeightOneSpectrum
open scoped Valued Pointwise

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [IsScalarTower F (v.adicCompletion F) (w.adicCompletion H)]
  [ContinuousSMul (v.adicCompletion F) (w.adicCompletion H)]

local notation "K" => v.adicCompletion F
local notation "E" => w.adicCompletion H

/-- The roots of a global splitting polynomial generate a closed subspace containing
the dense image of `H` in its completion. -/
private theorem sec8a_local_galois [IsGalois F H] : IsGalois K E := by
  obtain ⟨p, hp, hsplit⟩ := IsGalois.is_separable_splitting_field F H
  suffices (p.map (algebraMap F K)).IsSplittingField K E from
    IsGalois.of_separable_splitting_field (p := p.map (algebraMap F K)) hp.map
  constructor
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact Polynomial.Splits.of_algHom hsplit.splits' (IsScalarTower.toAlgHom F H E)
  · rw [Polynomial.rootSet_map]
    let A := Algebra.adjoin K (p.rootSet E)
    have hrange : (IsScalarTower.toAlgHom F H E).range ≤ A.restrictScalars F := by
      rw [← Polynomial.IsSplittingField.adjoin_rootSet_eq_range H p]
      exact Algebra.adjoin_le Algebra.subset_adjoin
    apply top_unique
    intro x _
    have hc : IsClosed (A : Set E) := A.toSubmodule.isClosed_of_finiteDimensional
    exact closure_minimal (show Set.range (algebraMap H E) ⊆ A from hrange) hc
      (w.denseRange_algebraMap H x)

private def sec8a_completionRestriction [Normal F H] : Gal(E/K) →* Gal(H/F) :=
  (AlgEquiv.restrictNormalHom H).comp (AlgEquiv.restrictScalarsHom F)

private theorem sec8a_completionRestriction_apply [Normal F H] (φ : Gal(E/K)) (x : H) :
    algebraMap H E (sec8a_completionRestriction (v := v) φ x) = φ (algebraMap H E x) :=
  (φ.restrictScalars F).restrictNormal_commutes H x

private theorem sec8a_completionRestriction_injective [Normal F H] :
    Function.Injective (sec8a_completionRestriction (v := v) (w := w)) := by
  intro φ ψ h
  apply AlgEquiv.ext
  apply congrFun
  apply (w.denseRange_algebraMap H).equalizer
    φ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    ψ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  funext x
  exact (sec8a_completionRestriction_apply φ x).symm.trans
    ((congrArg (fun σ : Gal(H/F) ↦ algebraMap H E (σ x)) h).trans
      (sec8a_completionRestriction_apply ψ x))

/-- An integral element lies in `w` precisely when its powers tend to zero in the completion. -/
private theorem sec8a_completionRestriction_mem [Normal F H] (φ : Gal(E/K)) :
    sec8a_completionRestriction (v := v) φ ∈ MulAction.stabilizer (Gal(H/F)) w.asIdeal := by
  let r := sec8a_completionRestriction (v := v) (w := w)
  have maps (ψ : Gal(E/K)) (x : 𝓞 H) (hx : x ∈ w.asIdeal) : r ψ • x ∈ w.asIdeal := by
    rw [← FinitePlace.norm_lt_one_iff_mem H] at hx ⊢
    rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hx ⊢
    have hc : Continuous ψ := ψ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    have ht := (hc.tendsto 0).comp hx
    change Filter.Tendsto (fun n : ℕ ↦ (algebraMap H E (r ψ x)) ^ n) _ _
    rw [sec8a_completionRestriction_apply]
    simpa only [Function.comp_def, map_zero, map_pow, FinitePlace.embedding_apply,
      algebraMap_adicCompletion, Algebra.algebraMap_self, RingHom.id_apply,
      RingOfIntegers.coe_eq_algebraMap, Function.comp_apply] using ht
  change r φ • w.asIdeal = w.asIdeal
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  exact ⟨fun hx ↦ by simpa only [map_inv, smul_inv_smul] using maps φ _ hx,
    maps φ⁻¹ x⟩

/-- Every restriction stabilizes `w`, and the continuous lift of Frobenius supplies a
generator. -/
private theorem sec8a_completionRestriction_range {g : Ground F H} [Normal F H]
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    (sec8a_completionRestriction (v := v) (w := w)).range =
      Subgroup.zpowers (g.sigma (primeIdeal v)) := by
  let := g.abelian
  let := g.unramified w
  have hf : IsArithFrobAt (𝓞 F) (g.sigma (primeIdeal v)) w.asIdeal := g.arithmetic v w hw
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rw [Ideal.zpowers_eq_stabilizer_of_isArithFrobAt w.asIdeal hf]
    rintro _ ⟨φ, rfl⟩
    exact sec8a_completionRestriction_mem φ
  · obtain ⟨s⟩ := localGround_nonempty g hw
    have hfix (a : K) : s.tau (algebraMap K E a) = algebraMap K E a := by
      have hc := continuous_algebraMap K E
      apply congrFun ((v.denseRange_algebraMap F).equalizer (s.tau_continuous.comp hc) hc ?_) a
      funext x
      simp only [Function.comp_apply, ← IsScalarTower.algebraMap_apply F K E,
        IsScalarTower.algebraMap_apply F H E, s.tau_extends, AlgEquiv.commutes]
    let φ : Gal(E/K) := { s.tau with
      map_smul' a b := by
        change s.tau (a • b) = a • s.tau b
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hfix] }
    refine ⟨φ, AlgEquiv.ext fun x ↦ (algebraMap H E).injective ?_⟩
    exact (sec8a_completionRestriction_apply φ x).trans (s.tau_extends x)

/-- [H_w : F_v] is the order of the Frobenius at v. -/
private theorem sec8a_completion_finrank {g : Ground F H} (hw : w.asIdeal.LiesOver v.asIdeal) :
    Module.finrank K E = orderOf (g.sigma (primeIdeal v)) := by
  let := g.abelian
  let : IsGalois K E := sec8a_local_galois
  have hinj : Function.Injective (sec8a_completionRestriction (v := v) (w := w)) :=
    sec8a_completionRestriction_injective
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv,
    sec8a_completionRestriction_range (g := g) hw, Nat.card_zpowers]

end Sec8aCompletionGalois

section LocalFields

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]

/-- Paper: Complete Definition III.2.6.1.1, (III.2.6.1.1), p. 272. The local degree f = ord_{Cl(F)}[𝔭] of the class
of the prime 𝔭 = 𝔭_v in the ideal class group of F. -/
@[expose] def localDegree (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  orderOf (ClassGroup.mk0 (primeIdeal v))

/-- Paper: Complete Definition III.2.6.1.1, p. 272. Through the Artin isomorphism of the ordinary Hilbert class
field, f is also the order of the arithmetic Frobenius σ_v ∈ Gal(H/F). -/
theorem localDegree_eq_orderOf_sigma (g : Ground F H) (v : HeightOneSpectrum (𝓞 F)) :
    localDegree v = orderOf (g.sigma (primeIdeal v)) :=
  (orderOf_injective g.artin.toMonoidHom g.artin.injective _).symm

/-- Paper: Complete Definition III.2.6.1.1, (III.2.6.1.1), p. 272. A prime dividing the finite level splits it as
I = 𝔭^m J with m ≥ 1 and (𝔭, J) = 1. -/
theorem exists_levelSplit (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F))
    (hv : v.asIdeal ∣ I.val) :
    ∃ (m : ℕ+) (J : (Ideal (𝓞 F))⁰), I = primeIdeal v ^ (m : ℕ) * J ∧ ¬ v.asIdeal ∣ J.val := by
  have hI : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
  have hfin : FiniteMultiplicity v.asIdeal I.val := FiniteMultiplicity.of_prime_left v.prime hI
  obtain ⟨J, hJ, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hm : 0 < multiplicity v.asIdeal I.val := by
    rcases Nat.eq_zero_or_pos (multiplicity v.asIdeal I.val) with h0 | h0
    · rw [h0, pow_zero, one_mul] at hJ
      exact absurd (hJ ▸ hv) hnd
    · exact h0
  have hJ0 : J ≠ 0 := by
    rintro rfl
    exact hI (by rw [hJ, mul_zero])
  exact ⟨⟨_, hm⟩, ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩, Subtype.ext hJ, hnd⟩

variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H

/-- Paper: Complete Definition III.2.6.1.1, (III.2.6.1.1), p. 272. f = [L : K]: for every continuous inclusion
K = F_v → L = H_w extending F → H, the degree of L over K is the local degree f. -/
theorem localDegree_eq_finrank (s : LocalGround g v w) (ι : Kv →+* Lw) (hι : Continuous ι)
    (hext : ∀ x : F, ι (algebraMap F Kv x) = algebraMap H Lw (algebraMap F H x)) :
    letI := ι.toAlgebra
    Module.finrank Kv Lw = localDegree v := by
  let := ι.toAlgebra
  have : IsScalarTower F Kv Lw := .of_algebraMap_eq fun x ↦ (hext x).symm
  have := continuousSMul_of_algebraMap Kv Lw hι
  rw [localDegree_eq_orderOf_sigma g v]
  exact sec8a_completion_finrank s.liesOver

/-- Paper: Complete Definition III.2.6.1.1, p. 272. L/K is unramified: the maximal ideal of 𝒪_K generates the
maximal ideal of 𝒪_L. -/
theorem maximalIdeal_map_intMap (s : LocalGround g v w) :
    (IsLocalRing.maximalIdeal Ov).map s.intMap = IsLocalRing.maximalIdeal Rw := by
  obtain ⟨ϖ, hv, hw⟩ := sec8a_intMap_uniformizer s
  rw [sec8a_maximalIdeal_eq_span v hv, Ideal.map_span, Set.image_singleton,
    ← sec8a_maximalIdeal_eq_span w hw]

/-- Paper: Complete Definition III.2.6.1.1, p. 272. The normalized valuation of the descended norm parameter
ξ = ξ_v (whose ideal is 𝔭^f, Lemma 2.3) is v_K(ξ) = f. (That ξ is a unit at every prime
dividing J is `normParameter_residue_signs`, and N_{L/K} π_v = ξ is
`normParameter_localNorm`.) -/
theorem adicOrd_normParameter (c : CoherentGenerators g) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    adicOrd v (algebraMap F Kv (ξ : F)) = localDegree v := by
  obtain ⟨ξ', hξ', hspan⟩ := normParameter_descends c v
  have hξξ : ξ = ξ' := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H) (hξ.trans hξ'.symm)
  subst hξξ
  have hξ0 : ξ ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero] at hspan
    exact pow_ne_zero _ v.ne_bot hspan.symm
  rw [localDegree_eq_orderOf_sigma g v, adicOrd, sec8a_valued_coe v ξ,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hξ0, hspan,
    multiplicity_pow_self_of_prime v.prime, WithZero.log_exp, neg_neg]

variable (v w) in
/-- Paper: Complete Definition III.2.6.1.1 and §III.2.6.2, p. 272. An algebra structure K → L is compatible with
the local data when it extends the continuous inclusion of integers 𝒪_K → 𝒪_L of
`LocalGround`. -/
@[expose] def IsCompatibleCompletion (s : LocalGround g v w) [Algebra Kv Lw] : Prop :=
  ∀ a : Ov, algebraMap Kv Lw (a : Kv) = (s.intMap a : Lw)

/-- Paper: Complete Definition III.2.6.1.1, p. 272. Non-vacuity of `IsCompatibleCompletion`: the continuous
inclusion of integers extends to the completed fields. -/
theorem exists_isCompatibleCompletion (s : LocalGround g v w) :
    ∃ ι : Kv →+* Lw, letI := ι.toAlgebra; IsCompatibleCompletion v w s := by
  obtain ⟨ϖ, hv, hw⟩ := sec8a_intMap_uniformizer s
  have hirr : Irreducible (algebraMap (𝓞 F) Ov ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (sec8a_maximalIdeal_eq_span v hv)
  have hφ : ((w.adicCompletionIntegers H).subtype.comp s.intMap) (algebraMap (𝓞 F) Ov ϖ) ≠ 0 := by
    intro h0
    have h1 : Valued.v ((s.intMap (algebraMap (𝓞 F) Ov ϖ) : Rw) : Lw) = 0 := by
      rw [show ((s.intMap (algebraMap (𝓞 F) Ov ϖ) : Rw) : Lw) = 0 from h0, map_zero]
    rw [hw] at h1
    exact WithZero.exp_ne_zero h1
  have hinj : Function.Injective ((w.adicCompletionIntegers H).subtype.comp s.intMap : Ov →+* Lw) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 hirr
    obtain ⟨y, hy⟩ := hn.dvd
    have h := congrArg ((w.adicCompletionIntegers H).subtype.comp s.intMap) hy
    rw [map_pow, map_mul, hx, zero_mul] at h
    exact pow_ne_zero n hφ h
  refine ⟨IsFractionRing.lift hinj, ?_⟩
  intro a
  exact IsFractionRing.lift_algebraMap hinj a

end LocalFields

section DivisionField

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m

/-- Paper: Complete Definition III.2.6.1.2, (III.2.6.1.2), p. 273. The coordinate P(X) ∈ L̄ of a geometric generic
point P of the local division group G_w[𝔭^m]. -/
@[expose] def divisionPointCoord (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Ω :=
  P (1 ⊗ₜ Ideal.Quotient.mk _ PowerSeries.X)

/-- Paper: Complete Definition III.2.6.1.2, (III.2.6.1.2), p. 273. The local division field
T_m = L(G_w[𝔭^m](L̄)), generated over L by the coordinates of all geometric points. -/
@[expose] def localDivisionField : IntermediateField Lw Ω :=
  IntermediateField.adjoin Lw (Set.range (divisionPointCoord M s m Ω))

/-- Paper: Complete Definition III.2.6.1.2, (III.2.6.1.2), p. 273. T_m is generated by the point coordinates. -/
theorem localDivisionField_def :
    localDivisionField M s m Ω = IntermediateField.adjoin Lw (Set.range (divisionPointCoord M s m Ω)) :=
  rfl

/-- Paper: Complete Definition III.2.6.1.2, p. 273. The A-module structure of the geometric points: Q = [a]P,
recorded by the coordinate Q(X) = [a](P(X)), that is P evaluated at the series [a](X) of the
formal module. -/
@[expose] def IsScalarDivisionPoint (a : 𝓞 F) (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Prop :=
  divisionPointCoord M s m Ω Q =
    P (1 ⊗ₜ Ideal.Quotient.mk _ ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)))

/-- Paper: Complete Definition III.2.6.1.2, p. 273. Characterization of Q = [a]P on coordinates. -/
theorem isScalarDivisionPoint_iff (a : 𝓞 F) (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    IsScalarDivisionPoint M s m Ω a P Q ↔ divisionPointCoord M s m Ω Q =
      P (1 ⊗ₜ Ideal.Quotient.mk _ ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw))) :=
  Iff.rfl

/-- A geometric point is determined by its coordinate: by Weierstrass preparation the
division algebra is generated over 𝒪_L by the parameter. -/
private theorem sec8a_divisionPoint_ext (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω)
    (h : divisionPointCoord M s m Ω P = divisionPointCoord M s m Ω Q) : P = Q := by
  have hn : (M.divisionSeries s m).map (IsLocalRing.residue Rw) ≠ 0 := by
    rw [M.divisionSeries_reduction s m]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨W, U, hW⟩ := PowerSeries.exists_isWeierstrassFactorization hn
  let e : (Polynomial Rw ⧸ Ideal.span {W}) ≃ₐ[Rw] D := hW.algEquivQuotient
  have he : e (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X) =
      Ideal.Quotient.mk (M.divisionIdeal s m) PowerSeries.X := by
    change hW.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X) =
      Ideal.Quotient.mk (Ideal.span {M.divisionSeries s m}) PowerSeries.X
    rw [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
      Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X, PowerSeries.map_X,
      Ideal.quotientEquivAlgOfEq_mk]
  have hC : ∀ a : Rw, P (1 ⊗ₜ[Rw] (algebraMap Rw D a)) = Q (1 ⊗ₜ[Rw] (algebraMap Rw D a)) := by
    intro a
    have h1 : (1 : Lw) ⊗ₜ[Rw] (algebraMap Rw D a) = algebraMap Lw (Lw ⊗[Rw] D) (a : Lw) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    rw [h1, AlgHom.commutes, AlgHom.commutes]
  have hmul : ∀ d d' : D, P (1 ⊗ₜ[Rw] d) = Q (1 ⊗ₜ[Rw] d) → P (1 ⊗ₜ[Rw] d') = Q (1 ⊗ₜ[Rw] d') →
      P (1 ⊗ₜ[Rw] (d * d')) = Q (1 ⊗ₜ[Rw] (d * d')) := by
    intro d d' hd hd'
    have h1 : (1 : Lw) ⊗ₜ[Rw] (d * d') = (1 ⊗ₜ[Rw] d) * (1 ⊗ₜ[Rw] d') := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [h1, map_mul, map_mul, hd, hd']
  have hX : P (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X)) =
      Q (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X)) := by
    rw [he]
    exact h
  have key : ∀ f : Polynomial Rw, P (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) f)) =
      Q (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) f)) := by
    intro f
    induction f using Polynomial.induction_on with
    | C a =>
      have h1 : e (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C a)) = algebraMap Rw D a :=
        e.commutes a
      rw [h1]
      exact hC a
    | add f f' hf hf' =>
      rw [map_add, map_add, TensorProduct.tmul_add, map_add, map_add, hf, hf']
    | monomial n a hna =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      exact hmul _ _ hna hX
  apply Algebra.TensorProduct.ext'
  intro l d
  obtain ⟨x, rfl⟩ := e.surjective d
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : l ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) f) =
      l • ((1 : Lw) ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) f)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, key f]

/-- Existence of [a]P: substitution of the series [a] preserves the division ideal, the
[ϖ^m]-torsion ideal of the completed formal module (Lemma 3.2). -/
private theorem sec8a_exists_scalarDivisionPoint (a : 𝓞 F) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    ∃ Q, IsScalarDivisionPoint M s m Ω a P Q := by
  obtain ⟨ϖ, hv, -⟩ := sec8a_intMap_uniformizer s
  have hπ : Irreducible (algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (sec8a_maximalIdeal_eq_span v hv)
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  have hsub : PowerSeries.HasSubst
      ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) := by
    rw [← hρ a]
    exact (ρ.act _).hasSubst
  have hle : M.divisionIdeal s m ≤
      (M.divisionIdeal s m).comap (PowerSeries.substAlgHom hsub) := by
    rw [hspan _ hπ, Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton,
      PowerSeries.coe_substAlgHom, ← hρ a, ← ρ.act_mul_toPowerSeries]
    exact ρ.act_dvd_act_of_dvd (Dvd.intro _ rfl)
  refine ⟨P.comp (Algebra.TensorProduct.map (AlgHom.id Lw Lw)
    (Ideal.quotientMapₐ (M.divisionIdeal s m) (PowerSeries.substAlgHom hsub) hle)), ?_⟩
  rw [isScalarDivisionPoint_iff, divisionPointCoord, AlgHom.comp_apply,
    Algebra.TensorProduct.map_tmul, Ideal.quotient_map_mkₐ, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hsub]
  rfl

/-- Paper: Complete Definition III.2.6.1.2, p. 273. The scalar action on geometric points is well defined:
[a]P is a unique geometric point. -/
theorem existsUnique_isScalarDivisionPoint (a : 𝓞 F) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    ∃! Q, IsScalarDivisionPoint M s m Ω a P Q := by
  obtain ⟨Q, hQ⟩ := sec8a_exists_scalarDivisionPoint M s m Ω a P
  exact ⟨Q, hQ, fun Q' hQ' ↦ sec8a_divisionPoint_ext M s m Ω Q' Q
    (((isScalarDivisionPoint_iff M s m Ω a P Q').mp hQ').trans
      ((isScalarDivisionPoint_iff M s m Ω a P Q).mp hQ).symm)⟩

/-- Paper: Complete Definition III.2.6.1.2, p. 273. [0]P is the origin, the point with coordinate 0. -/
theorem isScalarDivisionPoint_zero (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    IsScalarDivisionPoint M s m Ω 0 P Q ↔ divisionPointCoord M s m Ω Q = 0 := by
  rw [isScalarDivisionPoint_iff, M.action.act_zero, map_zero, map_zero, TensorProduct.tmul_zero,
    map_zero]

section PrimitivePoint

local notation "Ov" => v.adicCompletionIntegers F
local notation "Pt" n => (Lw ⊗[Rw] (PowerSeries Rw ⧸ M.divisionIdeal s n)) →ₐ[Lw] Ω

private theorem sec8a_point_card [IsAlgClosure Lw Ω] :
    Nat.card (Pt m) = v.asIdeal.absNorm ^ (m : ℕ) := by
  let e := IsAlgClosure.equiv Lw Ω (AlgebraicClosure Lw)
  exact (Nat.card_congr (AlgEquiv.arrowCongr (AlgEquiv.refl : (Lw ⊗[Rw] D) ≃ₐ[Lw] _) e)).trans
    (M.divisionGeneric_card s m)

/-- One can take a global integer which is a uniformizer at v to cut out every level. -/
private theorem sec8a_global_span (ϖ : 𝓞 F) (hπ : Irreducible (algebraMap (𝓞 F) Ov ϖ)) :
    M.divisionIdeal s m =
      Ideal.span {(M.action.act (ϖ ^ (m : ℕ))).toPowerSeries.map (algebraMap (𝓞 H) Rw)} := by
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  rw [hspan _ hπ, ← map_pow, hρ]

variable [Algebra (w.adicCompletionIntegers H) Ω]
  [IsScalarTower (w.adicCompletionIntegers H) (w.adicCompletion H) Ω]

private def sec8a_point_eval (P : Pt m) : PowerSeries Rw →ₐ[Rw] Ω :=
  ((AlgHom.liftEquiv Rw Lw D Ω).symm P).comp (Ideal.Quotient.mkₐ Rw (M.divisionIdeal s m))

private theorem sec8a_point_eval_apply (P : Pt m) (f : PowerSeries Rw) :
    sec8a_point_eval M s m Ω P f = P (1 ⊗ₜ Ideal.Quotient.mk _ f) := by
  rw [sec8a_point_eval, AlgHom.comp_apply, AlgHom.liftEquiv_symm_apply,
    Ideal.Quotient.mkₐ_eq_mk]

/-- A point annihilating the ideal of level n gives a point there with the same coordinate. -/
private theorem sec8a_point_factor (P : Pt m) (n : ℕ+)
    (h : ∀ f ∈ M.divisionIdeal s n, sec8a_point_eval M s m Ω P f = 0) :
    ∃ Q : Pt n, divisionPointCoord M s n Ω Q = divisionPointCoord M s m Ω P := by
  let Q := Ideal.Quotient.liftₐ (M.divisionIdeal s n) (sec8a_point_eval M s m Ω P) h
  refine ⟨AlgHom.liftEquiv Rw Lw _ Ω Q, ?_⟩
  rw [divisionPointCoord, AlgHom.liftEquiv_tmul, one_smul]
  exact sec8a_point_eval_apply M s m Ω P PowerSeries.X

/-- There are more points at level m than can factor through level m − 1.
At level one the latter set consists just of the origin. -/
private theorem sec8a_primitive [IsAlgClosure Lw Ω] (ϖ : 𝓞 F)
    (hπ : Irreducible (algebraMap (𝓞 F) Ov ϖ)) :
    ∃ P : Pt m, sec8a_point_eval M s m Ω P
      ((M.action.act (ϖ ^ ((m : ℕ) - 1))).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ≠ 0 := by
  by_contra! h
  have hq := HeightOneSpectrum.one_lt_absNorm v
  have hlt : v.asIdeal.absNorm ^ ((m : ℕ) - 1) < Nat.card (Pt m) := by
    rw [sec8a_point_card]
    exact pow_lt_pow_right₀ hq (Nat.sub_lt m.pos Nat.one_pos)
  apply hlt.not_ge
  rcases Nat.eq_zero_or_pos ((m : ℕ) - 1) with h0 | hn
  · have hz (P : Pt m) : divisionPointCoord M s m Ω P = 0 := by
      have he := h P
      rw [h0, pow_zero, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries,
        PowerSeries.map_X, sec8a_point_eval_apply] at he
      exact he
    have hunit : Nat.card Unit = 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_unit]
    rw [h0, pow_zero, ← hunit]
    exact Nat.card_le_card_of_injective (fun _ ↦ ()) fun P Q _ ↦
      sec8a_divisionPoint_ext M s m Ω P Q ((hz P).trans (hz Q).symm)
  · let n : ℕ+ := ⟨_, hn⟩
    have hf (P : Pt m) : ∃ Q : Pt n,
        divisionPointCoord M s n Ω Q = divisionPointCoord M s m Ω P := by
      apply sec8a_point_factor M s m Ω P n
      rw [sec8a_global_span M s n ϖ hπ]
      intro f hmem
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hmem
      rw [map_mul]
      exact mul_eq_zero_of_left (h P) _
    choose f hf using hf
    have hi : Function.Injective f := fun P Q he ↦ sec8a_divisionPoint_ext M s m Ω P Q
      ((hf P).symm.trans ((congrArg (divisionPointCoord M s n Ω) he).trans (hf Q)))
    have hpos : 0 < Nat.card (Pt n) := by
      rw [sec8a_point_card]
      exact pow_pos (lt_trans Nat.zero_lt_one hq) _
    have : Finite (Pt n) := (Nat.card_pos_iff.mp hpos).2
    exact (Nat.card_le_card_of_injective f hi).trans (sec8a_point_card M s n Ω).le

/-- The annihilator of a point outside level m − 1 is precisely the m-th prime power. -/
private theorem sec8a_annihilator (ϖ : 𝓞 F)
    (hπ : Irreducible (algebraMap (𝓞 F) Ov ϖ)) (P : Pt m)
    (hP : sec8a_point_eval M s m Ω P
      ((M.action.act (ϖ ^ ((m : ℕ) - 1))).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ≠ 0)
    (a : 𝓞 F) :
    sec8a_point_eval M s m Ω P ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) = 0 ↔
      a ∈ v.asIdeal ^ (m : ℕ) := by
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  have hd : a ∈ v.asIdeal ^ (m : ℕ) ↔
      algebraMap (𝓞 F) Ov ϖ ^ (m : ℕ) ∣ algebraMap (𝓞 F) Ov a := by
    have he : a ∈ v.asIdeal ^ (m : ℕ) ↔ algebraMap (𝓞 F) Ov a ∈
        IsLocalRing.maximalIdeal Ov ^ (m : ℕ) := by
      rw [← HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers
        (K := F) (v := v) (m : ℕ)]
      rfl
    rw [he, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rw [← hρ, hd]
  constructor
  · intro ha
    by_contra hn
    have ha0 : algebraMap (𝓞 F) Ov a ≠ 0 := fun h ↦ hn (by rw [h]; exact dvd_zero _)
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hπ
    have hkm : k < (m : ℕ) :=
      lt_of_not_ge fun h ↦ hn ((pow_dvd_pow _ h).trans hk.symm.dvd)
    obtain ⟨u, hu⟩ := ρ.act_dvd_act_of_dvd
      (hk.dvd.trans (pow_dvd_pow _ (show k ≤ (m : ℕ) - 1 by omega)))
    apply hP
    rw [← hρ, map_pow, hu, map_mul, ha, zero_mul]
  · intro ha
    have hmem := Ideal.mem_span_singleton.mpr (ρ.act_dvd_act_of_dvd ha)
    rw [← hspan _ hπ] at hmem
    rw [sec8a_point_eval_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem,
      TensorProduct.tmul_zero, map_zero]

end PrimitivePoint

/-- Paper: Complete Definition III.2.6.1.2, p. 273. The geometric generic points of G_w[𝔭^m] form a free
rank-one A/𝔭^m-module: for some point P₀, every point is [a]P₀, and [a]P₀ = [b]P₀ exactly
when a ≡ b mod 𝔭^m. (Its order q_v^m is `IntegralModel.divisionGeneric_card`.)
Deviation: the module structure is recorded through the scalar action on a generator. -/
theorem divisionPoints_freeRankOne [IsAlgClosure Lw Ω] :
    ∃ P₀ : (Lw ⊗[Rw] D) →ₐ[Lw] Ω, (∀ Q, ∃ a : 𝓞 F, IsScalarDivisionPoint M s m Ω a P₀ Q) ∧
      ∀ (a b : 𝓞 F) (Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω), IsScalarDivisionPoint M s m Ω a P₀ Q →
        (IsScalarDivisionPoint M s m Ω b P₀ Q ↔ a - b ∈ v.asIdeal ^ (m : ℕ)) := by
  let : Algebra Rw Ω := ((algebraMap Lw Ω).comp (algebraMap Rw Lw)).toAlgebra
  have : IsScalarTower Rw Lw Ω := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨ϖ, hv, -⟩ := sec8a_intMap_uniformizer s
  have hπ : Irreducible (algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (sec8a_maximalIdeal_eq_span v hv)
  obtain ⟨P, hP⟩ := sec8a_primitive M s m Ω ϖ hπ
  have heq (a b : 𝓞 F) (Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (ha : IsScalarDivisionPoint M s m Ω a P Q) :
      IsScalarDivisionPoint M s m Ω b P Q ↔ a - b ∈ v.asIdeal ^ (m : ℕ) := by
    obtain ⟨u, hu, hd⟩ := M.action.exists_act_sub_act_eq_mul a b
    have hunit := (hu.map (PowerSeries.map (algebraMap (𝓞 H) Rw))).map (sec8a_point_eval M s m Ω P)
    rw [isScalarDivisionPoint_iff, ← sec8a_point_eval_apply] at ha ⊢
    rw [ha, ← sub_eq_zero, ← map_sub, ← map_sub, hd, map_mul, map_mul, mul_eq_zero,
      or_iff_left hunit.ne_zero, sec8a_annihilator M s m Ω ϖ hπ P hP]
  refine ⟨P, ?_, heq⟩
  let lift (r : 𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) := (Ideal.Quotient.mk_surjective r).choose
  have hlift (r : 𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) : Ideal.Quotient.mk _ (lift r) = r :=
    (Ideal.Quotient.mk_surjective r).choose_spec
  choose f hf using fun r ↦ sec8a_exists_scalarDivisionPoint M s m Ω (lift r) P
  have hinj : Function.Injective f := by
    intro r t h
    rw [← hlift r, ← hlift t]
    exact Ideal.Quotient.eq.mpr ((heq _ _ _ (hf r)).mp (h.symm ▸ hf t))
  have hc := sec8a_point_card M s m Ω
  have hpos : 0 < Nat.card ((Lw ⊗[Rw] D) →ₐ[Lw] Ω) := by
    rw [hc]
    exact pow_pos (lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)) _
  have := (Nat.card_pos_iff.mp hpos).2
  have hcard : Nat.card (𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) = v.asIdeal.absNorm ^ (m : ℕ) := by
    rw [← Ideal.absNorm_eq_natCard, map_pow]
  intro Q
  obtain ⟨r, rfl⟩ := (hinj.bijective_of_nat_card_le (hc.trans hcard.symm).le).2 Q
  exact ⟨lift r, hf r⟩

end DivisionField

section

open TauCeti ValuativeRel

private def ldf348_ab {L : Type} [Field L] (σ : Gal(AlgebraicClosure L / L)) :
    Field.absoluteGaloisGroupAbelianization L :=
  QuotientGroup.mk (σ : Field.absoluteGaloisGroup L)

variable {B : Type} [Field B] [NumberField B] (v : HeightOneSpectrum (𝓞 B))

local notation "Kv" => v.adicCompletion B
local notation "Ov" => v.adicCompletionIntegers B
local notation "GalKv" => Gal(AlgebraicClosure Kv / Kv)

private theorem ldf348_isLocalIntegral_coe_iff {L : IntermediateField Kv (AlgebraicClosure Kv)}
    [ValuativeRel L] [ValuativeExtension Kv L] (z : L) :
    IsLocalIntegral v (z : AlgebraicClosure Kv) ↔ valuation L z ≤ 1 := by
  let f := (algebraMap Kv L).comp (v.adicCompletionIntegers B).subtype
  let : Algebra Ov L := f.toAlgebra
  let : IsScalarTower Ov Kv L := IsScalarTower.of_algebraMap_eq' rfl
  exact (RingHom.IsIntegralElem.map_iff L.val.injective).trans
    ((v.valuation_integers_adicCompletionIntegers («K» := B)).isIntegral_iff_valuation_le_one z)

-- In a finite layer, the definition using integral inverses is precisely
-- vanishing under the residue map. This works in both Frobenius comparisons.
private theorem ldf348_nonunit_iff {L : IntermediateField Kv (AlgebraicClosure Kv)}
    [ValuativeRel L] [ValuativeExtension Kv L] (b : 𝒪[L]) :
    IsLocalNonunit v ((b : L) : AlgebraicClosure Kv) ↔ IsLocalRing.residue 𝒪[L] b = 0 := by
  let j : 𝒪[L] →+* AlgebraicClosure Kv :=
    L.val.toRingHom.comp (valuation L).integer.subtype
  constructor
  · intro hnu
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have hmul : (↑u⁻¹ : 𝒪[L]) * b = 1 :=
      (congrArg ((↑u⁻¹ : 𝒪[L]) * ·) hu.symm).trans u.inv_val
    have hj : j (↑u⁻¹ : 𝒪[L]) * j b = 1 := by rw [← map_mul, hmul, map_one]
    exact hnu.2 _ hj
      ((ldf348_isLocalIntegral_coe_iff v ((↑u⁻¹ : 𝒪[L]) : L)).mpr (↑u⁻¹ : 𝒪[L]).property)
  intro hb
  refine ⟨(ldf348_isLocalIntegral_coe_iff v (b : L)).mpr b.property, fun z hz hzi ↦ ?_⟩
  have hz' : z = L.val.toRingHom (b : L)⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left hz
  have hint : IsLocalIntegral v (L.val.toRingHom (b : L)⁻¹) := by
    rw [← hz']
    exact hzi
  let bi : 𝒪[L] := ⟨(b : L)⁻¹, (ldf348_isLocalIntegral_coe_iff v _).mp hint⟩
  have hbi : j bi = z := hz'.symm
  have hj : Function.Injective j := L.val.injective.comp Subtype.val_injective
  have hmul : bi * b = 1 := by
    apply hj
    rw [map_mul, map_one, hbi]
    exact hz
  have hres := congrArg (IsLocalRing.residue 𝒪[L]) hmul
  simp only [map_mul, map_one, hb, mul_zero, zero_ne_one] at hres

private theorem ldf348_frob_iff (σ : GalKv) {L : IntermediateField Kv (AlgebraicClosure Kv)}
    [FiniteDimensional Kv L] [Normal Kv L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension Kv L] (t : 𝒪[L]) :
    IsLocalNonunit v (σ ((t : L) : AlgebraicClosure Kv) -
      ((t : L) : AlgebraicClosure Kv) ^ v.asIdeal.absNorm) ↔
    (σ.restrictNormal L) • IsLocalRing.residue 𝒪[L] t =
      IsLocalRing.residue 𝒪[L] t ^ v.asIdeal.absNorm := by
  let b : 𝒪[L] := (σ.restrictNormal L) • t - t ^ v.asIdeal.absNorm
  have hb : ((b : L) : AlgebraicClosure Kv) = σ ((t : L) : AlgebraicClosure Kv) -
      ((t : L) : AlgebraicClosure Kv) ^ v.asIdeal.absNorm := by
    simp only [b, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow,
      AlgEquiv.coe_smul_integerRing, AlgEquiv.restrictNormal_apply]
  rw [← hb, ldf348_nonunit_iff v b]
  simp only [b, map_sub, map_pow, IsLocalRing.ResidueField.residue_smul, sub_eq_zero]

private theorem ldf348_residueFrobeniusPower_of_artinFrobenius (σ : GalKv)
    (hσ : IsArithFrobeniusLift Kv σ) :
    IsResidueFrobeniusPower v σ 1 := by
  intro y hy
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one]
  let P := minpoly Kv y
  let L := IntermediateField.adjoin Kv (P.rootSet (AlgebraicClosure Kv))
  have hL : Polynomial.IsSplittingField Kv L P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional Kv L := Polynomial.IsSplittingField.finiteDimensional L P
  have : Normal Kv L := Normal.of_isSplittingField (hFEp := hL)
  let := finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) L
  let := finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) L
  have := finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) L
  have := finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) L
  let yL : L := ⟨y, IntermediateField.subset_adjoin _ _
    ((minpoly.monic (Algebra.IsIntegral.isIntegral y)).mem_rootSet.mpr (minpoly.aeval _ _))⟩
  let t : 𝒪[L] := ⟨yL, (ldf348_isLocalIntegral_coe_iff v yL).mp hy⟩
  refine (ldf348_frob_iff v σ t).mpr ?_
  rw [hσ.restrictNormal_smul_residueField_eq_pow L, v.natCard_residueField_adicCompletion_eq_absNorm]

private theorem ldf348_residueFrobeniusPower_of_uniformizer_artin (x : Kvˣ) (hx : adicOrd v x = 1)
    (σ : GalKv) (hσ : ldf348_ab σ = ClassFieldTheory.artinMap Kv x) :
    IsResidueFrobeniusPower v σ 1 := by
  apply ldf348_residueFrobeniusPower_of_artinFrobenius v σ
  apply ClassFieldTheory.isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer Kv _ σ hσ
  apply v.isUniformizer_iff_valued_eq_exp_neg_one.mpr
  rw [adicOrd, neg_eq_iff_eq_neg] at hx
  rw [← hx, WithZero.exp_log ((Valued.v.ne_zero_iff).mpr x.ne_zero)]

end

section

open TauCeti TauCeti.ClassFieldTheory

private theorem ldf348_ab_apply {K : Type} [Field K] (σ τ : Gal(AlgebraicClosure K/K))
    (he : ldf348_ab σ = ldf348_ab τ) (E : IntermediateField K (AlgebraicClosure K))
    [IsAbelianGalois K E] (z : AlgebraicClosure K) (hz : z ∈ E) : σ z = τ z := by
  have h : (σ : TopologicalAbelianization Gal(AlgebraicClosure K/K)) =
      (τ : TopologicalAbelianization Gal(AlgebraicClosure K/K)) := he
  have hr := congrArg E.abelianizationRestrictNormal h
  rw [E.abelianizationRestrictNormal_mk, E.abelianizationRestrictNormal_mk] at hr
  have heval := congrArg (fun f : Gal(E/K) ↦ (f ⟨z, hz⟩ : AlgebraicClosure K)) hr
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply] at heval
  exact heval

private theorem ldf348_artin_lifts_on_abelian {B : Type} [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] (L : IntermediateField B (AlgebraicClosure B))
    [FiniteDimensional B L] [IsAbelianGalois B L] (rec : Bˣ → Gal(AlgebraicClosure B / B))
    (hlift : ∀ y, ldf348_ab (rec y) = artinMap B y) :
    (∀ (a b : Bˣ), ∀ z ∈ L, rec (a * b) z = rec a (rec b z)) ∧
    ∀ (y : L) (hy : Algebra.norm B y ≠ 0), ∀ z ∈ L, rec (Units.mk0 _ hy) z = z := by
  let ι : L →ₐ[B] SeparableClosure B := IntermediateField.inclusion (le_separableClosure B _ L)
  let ρ : Field.absoluteGaloisGroup B →* Gal(L/B) := ι.restrictNormalHom.comp
    (absoluteGaloisGroupRestrictEquiv B).toMulEquiv.toMonoidHom
  have hρ (σ : Gal(AlgebraicClosure B / B)) (z : L) :
      ((ρ σ z : L) : AlgebraicClosure B) = σ (z : AlgebraicClosure B) := by
    calc
      _ = ((absoluteGaloisGroupRestrictEquiv B σ (ι z) : SeparableClosure B) : AlgebraicClosure B) :=
        congrArg Subtype.val (ι.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv B σ) z)
      _ = _ := coe_absoluteGaloisGroupRestrictEquiv_apply B σ (ι z)
  constructor
  · intro a b z hz
    have hab : ldf348_ab (rec a * rec b) = artinMap B (a * b) := by
      have hmul : ldf348_ab (rec a * rec b) = ldf348_ab (rec a) * ldf348_ab (rec b) :=
        (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup B)).topologicalClosure).map_mul _ _
      rw [hmul, hlift, hlift, map_mul]
    exact ldf348_ab_apply (rec (a * b)) (rec a * rec b) ((hlift _).trans hab.symm) L z hz
  · intro y hy z hz
    let a := Units.mk0 (Algebra.norm B y) hy
    have ha : a ∈ normGroup B L := by
      refine mem_normGroup_iff_exists_normUnits.mpr ⟨Units.mk0 y (Algebra.norm_ne_zero_iff.mp hy), ?_⟩
      apply Units.ext
      exact Algebra.coe_normUnits (S := L) B (Units.mk0 y (Algebra.norm_ne_zero_iff.mp hy))
    have hres : ρ (rec a) = 1 :=
      (restrictNormalHom_eq_one_iff_mem_normGroup_of_mk_eq_artinMap B L ι a _ (hlift a)).mpr ha
    let zL : L := ⟨z, hz⟩
    exact (hρ (rec a) zL).symm.trans (by rw [hres]; rfl)

private theorem ldf348_exists_small {B : Type} [Field B] [NumberField B]
    (v : HeightOneSpectrum (𝓞 B)) :
    ∃ rec : (v.adicCompletion B)ˣ → Gal(AlgebraicClosure (v.adicCompletion B) / v.adicCompletion B),
      IsLocalArtinMap v rec ∧ ∀ x, ldf348_ab (rec x) = artinMap (v.adicCompletion B) x := by
  let K := v.adicCompletion B
  have h (x : Kˣ) : ∃ σ : Gal(AlgebraicClosure K/K), ldf348_ab σ = artinMap K x :=
    QuotientGroup.mk_surjective (artinMap K x)
  choose rec hrec using h
  refine ⟨rec, ⟨fun x hx ↦ ldf348_residueFrobeniusPower_of_uniformizer_artin v x hx _ (hrec x),
    ?_⟩, hrec⟩
  intro L hfinite habelian
  exact ldf348_artin_lifts_on_abelian L rec hrec

end

section

open IsDedekindDomain.HeightOneSpectrum

-- Change the base and ambient fields simultaneously, preserving the norm on each finite layer.
private theorem ldf348_layer {K K' Ω Ω' : Type*} [Field K] [Field K'] [Field Ω] [Field Ω']
    [Algebra K Ω] [Algebra K' Ω'] (e : K ≃+* K') (j : Ω ≃+* Ω')
    (hj : ∀ a, j (algebraMap K Ω a) = algebraMap K' Ω' (e a))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E] :
    ∃ E' : IntermediateField K' Ω', FiniteDimensional K' E' ∧ IsAbelianGalois K' E' ∧
      (∀ z ∈ E, j z ∈ E') ∧ ∀ y : E, ∃ y' : E', e (Algebra.norm K y) = Algebra.norm K' y' := by
  let : Algebra K' E := ((algebraMap K E).comp e.symm.toRingHom).toAlgebra
  let i : E →ₐ[K'] Ω' := {
    j.toRingHom.comp E.val.toRingHom with
    commutes' := fun a ↦ (hj (e.symm a)).trans (congrArg (algebraMap K' Ω') (e.apply_symm_apply a)) }
  let d := i.equivFieldRange.toRingEquiv
  have he : (algebraMap K' i.fieldRange).comp e.toRingHom = d.toRingHom.comp (algebraMap K E) :=
    RingHom.ext fun x ↦ Subtype.ext (hj x).symm
  refine ⟨i.fieldRange, Module.Finite.of_equiv_equiv e d he,
    IsAbelianGalois.of_equiv_equiv e d he, fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩, fun y ↦ ⟨d y, ?_⟩⟩
  exact e.eq_symm_apply.mp (Algebra.norm_eq_of_equiv_equiv e d he y)

variable {B C : Type*} [Field B] [NumberField B] [Field C] [NumberField C]
variable {v : HeightOneSpectrum (𝓞 B)} {w : HeightOneSpectrum (𝓞 C)}
variable {A A' : Type*} [Field A] [Field A']
  [Algebra (v.adicCompletion B) A] [Algebra (w.adicCompletion C) A']

local notation "K" => v.adicCompletion B
local notation "L" => w.adicCompletion C

private theorem ldf348_integral_map (e : K ≃+* L) (he : ∀ x, Valued.v (e x) = Valued.v x)
    (j : A ≃+* A') (hj : ∀ a, j (algebraMap K A a) = algebraMap L A' (e a))
    {x : A} (hx : IsLocalIntegral v x) : IsLocalIntegral w (j x) := by
  let f := e.toRingHom.restrict (v.adicCompletionIntegers B) (w.adicCompletionIntegers C)
    (fun a ha ↦ by
      rw [mem_adicCompletionIntegers, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he]
      exact ha)
  have h := RingHom.IsIntegralElem.map hx j.toRingHom
  have hcomp : j.toRingHom.comp ((algebraMap K A).comp (v.adicCompletionIntegers B).subtype) =
      ((algebraMap L A').comp (w.adicCompletionIntegers C).subtype).comp f :=
    RingHom.ext fun a ↦ hj a
  rw [hcomp] at h
  exact h.of_comp

private theorem ldf348_transport (e : K ≃+* L) (he : ∀ x, Valued.v (e x) = Valued.v x)
    (hq : w.asIdeal.absNorm = v.asIdeal.absNorm) (j : A ≃+* A')
    (hj : ∀ a, j (algebraMap K A a) = algebraMap L A' (e a))
    {r : Lˣ → Gal(A'/L)} (hr : IsLocalArtinMap w r) :
    ∃ s : Kˣ → Gal(A/K), IsLocalArtinMap v s ∧
      ∀ x z, j (s x z) = r (Units.mapEquiv e.toMulEquiv x) (j z) := by
  let u := Units.mapEquiv e.toMulEquiv
  let s : Kˣ → Gal(A/K) := fun x ↦ AlgEquiv.ofCommutes
    ((j.trans (r (u x)).toRingEquiv).trans j.symm) (fun a ↦ by
      simp only [RingEquiv.trans_apply, hj, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
      rw [← hj, j.symm_apply_apply])
  have hs (x z) : j (s x z) = r (u x) (j z) := j.apply_symm_apply _
  refine ⟨s, ⟨?_, ?_⟩, hs⟩
  · intro x hx y hy
    have hu : adicOrd w (e x) = 1 := by rw [adicOrd, he]; exact hx
    have hb := hr.1 (u x) hu (j y) (ldf348_integral_map e he j hj hy)
    simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one, hq, ← hs, ← map_pow,
      ← map_sub] at hb ⊢
    refine ⟨?_, fun t ht ht' ↦ hb.2 (j t) (by rw [← map_mul, ht, map_one])
      (ldf348_integral_map e he j hj ht')⟩
    have he' (x) : Valued.v (e.symm x) = Valued.v x := by rw [← he, e.apply_symm_apply]
    have hj' (a) : j.symm (algebraMap L A' a) = algebraMap K A (e.symm a) := by
      apply j.injective
      rw [j.apply_symm_apply, hj, e.apply_symm_apply]
    simpa only [j.symm_apply_apply] using ldf348_integral_map e.symm he' j.symm hj' hb.1
  · intro E hfin hab
    obtain ⟨E', hf, ha, hm, hn⟩ := ldf348_layer e j hj E
    obtain ⟨hmul, hnorm⟩ := hr.2 E' hf ha
    constructor
    · intro x y z hz
      apply j.injective
      rw [hs, map_mul, hs, hs, hmul _ _ _ (hm _ hz)]
    · intro y hy z hz
      obtain ⟨y', hy'⟩ := hn y
      have hnz : Algebra.norm L y' ≠ 0 := by rw [← hy']; exact (map_ne_zero e).mpr hy
      have hu : u (Units.mk0 _ hy) = Units.mk0 _ hnz := Units.ext hy'
      apply j.injective
      rw [hs, hu, hnorm _ _ _ (hm _ hz)]

end

section

open IsDedekindDomain.HeightOneSpectrum

-- TauCeti's class formation is defined for fields in Type. Shrink the number field
-- first, then use the induced isomorphism of completions with its valuation identity.
private theorem ldf348_small_base {B : Type*} [Field B] [NumberField B] (v : HeightOneSpectrum (𝓞 B)) :
    ∃ (C : Type) (_ : Field C) (_ : NumberField C) (w : HeightOneSpectrum (𝓞 C))
      (e : v.adicCompletion B ≃+* w.adicCompletion C),
      (∀ x, Valued.v (e x) = Valued.v x) ∧ w.asIdeal.absNorm = v.asIdeal.absNorm := by
  have : Small.{0} B := Module.Finite.small ℚ B
  let C := Shrink.{0} B
  let f : B ≃+* C := (Shrink.ringEquiv B).symm
  have : NumberField C := NumberField.of_ringEquiv B _ f
  let w := equivOfRingEquiv (RingOfIntegers.mapRingEquiv f) v
  have hf := f.valuation_equivOfRingEquiv v
  refine ⟨C, inferInstance, inferInstance, w, adicCompletionCongr v w f hf,
    valued_adicCompletionCongr hf, ?_⟩
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact (Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv f)
    (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv f) v)).toEquiv).symm

end

section

open TauCeti TauCeti.ClassFieldTheory ValuativeRel

-- Uniformizers generate the whole multiplicative group. Multiply x by a suitable power
-- of one fixed uniformizer to obtain a second one.
private theorem ldf348_ext {K G : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Group G] (f g : Kˣ →* G)
    (h : ∀ x, IsUniformizer K x → f x = g x) (x : Kˣ) : f x = g x := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  let n := 1 - (normalizedValuation K x).toAdd
  have hx : IsUniformizer K (x * π ^ n) := by
    rw [isUniformizer_def, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one
      ((isUniformizer_def π).mp hπ)]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, n]
    omega
  have he := h _ hx
  rw [map_mul, map_mul, map_zpow, map_zpow, h π hπ] at he
  exact mul_right_cancel he

private theorem ldf348_restrict_mono {K A : Type*} [Field K] [Field A] [Algebra K A]
    {L M : IntermediateField K A} [Normal K L] [Normal K M] (h : L ≤ M)
    {σ τ : Gal(A/K)} (he : AlgEquiv.restrictNormalHom M σ = AlgEquiv.restrictNormalHom M τ) :
    AlgEquiv.restrictNormalHom L σ = AlgEquiv.restrictNormalHom L τ := by
  refine AlgEquiv.ext fun z ↦ Subtype.ext ?_
  let y : M := ⟨z, h z.property⟩
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
  exact (AlgEquiv.restrictNormalHom_apply M σ y).symm.trans
    ((congrArg (fun a : Gal(M/K) ↦ (a y : A)) he).trans
      (AlgEquiv.restrictNormalHom_apply M τ y))

variable {B : Type} [Field B] [NumberField B] {v : HeightOneSpectrum (𝓞 B)}
local notation "K" => v.adicCompletion B
local notation "A" => AlgebraicClosure K

-- On a finite unramified extension the residue action detects the automorphism.
private theorem ldf348_unramified (τ σ : Gal(A/K)) (ht : IsResidueFrobeniusPower v τ 1)
    (hs : IsArithFrobeniusLift K σ) (L : IntermediateField K A)
    [FiniteDimensional K L] [IsGalois K L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [IsUnramified K L] :
    AlgEquiv.restrictNormalHom L τ = AlgEquiv.restrictNormalHom L σ := by
  apply (residueFieldAutEquiv («K» := K) (L := L)).injective
  apply AlgEquiv.ext
  intro y
  obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective y
  rw [residueFieldAutEquiv_apply, residueFieldAutEquiv_apply,
    MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgAut_apply,
    MulSemiringAction.toAlgEquiv_apply, MulSemiringAction.toAlgEquiv_apply]
  have hf := hs.restrictNormal_smul_residueField_eq_pow L (IsLocalRing.residue 𝒪[L] t)
  rw [v.natCard_residueField_adicCompletion_eq_absNorm] at hf
  have hnu := ht _ ((ldf348_isLocalIntegral_coe_iff v (t : L)).mpr t.property)
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one] at hnu
  exact ((ldf348_frob_iff v τ t).mp hnu).trans hf.symm

-- The canonical symbol fixes the field of its cyclic subgroup. The norm criterion
-- and the assumed norm annihilation put every other candidate in that subgroup.
private theorem ldf348_cyclic {r : Kˣ → Gal(A/K)} (hr : IsLocalArtinMap (Ω := A) v r) (x : Kˣ)
    (σ : Gal(A/K)) (hs : ldf348_ab σ = artinMap K x)
    (M : IntermediateField K A) [FiniteDimensional K M] [IsAbelianGalois K M] :
    ∃ n : ℤ, AlgEquiv.restrictNormalHom M (σ ^ n) = AlgEquiv.restrictNormalHom M (r x) := by
  let a := AlgEquiv.restrictNormalHom M σ
  let H := Subgroup.zpowers a
  let D := IntermediateField.fixedField H
  let P := IntermediateField.lift D
  have hle : P ≤ M := IntermediateField.lift_le D
  have hf : FiniteDimensional K P :=
    Module.Finite.equiv (IntermediateField.liftAlgEquiv D).toLinearEquiv
  have ha : IsAbelianGalois K P := .of_algHom (IntermediateField.inclusion hle)
  have hn : x ∈ normGroup K P := by
    refine mem_normGroup_of_mk_eq_artinMap_of_fixes K σ hs P ?_
    intro z
    let y : M := ⟨(z : A), hle z.property⟩
    have hy : y ∈ D := (IntermediateField.mem_lift (E := D) y).mp z.property
    have hfix : a y = y := hy ⟨a, Subgroup.mem_zpowers _⟩
    exact (AlgEquiv.restrictNormalHom_apply M σ y).symm.trans (congrArg Subtype.val hfix)
  obtain ⟨u, hu⟩ := mem_normGroup_iff_exists_normUnits.mp hn
  have hm : AlgEquiv.restrictNormalHom M (r x) ∈ H := by
    refine (IntermediateField.fixingSubgroup_fixedField H).le ?_
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    have hne : Algebra.norm K (u : P) ≠ 0 := Algebra.norm_ne_zero_iff.mpr u.ne_zero
    have he : Units.mk0 _ hne = x := by
      refine Eq.trans ?_ hu
      exact Units.ext (Algebra.coe_normUnits K u).symm
    rw [← he]
    exact (hr.2 P hf ha).2 u hne _ ((IntermediateField.mem_lift (E := D) y).mpr hy)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hm
  exact ⟨n, (map_zpow (AlgEquiv.restrictNormalHom M) σ n).trans hn⟩

-- Take an unramified extension whose degree equals the order on E. Frobenius on it
-- forces the power given by the cyclic subgroup argument to be 1 modulo this order.
private theorem ldf348_uniformizer {r : Kˣ → Gal(A/K)} (hr : IsLocalArtinMap (Ω := A) v r) (π : Kˣ)
    (hπ : IsUniformizer K π) (σ : Gal(A/K)) (hs : ldf348_ab σ = artinMap K π)
    (E : IntermediateField K A) [FiniteDimensional K E] [IsAbelianGalois K E] :
    AlgEquiv.restrictNormalHom E (r π) = AlgEquiv.restrictNormalHom E σ := by
  let d := orderOf (AlgEquiv.restrictNormalHom E σ)
  have hd : d ≠ 0 := (isOfFinOrder_of_finite _).orderOf_pos.ne'
  let U := unramifiedExtension K A d
  let := finiteIntermediateFieldValuativeRel K A U
  let := finiteIntermediateFieldTopology K A U
  have := finiteIntermediateField_isNonarchimedeanLocalField K A U
  have := finiteIntermediateField_valuativeExtension K A U
  have : IsUnramified K U := isUnramified_unramifiedExtension
  have hF := isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer K hπ σ hs
  have hgen : Subgroup.zpowers (AlgEquiv.restrictNormalHom U σ) = ⊤ :=
    hF.zpowers_restrictNormalHom_unramifiedExtension
  have : IsCyclic Gal(U/K) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, hgen⟩
  have : IsAbelianGalois K U := .of_isCyclic K U
  have hord : orderOf (AlgEquiv.restrictNormalHom U σ) = d :=
    (orderOf_eq_card_of_zpowers_eq_top hgen).trans (natCard_algEquiv_unramifiedExtension hd)
  have hval : adicOrd v π = 1 := by
    rw [adicOrd, v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ, WithZero.log_exp, neg_neg]
  obtain ⟨n, hn⟩ := ldf348_cyclic hr π σ hs (E ⊔ U)
  have hu := (ldf348_restrict_mono (show U ≤ E ⊔ U from le_sup_right) hn).trans
    (ldf348_unramified (r π) σ (hr.1 π hval) hF U)
  have hpow : AlgEquiv.restrictNormalHom U σ ^ n = AlgEquiv.restrictNormalHom U σ ^ (1 : ℤ) := by
    rw [← map_zpow, hu, zpow_one]
  rw [← orderOf_dvd_sub_iff_zpow_eq_zpow, hord] at hpow
  rw [← ldf348_restrict_mono (show E ≤ E ⊔ U from le_sup_left) hn, map_zpow]
  have hp : (AlgEquiv.restrictNormalHom E σ) ^ n =
      (AlgEquiv.restrictNormalHom E σ) ^ (1 : ℤ) := by
    rw [← orderOf_dvd_sub_iff_zpow_eq_zpow]
    exact hpow
  exact hp.trans (zpow_one _)

private def ldf348_restriction {r : Kˣ → Gal(A/K)} (hr : IsLocalArtinMap (Ω := A) v r)
    (E : IntermediateField K A) [FiniteDimensional K E] [IsAbelianGalois K E] :
    Kˣ →* Gal(E/K) :=
  MonoidHom.mk' (fun x ↦ AlgEquiv.restrictNormalHom E (r x)) fun x y ↦ by
    refine AlgEquiv.ext fun z ↦ Subtype.ext ?_
    rw [← map_mul, AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
    exact (hr.2 E inferInstance inferInstance).1 x y z z.property

private theorem ldf348_equal_small {s : Kˣ → Gal(A/K)}
    {r : Kˣ → Gal(A/K)} (hr : IsLocalArtinMap (Ω := A) v r) (hs : IsLocalArtinMap (Ω := A) v s)
    (E : IntermediateField K A) [FiniteDimensional K E] [IsAbelianGalois K E]
    (x : Kˣ) (z : A) (hz : z ∈ E) : r x z = s x z := by
  have he : AlgEquiv.restrictNormalHom E (r x) = AlgEquiv.restrictNormalHom E (s x) := by
    refine ldf348_ext (ldf348_restriction hr E) (ldf348_restriction hs E) ?_ x
    intro π hπ
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap K π)
    exact (ldf348_uniformizer hr π hπ σ hσ E).trans (ldf348_uniformizer hs π hπ σ hσ E).symm
  let y : E := ⟨z, hz⟩
  exact (AlgEquiv.restrictNormalHom_apply E (r x) y).symm.trans
    ((congrArg (fun a : Gal(E/K) ↦ (a y : A)) he).trans
      (AlgEquiv.restrictNormalHom_apply E (s x) y))

end

section

-- Push an arbitrary Artin map to a chosen isomorphic local field.
private theorem ldf348_forward {B C : Type*} [Field B] [NumberField B] [Field C] [NumberField C]
    {v : HeightOneSpectrum (𝓞 B)} {w : HeightOneSpectrum (𝓞 C)}
    {A A' : Type*} [Field A] [Field A']
    [Algebra (v.adicCompletion B) A] [Algebra (w.adicCompletion C) A']
    (e : v.adicCompletion B ≃+* w.adicCompletion C) (he : ∀ x, Valued.v (e x) = Valued.v x)
    (hq : w.asIdeal.absNorm = v.asIdeal.absNorm) (j : A ≃+* A')
    (hj : ∀ a, j (algebraMap (v.adicCompletion B) A a) = algebraMap (w.adicCompletion C) A' (e a))
    {r : (v.adicCompletion B)ˣ → Gal(A/v.adicCompletion B)} (hr : IsLocalArtinMap v r) :
    ∃ s : (w.adicCompletion C)ˣ → Gal(A'/w.adicCompletion C), IsLocalArtinMap w s ∧
      ∀ x z, j (r x z) = s (Units.mapEquiv e.toMulEquiv x) (j z) := by
  have he' (x) : Valued.v (e.symm x) = Valued.v x := by rw [← he, e.apply_symm_apply]
  have hj' (a) : j.symm (algebraMap (w.adicCompletion C) A' a) =
      algebraMap (v.adicCompletion B) A (e.symm a) := by
    apply j.injective
    rw [j.apply_symm_apply, hj, e.apply_symm_apply]
  obtain ⟨s, hs, hsr⟩ := ldf348_transport e.symm he' hq.symm j.symm hj' hr
  refine ⟨s, hs, fun x z ↦ ?_⟩
  apply j.symm.injective
  rw [hsr, j.symm_apply_apply, j.symm_apply_apply]
  have hx : Units.mapEquiv e.symm.toMulEquiv (Units.mapEquiv e.toMulEquiv x) = x :=
    Units.ext (e.symm_apply_apply _)
  rw [hx]

end

section LocalArtin

variable {F : Type uF} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω]

local notation "Kv" => v.adicCompletion F

/-- Paper: Complete §III.2.6.1 (cited as [10, Ch. VI] and [12]). Reference (to be proved from Tau Ceti): existence of the
local reciprocity map of local class field theory with the arithmetic Frobenius normalization
(Neukirch, Algebraic Number Theory, Ch. V, Theorem 1.3 and Proposition 1.8; Milne, Class
Field Theory, Ch. I, Theorem 1.1). -/
theorem exists_isLocalArtinMap [IsAlgClosure Kv Ω] :
    ∃ rec : Kvˣ → (Ω ≃ₐ[Kv] Ω), IsLocalArtinMap v rec := by
  obtain ⟨C, hC, hn, w, e, he, hq⟩ := ldf348_small_base v
  obtain ⟨r, hr, _⟩ := ldf348_exists_small w
  let j := IsAlgClosure.equivOfEquiv Ω (AlgebraicClosure (w.adicCompletion C)) e
  obtain ⟨s, hs, _⟩ := ldf348_transport e he hq j (IsAlgClosure.equivOfEquiv_algebraMap _ _ e) hr
  exact ⟨s, hs⟩

/-- Paper: Complete §III.2.6.1. Reference (to be proved from Tau Ceti): uniqueness of the local reciprocity map (Milne,
Class Field Theory, Ch. I, Theorem 1.1): two local Artin maps agree on every finite abelian
extension. -/
theorem IsLocalArtinMap.eq_on_abelian [IsAlgClosure Kv Ω] {rec rec' : Kvˣ → (Ω ≃ₐ[Kv] Ω)}
    (h : IsLocalArtinMap v rec) (h' : IsLocalArtinMap v rec') (E : IntermediateField Kv Ω)
    [FiniteDimensional Kv E] [IsAbelianGalois Kv E] (x : Kvˣ) (z : Ω) (hz : z ∈ E) :
    rec x z = rec' x z := by
  obtain ⟨C, hC, hn, w, e, he, hq⟩ := ldf348_small_base v
  let j := IsAlgClosure.equivOfEquiv Ω (AlgebraicClosure (w.adicCompletion C)) e
  have hj := IsAlgClosure.equivOfEquiv_algebraMap Ω (AlgebraicClosure (w.adicCompletion C)) e
  obtain ⟨r, hr, hrj⟩ := ldf348_forward e he hq j hj h
  obtain ⟨s, hs, hsj⟩ := ldf348_forward e he hq j hj h'
  obtain ⟨E', hf, ha, hm, _⟩ := ldf348_layer e j hj E
  apply j.injective
  rw [hrj, hsj]
  exact ldf348_equal_small hr hs E' _ _ (hm z hz)

end LocalArtin

section Sec8aWitnessHelpers

open HeightOneSpectrum Polynomial

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω]

/-- An element of K is integral over 𝒪_K in Ω exactly when it lies in 𝒪_K. -/
private theorem sec8a_isLocalIntegral_algebraMap_iff (x : v.adicCompletion F) :
    IsLocalIntegral v (algebraMap (v.adicCompletion F) Ω x) ↔ Valued.v x ≤ 1 := by
  constructor
  · rintro ⟨P, hP, hroot⟩
    rw [← Polynomial.hom_eval₂, map_eq_zero] at hroot
    have hint : IsIntegral (v.adicCompletionIntegers F) x := ⟨P, hP, hroot⟩
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact y.property
  · intro hx
    refine ⟨X - C (⟨x, hx⟩ : v.adicCompletionIntegers F), monic_X_sub_C _, ?_⟩
    rw [eval₂_sub, eval₂_X, eval₂_C]
    exact sub_self _

private theorem sec8a_not_isLocalNonunit_one : ¬ IsLocalNonunit v (1 : Ω) := by
  intro h
  refine h.2 1 (one_mul 1) ?_
  have h1 := (sec8a_isLocalIntegral_algebraMap_iff v (Ω := Ω) 1).mpr (by rw [map_one])
  rwa [map_one] at h1

private theorem sec8a_isLocalNonunit_algebraMap {x : v.adicCompletion F}
    (hx : Valued.v x < 1) : IsLocalNonunit v (algebraMap (v.adicCompletion F) Ω x) := by
  refine ⟨(sec8a_isLocalIntegral_algebraMap_iff v x).mpr hx.le, fun t ht hint ↦ ?_⟩
  have ht' : t = algebraMap (v.adicCompletion F) Ω x⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left ht
  rw [ht', sec8a_isLocalIntegral_algebraMap_iff, map_inv₀] at hint
  have hx0 : Valued.v x ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hint
    rw [ht', (Valuation.zero_iff _).mp h0, inv_zero, map_zero, zero_mul] at ht
    exact zero_ne_one ht
  have h1 : (Valued.v x)⁻¹ * Valued.v x ≤ 1 * Valued.v x := mul_le_mul' hint le_rfl
  rw [inv_mul_cancel₀ hx0, one_mul] at h1
  exact absurd hx (not_lt.mpr h1)

/-- Over an algebraically closed Ω the identity is not the first power of residue Frobenius:
a root y of X^q − X − 1 is integral and y − y^q = −1 is a unit. -/
private theorem sec8a_not_isResidueFrobeniusPower_one_one [IsAlgClosed Ω] :
    ¬ IsResidueFrobeniusPower v (1 : Ω ≃ₐ[v.adicCompletion F] Ω) 1 := by
  intro hF
  have hq : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
  have hdegΩ : degree (X ^ v.asIdeal.absNorm - (X + C (1 : Ω))) ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt (by
      rw [degree_X_pow, degree_X_add_C]
      exact_mod_cast hq), degree_X_pow]
    exact_mod_cast (by omega : v.asIdeal.absNorm ≠ 0)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdegΩ
  have hyq : y ^ v.asIdeal.absNorm = y + 1 := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_X, eval_C] at hy
    exact sub_eq_zero.mp hy
  have hint : IsLocalIntegral v y := by
    refine ⟨X ^ v.asIdeal.absNorm - (X + C 1), monic_X_pow_sub (by
      rw [degree_X_add_C]
      exact_mod_cast hq), ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_X, eval₂_C, map_one, hyq, sub_self]
  have h := hF y hint
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one, AlgEquiv.one_apply] at h
  rw [hyq, sub_add_cancel_left] at h
  refine h.2 (-1) (by ring) ?_
  have h1 := (sec8a_isLocalIntegral_algebraMap_iff v (Ω := Ω) (-1)).mpr (by
    rw [Valuation.map_neg, map_one])
  rwa [map_neg, map_one] at h1

/-- The prime `(2)` of `𝓞 ℚ`. -/
private theorem sec8a_exists_prime_two :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal = Ideal.span {((2 : ℕ) : 𝓞 ℚ)} := by
  let J : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : J.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  let e := Rat.ringOfIntegersEquiv.symm
  have hJ : Ideal.map e J = Ideal.span {((2 : ℕ) : 𝓞 ℚ)} := by
    change Ideal.map e (Ideal.span {(2 : ℤ)}) = _
    rw [Ideal.map_span, Set.image_singleton, map_ofNat, Nat.cast_ofNat]
  have h2 : (2 : 𝓞 ℚ) ≠ 0 := fun h ↦ by
    have h' := congrArg Rat.ringOfIntegersEquiv h
    rw [map_ofNat, map_zero] at h'
    exact absurd h' (by decide)
  exact ⟨⟨Ideal.map e J, Ideal.map_isPrime_of_equiv (I := J) e, by
    rw [hJ, Nat.cast_ofNat]
    exact fun h ↦ h2 (Ideal.span_singleton_eq_bot.mp h)⟩, hJ⟩

end Sec8aWitnessHelpers

section

open TauCeti TauCeti.ClassFieldTheory

-- Equality on finite abelian extensions identifies the absolute Artin class: each
-- element of the maximal abelian extension generates a finite abelian extension.
private theorem ldf348_class {B : Type} [Field B] [NumberField B] {v : HeightOneSpectrum (𝓞 B)}
    {r : (v.adicCompletion B)ˣ → Gal(AlgebraicClosure (v.adicCompletion B)/v.adicCompletion B)}
    (hr : IsLocalArtinMap v r) (x : (v.adicCompletion B)ˣ) :
    ldf348_ab (r x) = artinMap (v.adicCompletion B) x := by
  let K := v.adicCompletion B
  let A := AlgebraicClosure K
  obtain ⟨s, hs', hs⟩ := ldf348_exists_small v
  refine Eq.trans ?_ (hs x)
  suffices (r x : TopologicalAbelianization Gal(A/K)) = (s x : TopologicalAbelianization Gal(A/K))
      from this
  apply (topologicalAbelianizationEquivMaximalAbelianExtension K A).injective
  rw [AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk,
    AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk]
  refine AlgEquiv.ext fun z ↦ Subtype.ext ?_
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
  let E := IntermediateField.adjoin K ({(z : A)} : Set A)
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (z : A))
  have : IsAbelianGalois K E := le_maximalAbelianExtension_iff.mp
    (IntermediateField.adjoin_simple_le_iff.mpr z.property)
  exact ldf348_equal_small hr hs' E x _ (IntermediateField.mem_adjoin_simple_self K (z : A))

-- Compare the absolute Artin classes using the given identification of the two
-- closures. Changing the extension of a field embedding only conjugates the lift.
private theorem ldf348_norm_conj {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (j : AlgebraicClosure L ≃+* AlgebraicClosure K)
    (hj : ∀ a : K, j (algebraMap L (AlgebraicClosure L) (algebraMap K L a)) =
      algebraMap K (AlgebraicClosure K) a)
    (x : Lˣ) (τ : Gal(AlgebraicClosure L/L)) (hτ : ldf348_ab τ = artinMap L x) :
    ∃ σ : Gal(AlgebraicClosure K/K), ldf348_ab σ = artinMap K (Algebra.normUnits K x) ∧
      ∀ y, j (τ y) = σ (j y) := by
  have : ValuativeExtension K L := ValuativeExtension.of_isIntegral K L
  let i : L →ₐ[K] AlgebraicClosure K := {
    j.toRingHom.comp (algebraMap L (AlgebraicClosure L)) with commutes' := hj }
  let ι : L →ₐ[K] SeparableClosure K := i.codRestrict _ fun y ↦
    (map_mem_separableClosure_iff i).mpr (Algebra.IsSeparable.isSeparable K y)
  let σ : Gal(AlgebraicClosure K/K) := AlgEquiv.ofCommutes
    ((j.symm.trans τ.toRingEquiv).trans j) (fun a ↦ by
      simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
      rw [← hj, j.symm_apply_apply, τ.commutes])
  have hs (y) : j (τ y) = σ (j y) :=
    congrArg (fun t ↦ j (τ t)) (j.symm_apply_apply y).symm
  refine ⟨σ, ?_, hs⟩
  obtain ⟨γ, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj K L ι j (fun _ ↦ rfl)
  let q : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroupAbelianization K :=
    QuotientGroup.mk' _
  let σ' : Field.absoluteGaloisGroup K := σ
  have hq : q (absoluteGaloisGroupExtend K L ι τ) = q σ' := by
    rw [hγ τ σ' hs, map_mul, map_mul, map_inv, mul_comm (q γ), mul_assoc, mul_inv_cancel, mul_one]
  exact hq.symm.trans (artinMap_norm L ι x τ hτ)

-- The square of completions determines the small-field algebra structure. The
-- induced square of closures is the one used to compare the actions on points.
private theorem ldf348_norm_square {K L Ω : Type*} [Field K] [Field L] [Field Ω]
    [Algebra K L] [FiniteDimensional K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {k l : Type} [Field k] [Field l] [CharZero k]
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
    (e : K ≃+* k) (f : L ≃+* l)
    (i : Ω ≃+* AlgebraicClosure k) (j : Ω ≃+* AlgebraicClosure l)
    (hi : ∀ a, i (algebraMap K Ω a) = algebraMap k (AlgebraicClosure k) (e a))
    (hj : ∀ a, j (algebraMap L Ω a) = algebraMap l (AlgebraicClosure l) (f a))
    (x : Lˣ) (τ : Gal(AlgebraicClosure l/l)) (σ : Gal(AlgebraicClosure k/k))
    (hτ : ldf348_ab τ = artinMap l (Units.mapEquiv f.toMulEquiv x))
    (hσ : ldf348_ab σ = artinMap k (Units.mapEquiv e.toMulEquiv
      (Units.map (Algebra.norm K : L →* K) x)))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E]
    (z : Ω) (hz : z ∈ E) : i (j.symm (τ (j z))) = σ (i z) := by
  let : Algebra k l :=
    (f.toRingHom.comp ((algebraMap K L).comp e.symm.toRingHom)).toAlgebra
  have hbase (a) : algebraMap k l (e a) = f (algebraMap K L a) :=
    congrArg (fun t ↦ f (algebraMap K L t)) (e.symm_apply_apply a)
  have hc : (algebraMap k l).comp e.toRingHom = f.toRingHom.comp (algebraMap K L) :=
    RingHom.ext hbase
  have : FiniteDimensional k l := Module.Finite.of_equiv_equiv e f hc
  let d := j.symm.trans i
  have hd (a : k) : d (algebraMap l (AlgebraicClosure l) (algebraMap k l a)) =
      algebraMap k (AlgebraicClosure k) a := by
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [hbase, ← hj, RingEquiv.trans_apply, j.symm_apply_apply, ← IsScalarTower.algebraMap_apply, hi]
  obtain ⟨ρ, hρ, hact⟩ := ldf348_norm_conj d hd _ τ hτ
  have hn : Units.mapEquiv e.toMulEquiv (Units.map (Algebra.norm K : L →* K) x) =
      Algebra.normUnits k (Units.mapEquiv f.toMulEquiv x) := by
    apply Units.ext
    rw [Algebra.coe_normUnits]
    exact e.eq_symm_apply.mp (Algebra.norm_eq_of_equiv_equiv e f hc (x : L))
  obtain ⟨M, _, ha, hm, _⟩ := ldf348_layer e i hi E
  rw [hn] at hσ
  have h := hact (j z)
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, j.symm_apply_apply] at h
  exact h.trans (ldf348_ab_apply ρ σ (hρ.trans hσ.symm) M _ (hm z hz))

end

section LocalArtinNorm

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω] [Algebra (w.adicCompletion H) Ω]

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H

/-- Paper: Complete §III.2.6.2, proof of Proposition III.2.6.2.1, p. 274 (rec_L read through rec_K, cited as
[10, Ch. VI]). Functoriality of local reciprocity under the norm: for a finite extension L/K
of local fields inside Ω and x ∈ L^×, the local Artin symbols rec_L(x) and rec_K(N_{L/K} x)
agree on every finite abelian extension E of K in Ω.
Reference (to be proved from Tau Ceti): Neukirch, Algebraic Number Theory, Ch. IV, Proposition 5.8 (functoriality
of the reciprocity map), applied to local fields by Ch. V, Theorem 1.3. The embedding K → L
is required to carry 𝒪_K into 𝒪_L (`hO`), so that L/K is an extension of valued fields as in
the cited statement. -/
theorem IsLocalArtinMap.norm_functorial [Algebra Kv Lw] [FiniteDimensional Kv Lw]
    (hO : ∀ a : v.adicCompletionIntegers F, algebraMap Kv Lw (a : Kv) ∈ w.adicCompletionIntegers H)
    [IsScalarTower Kv Lw Ω] [IsAlgClosure Lw Ω] {recK : Kvˣ → (Ω ≃ₐ[Kv] Ω)}
    {recL : Lwˣ → (Ω ≃ₐ[Lw] Ω)} (hK : IsLocalArtinMap v recK) (hL : IsLocalArtinMap w recL)
    (E : IntermediateField Kv Ω) [FiniteDimensional Kv E] [IsAbelianGalois Kv E] (x : Lwˣ)
    (z : Ω) (hz : z ∈ E) :
    recL x z = recK (Units.map (Algebra.norm Kv : Lw →* Kv) x) z := by
  -- Compatibility of the valuations follows already from finiteness and Henselianity.
  clear hO
  have : IsAlgClosure Kv Ω := IsAlgClosure.ofAlgebraic Kv Lw Ω
  obtain ⟨B, hB, hB', v', e, he, hq⟩ := ldf348_small_base v
  obtain ⟨C, hC, hC', w', f, hf, hq'⟩ := ldf348_small_base w
  let i := IsAlgClosure.equivOfEquiv Ω (AlgebraicClosure (v'.adicCompletion B)) e
  let j := IsAlgClosure.equivOfEquiv Ω (AlgebraicClosure (w'.adicCompletion C)) f
  have hi := IsAlgClosure.equivOfEquiv_algebraMap Ω (AlgebraicClosure (v'.adicCompletion B)) e
  have hj := IsAlgClosure.equivOfEquiv_algebraMap Ω (AlgebraicClosure (w'.adicCompletion C)) f
  obtain ⟨r, hr, hri⟩ := ldf348_forward e he hq i hi hK
  obtain ⟨s, hs, hsj⟩ := ldf348_forward f hf hq' j hj hL
  apply i.injective
  rw [hri, ← j.symm_apply_apply (recL x z), hsj]
  exact ldf348_norm_square e f i j hi hj x _ _ (ldf348_class hs _) (ldf348_class hr _) E z hz

end LocalArtinNorm

section DivisionCoordinates

open IsLocalRing

section Roots

variable {R L Ω : Type*} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  [Field L] [Algebra R L] [Field Ω] [Algebra L Ω] [Algebra R Ω] [IsScalarTower R L Ω]
  {g : PowerSeries R} {W : Polynomial R} {U : PowerSeries R}

local notation "A" => (PowerSeries R ⧸ Ideal.span (singleton g : Set (PowerSeries R)))
local notation "Pt" => (L ⊗[R] A) →ₐ[L] Ω

private theorem division_coordinate_eval (h : g.IsWeierstrassFactorization W U) (P : Pt) :
    let t := P (1 ⊗ₜ Ideal.Quotient.mk _ PowerSeries.X)
    ∃ ht : Polynomial.aeval t W = 0, ∀ f : PowerSeries R,
      P (1 ⊗ₜ Ideal.Quotient.mk _ f) = h.isDistinguishedAt.aevalRoot ht f := by
  let φ := ((AlgHom.liftEquiv R L A Ω).symm P).comp (Ideal.Quotient.mkₐ R (Ideal.span {g}))
  have he (f : PowerSeries R) : φ f = P (1 ⊗ₜ Ideal.Quotient.mk _ f) := by
    simp only [φ, AlgHom.comp_apply, AlgHom.liftEquiv_symm_apply, Ideal.Quotient.mkₐ_eq_mk]
  have hz : φ g = 0 := by
    rw [he, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g),
      TensorProduct.tmul_zero, map_zero]
  rw [h.eq_mul, map_mul, (h.isUnit.map φ).mul_left_eq_zero, PowerSeries.algHom_coe_eq_aeval,
    he] at hz
  refine ⟨hz, fun f ↦ (he f).symm.trans ?_⟩
  exact DFunLike.congr_fun (h.isDistinguishedAt.eq_aevalRoot hz (he PowerSeries.X)) f

private theorem division_coordinate_range (h : g.IsWeierstrassFactorization W U) :
    Set.range (fun P : Pt ↦ P (1 ⊗ₜ Ideal.Quotient.mk _ PowerSeries.X)) = W.rootSet Ω := by
  ext t
  rw [h.isDistinguishedAt.monic.mem_rootSet]
  constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨ht, -⟩ := division_coordinate_eval h P
    exact ht
  intro ht
  let φ := h.isDistinguishedAt.aevalRoot ht
  have hz : φ g = 0 := by
    simp only [φ, h.eq_mul, map_mul, h.isDistinguishedAt.aevalRoot_coe ht, ht, zero_mul]
  have hk : ∀ f ∈ Ideal.span {g}, φ f = 0 := by
    intro f hf
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, hz, zero_mul]
  let ψ := Ideal.Quotient.liftₐ (Ideal.span {g}) φ hk
  refine ⟨AlgHom.liftEquiv R L A Ω ψ, ?_⟩
  exact (AlgHom.liftEquiv_tmul ψ (1 : L) (Ideal.Quotient.mk _ PowerSeries.X)).trans
    ((one_smul L _).trans (h.isDistinguishedAt.aevalRoot_X ht))

end Roots

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "K" => v.adicCompletion F
local notation "L" => w.adicCompletion H
local notation "O" => v.adicCompletionIntegers F
local notation "R" => w.adicCompletionIntegers H

variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [Algebra (v.adicCompletionIntegers F) (w.adicCompletionIntegers H)]

private theorem division_fixed_residue {Ω : Type*} [Field Ω] [Algebra L Ω]
    {y : Ω} (hy : IsLocalIntegral w y) (h : IsLocalNonunit w (y - y ^ w.asIdeal.absNorm)) :
    ∃ a : R, IsLocalNonunit w (y - algebraMap L Ω (a : L)) := by
  let : Algebra R Ω := ((algebraMap L Ω).comp (R).subtype).toAlgebra
  let A := integralClosure R Ω
  have : IsLocalRing A := TauCeti.IsIntegralClosure.isLocalRing R Ω A
  have hi : Function.Injective (algebraMap R A) := fun _ _ he ↦
    Subtype.ext ((algebraMap L Ω).injective (congrArg (Subalgebra.val A) he))
  have : IsLocalHom (algebraMap R A) :=
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral R A)).isLocalHom hi
  have nonunit (a : A) : IsLocalNonunit w (a : Ω) ↔ residue A a = 0 := by
    constructor
    · intro hn
      by_contra hnz
      obtain ⟨u, rfl⟩ := (residue_ne_zero_iff_isUnit a).mp hnz
      exact hn.2 (↑(u⁻¹ : Aˣ) : A) (congrArg (Subalgebra.val A) u.inv_mul) (u⁻¹ : Aˣ).val.property
    · intro hz
      exact ⟨a.property, fun t ht ht' ↦ (residue_ne_zero_iff_isUnit a).mpr
        (IsUnit.of_mul_eq_one_right (⟨t, ht'⟩ : A) (Subtype.ext ht)) hz⟩
  let b : A := ⟨y, hy⟩
  have hc : w.asIdeal.absNorm = Nat.card (ResidueField R) :=
    (Ideal.absNorm_eq_natCard _).trans
      (Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers («K» := H)).toEquiv)
  have hf := (nonunit (b - b ^ w.asIdeal.absNorm)).mp h
  rw [map_sub, map_pow, sub_eq_zero, hc] at hf
  obtain ⟨r, hr⟩ := (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
    («K» := ResidueField R) (residue A b)).mp hf.symm
  obtain ⟨a, rfl⟩ := residue_surjective r
  refine ⟨a, (nonunit (b - algebraMap R A a)).mpr ?_⟩
  rw [map_sub, ← ResidueField.algebraMap_residue, hr, sub_self]

variable {Ω : Type*} [Field Ω] [Algebra (w.adicCompletion H) Ω] [Algebra (v.adicCompletion F) Ω]
  [IsScalarTower (v.adicCompletion F) (w.adicCompletion H) Ω] [IsAlgClosure (w.adicCompletion H) Ω]

private theorem division_total (D : RelativeLubinTateDatum v w)
    {r : Kˣ → Gal(Ω/K)} (hr : IsLocalArtinMap v r)
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E]
    (hξ : ∀ z ∈ E, r D.xi z = z) (y : Ω) (hy : y ∈ E) (hint : IsLocalIntegral w y) :
    ∃ a : R, IsLocalNonunit w (y - algebraMap L Ω (a : L)) := by
  have := D.finite
  obtain ⟨s, hs⟩ := exists_isLocalArtinMap w (Ω := Ω)
  let π : L := (PowerSeries.coeff 1 D.frobHom.toPowerSeries : R)
  have hn : Algebra.norm K π ≠ 0 := fun h ↦ D.xi.ne_zero (D.xi_norm.trans h)
  let u := Units.mk0 π (Algebra.norm_ne_zero_iff.mp hn)
  have hu : Units.map (Algebra.norm K : L →* K) u = D.xi := Units.ext D.xi_norm.symm
  have hO (a : O) : algebraMap K L (a : K) ∈ (R) := by
    rw [D.compat]
    exact (algebraMap O R a).property
  have hf := hs.1 u D.frob_ord y hint
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one] at hf
  rw [IsLocalArtinMap.norm_functorial hO hr hs E u y hy, hu, hξ y hy] at hf
  exact division_fixed_residue hint hf

end DivisionCoordinates

section RelativeLubinTate

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]

local notation "Kv" => HeightOneSpectrum.adicCompletion F
local notation "Lw" => HeightOneSpectrum.adicCompletion H
local notation "Ov" => HeightOneSpectrum.adicCompletionIntegers F
local notation "Rw" => HeightOneSpectrum.adicCompletionIntegers H

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [Algebra (v.adicCompletionIntegers F) (w.adicCompletionIntegers H)]

/-- Paper: Complete §III.2.6.1, (III.2.6.1.3), p. 273, abstract form. Relative Lubin–Tate reciprocity for a datum
D at level 𝔭^m, with D_m = 𝒪_L⟦X⟧/(φ^{(m)}) and T_m = L(G[𝔭^m](L̄)) generated by the
coordinates of the geometric points: T_m/K is finite abelian; T_m/L is totally ramified;
ker(K^× → Gal(T_m/K)) = ξ^ℤ (1 + 𝔭^m 𝒪_K); and a unit b ∈ 𝒪_K^× acts on the points by
[a] for any a ∈ 𝒪_K with a b ≡ 1 mod 𝔭^m (arithmetic Frobenius normalization).
Reference (to be proved from Tau Ceti): de Shalit, Relative Lubin–Tate groups, Proc. Amer. Math. Soc. 95 (1985),
1–4; Shnidman, Heights of generalized Heegner cycles, Ph.D. thesis, Michigan, 2015,
Ch. IX, Proposition IX.3 (cited as [12, Proposition IX.3] in §8.1 and as [9] in §1 of the
paper). -/
theorem relativeLubinTate_reciprocity (D : RelativeLubinTateDatum v w) (m : ℕ+)
    (Ω : Type*) [Field Ω] [Algebra (Lw w) Ω] [Algebra (Kv v) Ω] [IsScalarTower (Kv v) (Lw w) Ω]
    [IsAlgClosure (Lw w) Ω] (rec : (Kv v)ˣ → (Ω ≃ₐ[Kv v] Ω)) (hrec : IsLocalArtinMap v rec) :
    let Dm := PowerSeries (Rw w) ⧸ Ideal.span {D.iterate m}
    let coord : ((Lw w ⊗[Rw w] Dm) →ₐ[Lw w] Ω) → Ω :=
      fun P ↦ P (1 ⊗ₜ Ideal.Quotient.mk _ PowerSeries.X)
    let Tm : IntermediateField (Lw w) Ω := IntermediateField.adjoin (Lw w) (Set.range coord)
    FiniteDimensional (Kv v) (Tm.restrictScalars (Kv v)) ∧
    IsAbelianGalois (Kv v) (Tm.restrictScalars (Kv v)) ∧
    (∀ y ∈ Tm, IsLocalIntegral w y →
      ∃ a : Rw w, IsLocalNonunit w (y - algebraMap (Lw w) Ω (a : Lw w))) ∧
    (∀ x : (Kv v)ˣ, (∀ z ∈ Tm, rec x z = z) ↔
      ∃ (k : ℤ) (h : Ov v), (x : Kv v) = (D.xi : Kv v) ^ k * (h : Kv v) ∧
        h - 1 ∈ IsLocalRing.maximalIdeal (Ov v) ^ (m : ℕ)) ∧
    (∀ (b : (Ov v)ˣ) (a : Ov v), a * b - 1 ∈ IsLocalRing.maximalIdeal (Ov v) ^ (m : ℕ) →
      ∀ P Q : (Lw w ⊗[Rw w] Dm) →ₐ[Lw w] Ω,
        (∀ t, Q t = rec (Units.map (algebraMap (Ov v) (Kv v)).toMonoidHom b) (P t)) →
        coord Q = P (1 ⊗ₜ Ideal.Quotient.mk _ (D.action.act a).toPowerSeries)) := by
  let : Algebra (Rw w) Ω := ((algebraMap (Lw w) Ω).comp (Rw w).subtype).toAlgebra
  have : IsScalarTower (Rw w) (Lw w) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨W, U, hw, -⟩ := DivisionRoots.prepare D m
  have h := DivisionAction.roots_reciprocity D m hw hrec
  rw [← division_coordinate_range (L := Lw w) (Ω := Ω) hw] at h
  obtain ⟨hf, ha, hξ, hk, hu⟩ := h
  intro Dm coord Tm
  have : FiniteDimensional (Kv v) (Tm.restrictScalars (Kv v)) := hf
  have : IsAbelianGalois (Kv v) (Tm.restrictScalars (Kv v)) := ha
  refine ⟨hf, ha, division_total D hrec (Tm.restrictScalars (Kv v)) hξ, hk, ?_⟩
  intro b a hab P Q hQ
  obtain ⟨ht, he⟩ := division_coordinate_eval hw P
  exact (hQ _).trans ((hu b a hab _ ht).trans (he _).symm)

end RelativeLubinTate

section RelativeLubinTateWitness

local notation "Kp" v => HeightOneSpectrum.adicCompletion ℚ v

section RationalHelpers

open TauCeti

/-- Restrict the binomial action through an isomorphism of the coefficient rings. -/
private theorem sec8a_multiplicative_action {A B : Type*} [CommRing A] [CommRing B]
    [BinomialRing B] (e : A ≃+* B) :
    Nonempty (FormalModule A (FormalGroup.𝔾ₘ (R := A))) := by
  let := e.toRingHom.toAlgebra
  let := e.symm.toRingHom.toAlgebra
  have : IsScalarTower A B A := .of_algebraMap_eq fun x ↦ (e.symm_apply_apply x).symm
  exact ⟨(FormalModule.𝔾ₘ B A).restrictScalars A⟩

variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "O" => v.adicCompletionIntegers ℚ

private theorem sec8a_rational_frobenius (x : O) :
    IsLocalRing.residue O x = IsLocalRing.residue O x ^ v.asIdeal.absNorm := by
  let e := v.residueFieldEquivAdicCompletionIntegers (K := ℚ)
  have hcard : v.asIdeal.absNorm = Nat.card (IsLocalRing.ResidueField O) :=
    (Ideal.absNorm_eq_natCard _).trans (Nat.card_congr e.toEquiv)
  let := Fintype.ofFinite (IsLocalRing.ResidueField O)
  rw [hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]

private theorem sec8a_two_valuation (hv : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)}) :
    Valued.v ((2 : O) : Kp v) = WithZero.exp (-1 : ℤ) := by
  have h2 : (2 : 𝓞 ℚ) ≠ 0 := fun h ↦ v.ne_bot (by rw [hv, h, Ideal.span_singleton_zero])
  rw [← map_ofNat (algebraMap (𝓞 ℚ) O), sec8a_valued_int v 2,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v h2, ← hv,
    multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot), Nat.cast_one]

private theorem sec8a_two_reduction (hv : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)}) :
    ((1 + PowerSeries.X) ^ 2 - 1 : PowerSeries O).map (IsLocalRing.residue O) =
      PowerSeries.X ^ v.asIdeal.absNorm := by
  have hq : v.asIdeal.absNorm = 2 := by
    rw [hv, ← Nat.cast_ofNat, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
      Module.finrank_self, pow_one]
  have hm := sec8a_maximalIdeal_eq_span v (d := 2) (sec8a_two_valuation v hv)
  have hz : IsLocalRing.residue O 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hm.symm ▸ Ideal.mem_span_singleton_self (2 : O))
  have hz' : (2 : PowerSeries (IsLocalRing.ResidueField O)) = 0 := by
    rw [map_ofNat] at hz
    rw [← map_ofNat PowerSeries.C, hz, map_zero]
  rw [hq, map_sub, map_pow, map_add, map_one, PowerSeries.map_X, add_sq, hz',
    zero_mul, zero_mul, add_zero, one_pow, add_sub_cancel_left]

end RationalHelpers

/-- Paper: Complete §III.2.6.1. Non-vacuity of `RelativeLubinTateDatum` (the classical case
K = L = ℚ_p, τ = id): the multiplicative formal group 𝔾_m with φ(X) = (1 + X)^p − 1 and
ξ = p. -/
theorem relativeLubinTateDatum_rational_witness :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (p : ℕ), p.Prime ∧ v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} ∧
      ∃ D : RelativeLubinTateDatum v v, D.law = FormalGroup.𝔾ₘ ∧
        D.frobHom.toPowerSeries =
          ((1 + PowerSeries.X) ^ p - 1 : PowerSeries (HeightOneSpectrum.adicCompletionIntegers ℚ v)) ∧
        (D.xi : Kp v) = p := by
  obtain ⟨v, hv⟩ := sec8a_exists_prime_two
  refine ⟨v, 2, Nat.prime_two, hv, ?_⟩
  rw [Nat.cast_ofNat] at hv
  let A := v.adicCompletionIntegers ℚ
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  obtain ⟨ρ⟩ := sec8a_multiplicative_action e.toAlgEquiv.toRingEquiv
  let τ := RingEquiv.refl A
  have hex : ∃ φ : TauCeti.FormalGroupHom (FormalGroup.𝔾ₘ (R := A))
      (FormalGroup.𝔾ₘ.map τ.toRingHom), φ.toPowerSeries = (ρ.act ((2 : ℕ) : A)).toPowerSeries := by
    rw [FormalGroup.map_𝔾ₘ]
    exact ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := hex
  have hlin : PowerSeries.coeff 1 φ.toPowerSeries = 2 := by
    rw [hφ, ρ.coeff_one_act, Algebra.algebraMap_self_apply, Nat.cast_ofNat]
  have hseries : φ.toPowerSeries = (1 + PowerSeries.X) ^ 2 - 1 := by
    rw [hφ, ρ.act_natCast, FormalGroup.nsmulSeries_𝔾ₘ]
  have hv2 := sec8a_two_valuation v hv
  have hn : ((2 : A) : Kp v) ≠ 0 := by
    intro h
    rw [h, map_zero] at hv2
    exact WithZero.exp_ne_zero hv2.symm
  let d : RelativeLubinTateDatum v v :=
    { finite := inferInstance
      compat := fun _ ↦ rfl
      unramified := by rw [Algebra.algebraMap_self, Ideal.map_id]
      tau := τ, tau_fix := fun _ ↦ rfl, tau_frob := sec8a_rational_frobenius v
      law := FormalGroup.𝔾ₘ, action := ρ, frobHom := φ
      frob_ord := by rw [adicOrd, hlin, hv2, WithZero.log_exp, neg_neg]
      frob_reduction := by rw [hseries]; exact sec8a_two_reduction v hv
      frob_intertwine := fun a ↦ by
        have hid : τ.toRingHom = RingHom.id A := rfl
        rw [hφ, hid, PowerSeries.map_id, id_eq, ← ρ.act_mul_toPowerSeries,
          ← ρ.act_mul_toPowerSeries, mul_comm]
      xi := Units.mk0 _ hn
      xi_norm := by rw [hlin, Algebra.norm_self]; rfl }
  exact ⟨d, rfl, hseries, by rw [Nat.cast_ofNat]; rfl⟩

/-- Paper: Complete §III.2.6.2. Non-vacuity and non-triviality of `IsLocalNonunit`,
`IsResidueFrobeniusPower` and `IsLocalArtinMap` over K = ℚ_p: a uniformizer π is a nonzero
local nonunit, 1 is not a local nonunit, the identity is not the first power of residue
Frobenius, and there is a local Artin map with rec(π) ≠ 1. -/
theorem localArtin_nontrivial_witness :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (p : ℕ) (π : (Kp v)ˣ)
      (rec : (Kp v)ˣ → (AlgebraicClosure (Kp v) ≃ₐ[Kp v] AlgebraicClosure (Kp v))),
      p.Prime ∧ v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} ∧
      adicOrd v (π : Kp v) = 1 ∧
      IsLocalNonunit v (algebraMap (Kp v) (AlgebraicClosure (Kp v)) (π : Kp v)) ∧
      algebraMap (Kp v) (AlgebraicClosure (Kp v)) (π : Kp v) ≠ 0 ∧
      ¬ IsLocalNonunit v (1 : AlgebraicClosure (Kp v)) ∧
      ¬ IsResidueFrobeniusPower v (1 : AlgebraicClosure (Kp v) ≃ₐ[Kp v] AlgebraicClosure (Kp v)) 1 ∧
      IsLocalArtinMap v rec ∧ rec π ≠ 1 := by
  obtain ⟨v, hv⟩ := sec8a_exists_prime_two
  have hv' : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by rw [hv, Nat.cast_ofNat]
  have h2 : (2 : 𝓞 ℚ) ≠ 0 := fun h ↦ v.ne_bot (by rw [hv', h, Ideal.span_singleton_zero])
  have hval : Valued.v ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) 2 :
      v.adicCompletionIntegers ℚ) : Kp v) = WithZero.exp (-1 : ℤ) := by
    rw [sec8a_valued_int v 2, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v h2, ← hv',
      multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot), Nat.cast_one]
  have hne : ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) 2 :
      v.adicCompletionIntegers ℚ) : Kp v) ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  obtain ⟨rec, hrec⟩ := exists_isLocalArtinMap v (Ω := AlgebraicClosure (Kp v))
  have hord : adicOrd v ((Units.mk0 _ hne : (Kp v)ˣ) : Kp v) = 1 := by
    rw [Units.val_mk0, adicOrd, hval, WithZero.log_exp, neg_neg]
  have hF := sec8a_not_isResidueFrobeniusPower_one_one v (Ω := AlgebraicClosure (Kp v))
  refine ⟨v, 2, Units.mk0 _ hne, rec, Nat.prime_two, hv, hord, ?_, ?_,
    sec8a_not_isLocalNonunit_one v, hF, hrec, ?_⟩
  · refine sec8a_isLocalNonunit_algebraMap v ?_
    rw [Units.val_mk0, hval]
    exact WithZero.exp_lt_one_iff.mpr (by decide)
  · rw [Units.val_mk0]
    exact (map_ne_zero _).mpr hne
  · intro h
    exact hF (h ▸ hrec.1 _ hord)

end RelativeLubinTateWitness

section LubinTate

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]
variable [Algebra (v.adicCompletion F) (w.adicCompletion H)] [Algebra (v.adicCompletion F) Ω]
  [IsScalarTower (v.adicCompletion F) (w.adicCompletion H) Ω]

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m

section ModelComparison

/-- The continuous inclusion realizing the local norm agrees with the given algebra
on the dense global integers, hence on the completed integers and their fraction field. -/
private theorem sec8a_model_norm (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    FiniteDimensional Kv Lw ∧
      Algebra.norm Kv (algebraMap H Lw (c.pi v)) = algebraMap F Kv ξ := by
  obtain ⟨ι, hι, hext, h⟩ := normParameter_localNorm c v w s.liesOver ξ hξ
  have hi : ι = algebraMap Kv Lw := by
    apply IsFractionRing.ringHom_ext (A := Ov)
    intro a
    refine Eq.trans ?_ (hKL a).symm
    have hc := continuous_subtypeVal.comp s.intMap_continuous
    refine congrFun ((v.denseRange_algebraMap_adicCompletionIntegers (K := F)).equalizer
      (hι.comp continuous_subtypeVal) hc ?_) a
    funext x
    simp only [Function.comp_apply, s.intMap_extends]
    exact hext (x : F)
  rwa [hi, toAlgebra_algebraMap] at h

private theorem sec8a_tau_fix (a : Ov) : s.tauInt (s.intMap a) = s.intMap a := by
  apply Subtype.ext
  rw [s.tauInt_coe]
  have hc := continuous_subtypeVal.comp s.intMap_continuous
  refine congrFun ((v.denseRange_algebraMap_adicCompletionIntegers (K := F)).equalizer
    (s.tau_continuous.comp hc) hc ?_) a
  funext x
  simp only [Function.comp_apply, s.intMap_extends]
  exact (s.tau_extends (algebraMap F H (x : F))).trans
    (congrArg (algebraMap H Lw) (AlgEquiv.commutes _ _))

private theorem sec8a_tau_extends (x : 𝓞 H) :
    s.tauInt (algebraMap (𝓞 H) Rw x) = algebraMap (𝓞 H) Rw
      ((RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom x) := by
  apply Subtype.ext
  rw [s.tauInt_coe]
  exact s.tau_extends x

/-- Base change of the prime isogeny has the Frobenius twist as target. -/
private theorem sec8a_model_frob :
    let G := M.law.map (algebraMap (𝓞 H) Rw)
    ∃ φ : TauCeti.FormalGroupHom G (G.map s.tauInt.toRingHom),
      φ.toPowerSeries = (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) Rw) := by
  let f := algebraMap (𝓞 H) Rw
  let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom
  have ht : (M.law.map f).map s.tauInt.toRingHom = (M.law.map σ).map f := by
    apply FormalGroup.ext
    apply MvPowerSeries.ext
    intro d
    simp only [FormalGroup.map_toPowerSeries, MvPowerSeries.coeff_map]
    exact sec8a_tau_extends s _
  dsimp only
  rw [ht]
  exact ⟨(M.idealHom (primeIdeal v)).toFormalGroupHom.map f,
    TauCeti.FormalGroupHom.map_toPowerSeries _ _⟩

/-- Twisted iteration agrees with multiplication of prime ideals in the integral model. -/
private theorem sec8a_model_iterate [Algebra Ov Rw] (d : RelativeLubinTateDatum v w)
    (ht : d.tau = s.tauInt)
    (hf : d.frobHom.toPowerSeries =
      (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) Rw)) :
    d.iterate m = M.divisionSeries s m := by
  let f := algebraMap (𝓞 H) Rw
  let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom
  have twist (A : PowerSeries (𝓞 H)) :
      (A.map f).map s.tauInt.toRingHom = (A.map σ).map f := by
    apply PowerSeries.ext
    intro i
    simp only [PowerSeries.coeff_map]
    exact sec8a_tau_extends s _
  have step (n : ℕ) : d.iterate (n + 1) =
      (M.idealHom (primeIdeal v ^ (n + 1))).toPowerSeries.map f := by
    induction n with
    | zero =>
      rw [d.iterate_succ, d.iterate_zero, PowerSeries.map_X,
        PowerSeries.subst_X d.frobHom.hasSubst, hf, Nat.zero_add, pow_one]
    | succ n ih =>
      rw [d.iterate_succ, ih, hf, ht, twist, pow_succ' _ (n + 1), M.idealHom_mul]
      exact (PowerSeries.map_subst
        (M.idealHom (primeIdeal v)).toFormalGroupHom.hasSubst _).symm
  obtain ⟨n, hn⟩ := m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact step k

/-- The datum records both the descended norm and the original action on global integers. -/
private theorem sec8a_model_datum (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    letI := s.intMap.toAlgebra
    ∃ d : RelativeLubinTateDatum v w,
      d.iterate m = M.divisionSeries s m ∧ (d.xi : Kv) = algebraMap F Kv ξ ∧
      ∀ a : 𝓞 F, (d.action.act (algebraMap (𝓞 F) Ov a)).toPowerSeries =
        (M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw) := by
  let := s.intMap.toAlgebra
  obtain ⟨hfin, hnorm⟩ := sec8a_model_norm s hKL ξ hξ
  obtain ⟨ρ, hρ, hinter⟩ := M.localFormalModule s
  obtain ⟨φ, hφ⟩ := sec8a_model_frob M s
  have hlin : PowerSeries.coeff 1 φ.toPowerSeries = algebraMap (𝓞 H) Rw (c.pi v) := by
    rw [hφ, PowerSeries.coeff_map, M.primeHom_linear]
  have hirr := primeGenerator_uniformizer c s.liesOver
  have hne : algebraMap H Lw (c.pi v) ≠ 0 := fun h ↦ hirr.ne_zero (Subtype.ext h)
  have hξ0 : algebraMap F Kv ξ ≠ 0 := hnorm ▸ Algebra.norm_ne_zero_iff.mpr hne
  have hord : adicOrd w ((PowerSeries.coeff 1 φ.toPowerSeries : Rw) : Lw) = 1 := by
    have hv : Valued.v ((algebraMap (𝓞 H) Rw (c.pi v) : Rw) : Lw) =
        WithZero.exp (-1 : ℤ) := w.valued_algebraMap_eq_exp_neg_one_of_irreducible hirr
    rw [adicOrd, hlin, hv, WithZero.log_exp, neg_neg]
  have hred : φ.toPowerSeries.map (IsLocalRing.residue Rw) = PowerSeries.X ^ v.asIdeal.absNorm := by
    have h1 : M.divisionSeries s 1 =
        (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) Rw) :=
      congrArg (fun I ↦ (M.idealHom I).toPowerSeries.map (algebraMap (𝓞 H) Rw))
        (pow_one (primeIdeal v))
    rw [hφ, ← h1, M.divisionSeries_reduction, PNat.one_coe, pow_one]
  let d : RelativeLubinTateDatum v w :=
    { finite := hfin, compat := hKL, unramified := maximalIdeal_map_intMap s
      tau := s.tauInt, tau_fix := sec8a_tau_fix s, tau_frob := s.residue_pow
      law := M.law.map (algebraMap (𝓞 H) Rw), action := ρ, frobHom := φ
      frob_ord := hord, frob_reduction := hred
      frob_intertwine := fun a ↦ by rw [hφ]; exact hinter a
      xi := Units.mk0 _ hξ0
      xi_norm := by rw [hlin]; exact hnorm.symm }
  exact ⟨d, sec8a_model_iterate M s m d rfl hφ, rfl, hρ⟩

/-- Apply relative reciprocity in the coordinate of the integral model. -/
private theorem sec8a_model_reciprocity [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω)) (hrec : IsLocalArtinMap v rec) :
    FiniteDimensional Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
    IsAbelianGalois Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
    (∀ y ∈ localDivisionField M s m Ω, IsLocalIntegral w y →
      ∃ a : Rw, IsLocalNonunit w (y - algebraMap Lw Ω (a : Lw))) ∧
    (∀ x : Kvˣ, (∀ z ∈ localDivisionField M s m Ω, rec x z = z) ↔
      ∃ (k : ℤ) (h : Ov), (x : Kv) = algebraMap F Kv (ξ : F) ^ k * (h : Kv) ∧
        h - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ)) ∧
    (∀ (b : Ovˣ) (a : 𝓞 F), algebraMap (𝓞 F) Ov a * b - 1 ∈
        IsLocalRing.maximalIdeal Ov ^ (m : ℕ) →
      ∀ P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω,
        (∀ t, Q t = rec (Units.map (algebraMap Ov Kv).toMonoidHom b) (P t)) →
        IsScalarDivisionPoint M s m Ω a P Q) := by
  let := s.intMap.toAlgebra
  obtain ⟨d, hit, hnorm, hact⟩ := sec8a_model_datum M s m hKL ξ hξ
  have h := relativeLubinTate_reciprocity d m Ω rec hrec
  rw [hit, hnorm] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro b a hab P Q hQ
  rw [isScalarDivisionPoint_iff, ← hact]
  exact h.2.2.2.2 b _ hab P Q hQ

/-- The first three conclusions are independent of the choice of Artin lifts. -/
private theorem sec8a_field_properties [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s) :
    FiniteDimensional Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
    IsAbelianGalois Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
    (∀ y ∈ localDivisionField M s m Ω, IsLocalIntegral w y →
      ∃ a : Rw, IsLocalNonunit w (y - algebraMap Lw Ω (a : Lw))) := by
  obtain ⟨ξ, hξ, -⟩ := normParameter_descends c v
  have := (sec8a_model_norm s hKL ξ hξ).1
  have : IsAlgClosure Kv Ω :=
    ⟨IsAlgClosure.isAlgClosed Lw, Algebra.IsAlgebraic.trans Kv Lw Ω⟩
  obtain ⟨rec, hrec⟩ := exists_isLocalArtinMap v (Ω := Ω)
  have h := sec8a_model_reciprocity M s m Ω hKL ξ hξ rec hrec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end ModelComparison

/-- Paper: Complete §III.2.6.1. Relative Lubin–Tate reciprocity: T_m/K is finite abelian.
Project theorem: to be derived from `relativeLubinTate_reciprocity` applied to the relative
Lubin–Tate datum of the integral model at w (the local formal module
`IntegralModel.localFormalModule` and `IntegralModel.primeHom_reduction` of Sec1, with
ξ = ξ_v by `normParameter_localNorm` of Sec2a). -/
theorem localDivisionField_isAbelianGalois [IsAlgClosure Lw Ω]
    (hKL : IsCompatibleCompletion v w s) :
    FiniteDimensional Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
      IsAbelianGalois Kv ((localDivisionField M s m Ω).restrictScalars Kv) := by
  have h := sec8a_field_properties M s m Ω hKL
  exact ⟨h.1, h.2.1⟩

/-- Paper: Complete §III.2.6.1. T_m/L is totally ramified: every element of T_m integral over 𝒪_L
is congruent modulo the maximal ideal to an element of 𝒪_L (the residue extension is
trivial). Project theorem: derived from `relativeLubinTate_reciprocity` as in
`localDivisionField_isAbelianGalois`. -/
theorem localDivisionField_totallyRamified [IsAlgClosure Lw Ω]
    (hKL : IsCompatibleCompletion v w s) (y : Ω) (hy : y ∈ localDivisionField M s m Ω)
    (hint : IsLocalIntegral w y) :
    ∃ a : Rw, IsLocalNonunit w (y - algebraMap Lw Ω (a : Lw)) := by
  exact (sec8a_field_properties M s m Ω hKL).2.2 y hy hint

/-- Paper: Complete §III.2.6.1, (III.2.6.1.3), p. 273. ker(K^× → Gal(T_m/K)) = ξ^ℤ (1 + 𝔭^m 𝒪_K): x ∈ K^× fixes
T_m under local reciprocity exactly when x = ξ^k h with k ∈ ℤ and h ∈ 1 + 𝔭^m 𝒪_K. Project
theorem: derived from `relativeLubinTate_reciprocity` as in
`localDivisionField_isAbelianGalois`. -/
theorem localDivisionField_artin_ker [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω)) (hrec : IsLocalArtinMap v rec) (x : Kvˣ) :
    (∀ z ∈ localDivisionField M s m Ω, rec x z = z) ↔
      ∃ (k : ℤ) (h : Ov), (x : Kv) = algebraMap F Kv (ξ : F) ^ k * (h : Kv) ∧
        h - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ) := by
  exact (sec8a_model_reciprocity M s m Ω hKL ξ hξ rec hrec).2.2.2.1 x

/-- Paper: Complete §III.2.6.1. With the arithmetic Frobenius convention a unit b ∈ 𝒪_K^× acts on the
division points by the scalar b⁻¹ mod 𝔭^m: if a ∈ A has a b ≡ 1 mod 𝔭^m and Q = rec_K(b) ∘ P,
then Q = [a]P (cited as [12, Proposition IX.3]). Project theorem: derived from
`relativeLubinTate_reciprocity` as in `localDivisionField_isAbelianGalois`. -/
theorem localArtin_unit_divisionPoint [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s)
    (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω)) (hrec : IsLocalArtinMap v rec) (b : Ovˣ) (a : 𝓞 F)
    (hab : algebraMap (𝓞 F) Ov a * b - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ))
    (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω)
    (hQ : ∀ t, Q t = rec (Units.map (algebraMap Ov Kv).toMonoidHom b) (P t)) :
    IsScalarDivisionPoint M s m Ω a P Q := by
  obtain ⟨ξ, hξ, -⟩ := normParameter_descends c v
  exact (sec8a_model_reciprocity M s m Ω hKL ξ hξ rec hrec).2.2.2.2 b a hab P Q hQ

end LubinTate

end Masullo.ADIII
