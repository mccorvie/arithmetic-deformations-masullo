module

public import Masullo.AppendixA.SingularComparison.ElementaryDivisors
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Masullo.AppendixA.PeriodComparison.CoefficientMaps_Imports

/-! Complete, Appendix A.

ADI v1, §7.6 "The comparison over the period ring", Part 1a, pp. 100–101 (TeX lines
7488–7561): Definition 7.6.1 (`def:i7-period-ring`, displays (7.6.1)–(7.6.4)), Lemma 7.6.2
(`lem:i7-period-scalars`, display (7.6.5)), and universal derived `(p, ξ)`-completed scalar
extension `PeriodCompletion` / `completedExt`. §7.6.1 (Lemma 7.6.3 and Example 7.6.1) is in
`Sec7h1`; §7.6.2 (Definition 7.6.4 and Lemmas 7.6.5–7.6.7) is in `Sec7h2`–`Sec7h3`; the capstone
(§7.6.2–§7.6.4, including Example 7.6.2 and Theorem 7.6.13) is in `Sec7`.

Displays: (7.6.1) `eq:i7-period-coefficients`, (7.6.2) `eq:i7-period-elements`, (7.6.3)
`eq:i7-period-maps`, (7.6.4) `eq:i7-period-family`, (7.6.5) `eq:i7-period-flat`.

Conventions (whole of §7.6, files `Sec7h`–`Sec7`).
* The valuation ring `𝒪 = valuationRing C`, the root system `ε` (`IsRootSystem`), `μ = [ε] − 1`,
  `ξ = μ / φ⁻¹(μ)`, Fontaine's map `θ = WittVector.fontaineTheta` and `periodBase : Ŝ → A_inf`
  are reused from `ADII/Sec9c`, and `f = periodMapDp : D_p → A_inf` from `Sec7g`.
* Formal schemes `Y = Spf((R ⊗_ℤ 𝒪)^∧_p)` are represented by their `p`-adically completed
  coordinate rings (`periodFormalRing`). Derived `(p, ξ)`-completed scalar extension `M ⊗̂^L_{D_p, α} A`
  is modelled by universal derived `(p, ξ)`-completion `PeriodCompletion` (paralleling `DPCompletion`
  of `Sec6a`) composed with `totalDerivedExtensionScalars α`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise Masullo.ADI.Globalization
  Masullo.ADI.Comparison
open Masullo.ADII.Scholze (valuationRing IsRootSystem mu xi)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)
local notation "φinf(" p "," C ")" => WittVector.frobeniusEquiv p (PreTilt (valuationRing C) p)

/-! ### Definition 7.6.1: the two coefficient maps to the period ring -/

section PeriodDefs

/-- Paper: Complete Definition A.7.6.1, p. 591, display (A.7.6.2). The Teichmüller element `u = [ε]` in
`A_inf = W(𝒪^♭)`. -/
@[expose] def periodU (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)] (ε : tilt(p.val, C)) : Ainf(p.val, C) :=
  WittVector.teichmuller p.val ε

/-- Paper: Complete Definition A.7.6.1, p. 591, display (A.7.6.2). The shifted Teichmüller element
`u_- = [ε^{1/p}] = φ⁻¹([ε])` in `A_inf`. -/
@[expose] def periodUMinus (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) : Ainf(p.val, C) :=
  (φinf(p.val, C)).symm (periodU p C ε)

/-- Paper: Complete Definition A.7.6.1, p. 591, display (A.7.6.2). The element `μ_- = u_- − 1 = φ⁻¹(μ)`. -/
@[expose] def periodMuMinus (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) : Ainf(p.val, C) :=
  periodUMinus p C ε - 1

/-- Paper: Complete Definition A.7.6.1, p. 591, display (A.7.6.2). The Frobenius-shifted generator
`ξ̃ = φ(ξ) = ∑_{j=0}^{p-1} uʲ` in `A_inf`. -/
@[expose] def periodXiTilde (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) : Ainf(p.val, C) :=
  φinf(p.val, C) (xi p.val C ε hε)

/-- Paper: Complete Definition A.7.6.1, p. 591, display (ADI 7.6.3). The first coefficient map
`f_- : D_p → A_inf`, `q ↦ u_- = [ε^{1/p}]`, obtained as `φ⁻¹ ∘ f`. -/
@[expose] def periodMapDpMinus (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) : Dp[p] →+* Ainf(p.val, C) :=
  (φinf(p.val, C)).symm.toRingHom.comp (periodMapDp p C ε hε)

/-- Paper: Complete Definition A.7.6.1, p. 591, display (ADI 7.6.3). Fontaine's map `θ : A_inf → 𝒪`. -/
@[expose] def periodTheta (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    Ainf(p.val, C) →+* valuationRing C :=
  WittVector.fontaineTheta (valuationRing C) p.val

/-- Paper: Complete Definition A.7.6.1, p. 591, display (ADI 7.6.3). The Frobenius-shifted Fontaine map
`θ̃ = θ ∘ φ⁻¹ : A_inf → 𝒪`. -/
@[expose] def periodThetaTilde (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    Ainf(p.val, C) →+* valuationRing C :=
  (periodTheta p C).comp (φinf(p.val, C)).symm.toRingHom

/-- Paper: Complete Definition A.7.6.1, p. 591, display (A.7.6.4). The `p`-adically completed coordinate ring
`(R ⊗_ℤ 𝒪)^∧_p` of the formal scheme `Y = Spf((R ⊗_ℤ 𝒪)^∧_p)`. -/
def periodFormalRing (p : Nat.Primes) (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] (R : Type) [CommRing R] : Type :=
  AdicCompletion (Ideal.span {((p.val : ℕ) : valuationRing C ⊗[ℤ] R)}) (valuationRing C ⊗[ℤ] R)

/-- Commutative ring structure on `(R ⊗_ℤ 𝒪)^∧_p`. -/
instance instCommRingPeriodFormalRingSec7h (p : Nat.Primes) (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] (R : Type) [CommRing R] : CommRing (periodFormalRing p C R) :=
  inferInstanceAs (CommRing
    (AdicCompletion (Ideal.span {((p.val : ℕ) : valuationRing C ⊗[ℤ] R)}) (valuationRing C ⊗[ℤ] R)))

/-- Paper: Complete Definition A.7.6.1, p. 591, display (A.7.6.4). The base map `𝒪 → (R ⊗_ℤ 𝒪)^∧_p`. -/
def periodFormalRingBaseMap (p : Nat.Primes) (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] (R : Type) [CommRing R] :
    valuationRing C →+* periodFormalRing p C R :=
  (algebraMap (valuationRing C ⊗[ℤ] R)
      (AdicCompletion (Ideal.span {((p.val : ℕ) : valuationRing C ⊗[ℤ] R)})
        (valuationRing C ⊗[ℤ] R))).comp
    Algebra.TensorProduct.includeLeftRingHom

/-- Paper: Complete Definition A.7.6.1, p. 591, display (A.7.6.4). The canonical map `R → (R ⊗_ℤ 𝒪)^∧_p`. -/
def periodFormalRingOfR (p : Nat.Primes) (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] (R : Type) [CommRing R] :
    R →+* periodFormalRing p C R :=
  (algebraMap (valuationRing C ⊗[ℤ] R)
      (AdicCompletion (Ideal.span {((p.val : ℕ) : valuationRing C ⊗[ℤ] R)})
        (valuationRing C ⊗[ℤ] R))).comp
    Algebra.TensorProduct.includeRight.toRingHom

/-- Paper: Complete Definition A.7.6.1, p. 591, display (A.7.6.4). The `p`-completed complex
`K_p = C_q(X_R)^{∧,L}_p` in `D(D_p)` for a smooth `ℤ`-algebra `R` and model `M` of `𝒦_{X_R}`. -/
@[expose] def periodCompletedComplex (p : Nat.Primes) (Lp : DPCompletion p) {R : CommRingCat.{0}}
    (M : GlobalModel (constMap R)) : DerivedCategory (ModuleCat.{0} Dp[p]) :=
  Lp.F.obj (DerivedCategory.Q.obj (Cq M))

end PeriodDefs

/-! ### Lemma 7.6.2: residues, topologies and finite scalar extensions -/

section Sec7hTopologiesHelpers

private theorem sec7h_span_pair_pow_le {R : Type*} [CommRing R] (J : Ideal R) (x y : R) (n : ℕ)
    (hx : x ∈ J) (hy : y ^ n ∈ J) : Ideal.span {x, y} ^ n ≤ J := by
  rw [← Ideal.mk_ker (I := J), ← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, Ideal.map_span,
    Set.image_pair, (Ideal.Quotient.eq_zero_iff_mem (I := J)).2 hx, Ideal.span_insert_zero,
    Ideal.span_singleton_pow, ← map_pow, (Ideal.Quotient.eq_zero_iff_mem (I := J)).2 hy,
    Ideal.span_singleton_eq_bot]

private theorem sec7h_frob_sub_pow_mem_span_p (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (x : Ainf(p.val, C)) :
    φinf(p.val, C) x - x ^ p.val ∈ Ideal.span {((p.val : ℕ) : Ainf(p.val, C))} := by
  set z : Ainf(p.val, C) := φinf(p.val, C) x - x ^ p.val
  have hz0 : z.coeff 0 = 0 := by
    have h1 : (φinf(p.val, C) x).coeff 0 = x.coeff 0 ^ p.val := by
      rw [WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
        WittVector.map_coeff, frobenius_def]
    have h2 : (x ^ p.val).coeff 0 = x.coeff 0 ^ p.val := by
      change WittVector.constantCoeff (x ^ p.val) = (WittVector.constantCoeff x) ^ p.val
      exact map_pow WittVector.constantCoeff x p.val
    change WittVector.constantCoeff (φinf(p.val, C) x - x ^ p.val) = 0
    rw [map_sub]
    change (φinf(p.val, C) x).coeff 0 - (x ^ p.val).coeff 0 = 0
    rw [h1, h2, sub_self]
  let y : Ainf(p.val, C) := WittVector.mk p.val (fun n ↦ z.coeff (n + 1))
  have hy : WittVector.verschiebung y = z := by
    ext n
    cases n with
    | zero => rw [WittVector.verschiebung_coeff_zero, hz0]
    | succ n => rw [WittVector.verschiebung_coeff_succ]
  let w : Ainf(p.val, C) := (φinf(p.val, C)).symm y
  have hw : WittVector.frobenius w = y := by
    rw [← WittVector.frobeniusEquiv_apply]
    exact (φinf(p.val, C)).apply_symm_apply y
  have hzp : z = w * ((p.val : ℕ) : Ainf(p.val, C)) := by
    rw [← hy, ← hw, WittVector.verschiebung_frobenius]
  rw [Ideal.mem_span_singleton]
  exact ⟨w, hzp.trans (mul_comm w _)⟩

end Sec7hTopologiesHelpers

section PeriodMapPolynomial

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

private theorem rel343_08_periodMapDp_polynomial (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (s : S) :
    periodMapDp p C ε hε (algebraMap S Dp[p] s) =
      Masullo.ADII.Scholze.periodBase p.val C ε hε (algebraMap S Sh s) := by
  have hmap : shToDp p (algebraMap S Sh s) = algebraMap S Dp[p] s := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [shToDp_def, AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.factor_mk]
  rw [← hmap]
  exact RingHom.congr_fun (periodMapDp_spec p C ε hε).1 _

end PeriodMapPolynomial

section PeriodMapParameter

private theorem rel343_08_periodMapDp_h (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    periodMapDp p C ε hε (algebraMap S Dp[p] h) = mu p.val C ε := by
  exact (rel343_08_periodMapDp_polynomial p C ε hε h).trans
    (Masullo.ADII.Scholze.periodBase_h p.val C ε hε)

end PeriodMapParameter

section PeriodScalars

/-- Paper: Complete Lemma A.7.6.2, p. 591, `lem:i7-period-scalars`, TeX 7525–7558. The identities
`f = φ f_-`, `f_-(d) = ξ`, `f(d) = ξ̃`, the residue identifications `θ̃ : A/(ξ̃) ≃ 𝒪` and
`θ̃ ∘ φ = θ`, and the equality `θ ∘ f_- = θ̃ ∘ f : D_p → 𝒪` (showing both coefficient maps give
the same base change `Y = Spf((R ⊗_ℤ 𝒪)^∧_p)` of `𝔛_p^{(1)}`). -/
theorem period_scalars (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    periodMapDp p C ε hε = (φinf(p.val, C)).toRingHom.comp (periodMapDpMinus p C ε hε) ∧
    periodMapDpMinus p C ε hε (algebraMap S Dp[p] (qInt p.val)) = xi p.val C ε hε ∧
    periodMapDp p C ε hε (algebraMap S Dp[p] (qInt p.val)) = periodXiTilde p C ε hε ∧
    Function.Surjective (periodThetaTilde p C) ∧
    RingHom.ker (periodThetaTilde p C) = Ideal.span {periodXiTilde p C ε hε} ∧
    (periodThetaTilde p C).comp (φinf(p.val, C)).toRingHom = periodTheta p C ∧
    (periodTheta p C).comp (periodMapDpMinus p C ε hε) =
      (periodThetaTilde p C).comp (periodMapDp p C ε hε) := by
  have hd : periodMapDp p C ε hε (algebraMap S Dp[p] (qInt p.val)) =
      periodXiTilde p C ε hε := by
    rw [rel343_08_periodMapDp_polynomial, periodXiTilde]
    exact Masullo.ADII.Scholze.periodBase_qInt p.val C ε hε
  have hθ : Function.Surjective (periodTheta p C) ∧
      RingHom.ker (periodTheta p C) = Ideal.span {xi p.val C ε hε} :=
    Masullo.ADII.Scholze.fontaineTheta_ker p.val C ε hε
  refine ⟨?_, ?_, hd, hθ.1.comp (φinf(p.val, C)).symm.surjective, ?_, ?_, ?_⟩
  · apply RingHom.ext
    intro x
    exact ((φinf(p.val, C)).apply_symm_apply (periodMapDp p C ε hε x)).symm
  · rw [periodMapDpMinus, RingHom.comp_apply, hd, periodXiTilde]
    exact (φinf(p.val, C)).symm_apply_apply _
  · have hker : RingHom.ker (periodThetaTilde p C) =
        (RingHom.ker (periodTheta p C)).comap (φinf(p.val, C)).symm.toRingHom := rfl
    rw [hker, hθ.2]
    refine (Ideal.comap_symm (φinf(p.val, C))).trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  · apply RingHom.ext
    intro x
    exact congrArg (periodTheta p C) ((φinf(p.val, C)).symm_apply_apply x)
  · rw [periodThetaTilde, periodMapDpMinus, RingHom.comp_assoc]

/-- Paper: Complete Lemma A.7.6.2, p. 591 ("The ideals `(p, μ), (p, ξ), (p, ξ̃)` induce the same topology on
`A`"). The three ideals are mutually cofinal under powers. -/
theorem period_topologies_agree (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε} ≤
      Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε} ∧
    Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε} ^ p.val ≤
      Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε} ∧
    Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), periodXiTilde p C ε hε} ≤
      Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε} ∧
    Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε} ^ p.val ≤
      Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), periodXiTilde p C ε hε} := by
  have hμ := Masullo.ADII.Scholze.topologies_agree p.val C ε hε
  have hdiff : periodXiTilde p C ε hε - xi p.val C ε hε ^ p.val ∈
      Ideal.span {((p.val : ℕ) : Ainf(p.val, C))} := by
    rw [periodXiTilde]
    exact sec7h_frob_sub_pow_mem_span_p p C (xi p.val C ε hε)
  refine ⟨hμ.1, hμ.2, ?_, ?_⟩
  · rw [Ideal.span_le, Set.pair_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    have hp_mem : periodXiTilde p C ε hε - xi p.val C ε hε ^ p.val ∈
        Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε} :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff
    have hpow_mem : xi p.val C ε hε ^ p.val ∈
        Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε} :=
      Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _ p.property.pos
    exact (Submodule.sub_mem_iff_left _ hpow_mem).mp hp_mem
  · have hp_mem : ((p.val : ℕ) : Ainf(p.val, C)) ∈
        Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), periodXiTilde p C ε hε} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hdiff_mem : periodXiTilde p C ε hε - xi p.val C ε hε ^ p.val ∈
        Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), periodXiTilde p C ε hε} :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff
    have hξt_mem : periodXiTilde p C ε hε ∈
        Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), periodXiTilde p C ε hε} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    exact sec7h_span_pair_pow_le _ _ _ p.val hp_mem
      ((Submodule.sub_mem_iff_right _ hξt_mem).mp hdiff_mem)

section PeriodMapIdeals

private theorem rel343_08_periodMapDp_map_ideals (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (a b : ℕ) :
    (Ideal.span {((p.val : ℕ) : Dp[p]) ^ a, (algebraMap S Dp[p] h) ^ b}).map
        (periodMapDp p C ε hε) =
      Ideal.span {((p.val : ℕ) : Ainf(p.val, C)) ^ a, (mu p.val C ε) ^ b} ∧
    (Ideal.span {((p.val : ℕ) : Dp[p]) ^ a, (algebraMap S Dp[p] (qInt p.val)) ^ b}).map
        (periodMapDp p C ε hε) =
      Ideal.span {((p.val : ℕ) : Ainf(p.val, C)) ^ a, (periodXiTilde p C ε hε) ^ b} := by
  constructor
  · rw [Ideal.map_span, Set.image_pair, map_pow, map_pow, map_natCast, rel343_08_periodMapDp_h]
  · rw [Ideal.map_span, Set.image_pair, map_pow, map_pow, map_natCast, (period_scalars p C ε hε).2.2.1]

end PeriodMapIdeals

/-- Paper: Complete Lemma A.7.6.2, p. 591, display (ADI 7.6.5). Compatibility of `f : D_p → A_inf` with the
finite-precision ideals `(pᵃ, hᵇ) ↦ (pᵃ, μᵇ)` and `(pᵃ, dᵇ) ↦ (pᵃ, ξ̃ᵇ)`. -/
theorem periodMapDp_ideal_le (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (a b : ℕ) :
    Ideal.span {((p.val : ℕ) : Dp[p]) ^ a, (algebraMap S Dp[p] h) ^ b} ≤
      (Ideal.span {((p.val : ℕ) : Ainf(p.val, C)) ^ a, (mu p.val C ε) ^ b}).comap
        (periodMapDp p C ε hε) ∧
    Ideal.span {((p.val : ℕ) : Dp[p]) ^ a, (algebraMap S Dp[p] (qInt p.val)) ^ b} ≤
      (Ideal.span {((p.val : ℕ) : Ainf(p.val, C)) ^ a, (periodXiTilde p C ε hε) ^ b}).comap
        (periodMapDp p C ε hε) := by
  obtain ⟨hh, hd⟩ := rel343_08_periodMapDp_map_ideals p C ε hε a b
  exact ⟨Ideal.map_le_iff_le_comap.mp hh.le, Ideal.map_le_iff_le_comap.mp hd.le⟩

section PeriodMapFlatness

private theorem rel343_08_periodMapDp_flat (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    (periodMapDp p C ε hε).Flat := by
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  let f := periodMapDp p C ε hε
  have heh : e (algebraMap S Dp[p] h) = PowerSeries.X := (he h).trans (toAp_h p)
  have hX : (f.comp e.symm.toRingHom) PowerSeries.X = mu p.val C ε := by
    rw [← heh, RingHom.comp_apply]
    exact (congrArg f (e.symm_apply_apply (algebraMap S Dp[p] h))).trans
      (rel343_08_periodMapDp_h p C ε hε)
  have heq := Masullo.ADII.Scholze.periodBaseDp_unique p.val C ε hε (f.comp e.symm.toRingHom) hX
  apply (RingHom.Flat.comp_iff_of_bijective_right
    (f := f) (g := e.symm.toRingHom) e.symm.bijective).mp
  rw [heq]
  exact Masullo.ADII.Scholze.periodBaseDp_flat p.val C ε hε

private theorem rel343_08_flat_quotient_of_map_eq {R T : Type*} [CommRing R] [CommRing T]
    {f : R →+* T} (hf : f.Flat) {I : Ideal R} {J : Ideal T} (hJ : I.map f = J)
    (hIJ : I ≤ J.comap f) : (Ideal.quotientMap J f hIJ).Flat := by
  subst J
  exact RingHom.flat_quotientMap f hf I

end PeriodMapFlatness

/-- Paper: Complete Lemma A.7.6.2, p. 591, display (ADI 7.6.5) (`eq:i7-period-flat`), TeX 7526–7558. At every
precision `(a, b)`, both finite-level scalar extensions
`D_p/(pᵃ, hᵇ) → A/(pᵃ, μᵇ)` and `D_p/(pᵃ, dᵇ) → A/(pᵃ, ξ̃ᵇ)` are flat. -/
theorem period_finite_flat (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (a b : ℕ) :
    (let f₁ := Ideal.quotientMap _ (periodMapDp p C ε hε) (periodMapDp_ideal_le p C ε hε a b).1
     letI := f₁.toAlgebra
     Module.Flat
       (Dp[p] ⧸ Ideal.span {((p.val : ℕ) : Dp[p]) ^ a, (algebraMap S Dp[p] h) ^ b})
       (Ainf(p.val, C) ⧸ Ideal.span {((p.val : ℕ) : Ainf(p.val, C)) ^ a, (mu p.val C ε) ^ b})) ∧
    (let f₂ := Ideal.quotientMap _ (periodMapDp p C ε hε) (periodMapDp_ideal_le p C ε hε a b).2
     letI := f₂.toAlgebra
     Module.Flat
       (Dp[p] ⧸ Ideal.span {((p.val : ℕ) : Dp[p]) ^ a, (algebraMap S Dp[p] (qInt p.val)) ^ b})
       (Ainf(p.val, C) ⧸
         Ideal.span {((p.val : ℕ) : Ainf(p.val, C)) ^ a, (periodXiTilde p C ε hε) ^ b})) := by
  have hf := rel343_08_periodMapDp_flat p C ε hε
  obtain ⟨hh, hd⟩ := rel343_08_periodMapDp_map_ideals p C ε hε a b
  obtain ⟨h₁, h₂⟩ := periodMapDp_ideal_le p C ε hε a b
  exact ⟨rel343_08_flat_quotient_of_map_eq hf hh h₁, rel343_08_flat_quotient_of_map_eq hf hd h₂⟩

end PeriodScalars

/-! ### Derived `(p, ξ)`-completed scalar extension -/

section Sec7hCompletionHelpers

private theorem sec7h_isIso_smul_restrictScalars {A : Type} [CommRing A] (f : A)
    (E : DerivedCategory (ModuleCat.{0} (Localization.Away f))) :
    IsIso (f • 𝟙 ((ModuleCat.restrictScalars.{0}
      (algebraMap A (Localization.Away f))).mapDerivedCategory.obj E)) := by
  let Af := Localization.Away f
  let R := ModuleCat.restrictScalars.{0} (algebraMap A Af)
  let K : CochainComplex (ModuleCat.{0} Af) ℤ := DerivedCategory.Q.objPreimage E
  let eE : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let eW : DerivedCategory.Q.obj ((R.mapHomologicalComplex (.up ℤ)).obj K) ≅
      R.mapDerivedCategory.obj E :=
    (R.mapDerivedCategoryFactors.symm.app K) ≪≫ R.mapDerivedCategory.mapIso eE
  have hu : IsUnit (algebraMap A Af f) := IsLocalization.Away.algebraMap_isUnit f
  obtain ⟨u, hu_eq⟩ := hu
  have hK : IsIso ((algebraMap A Af f) • 𝟙 K) := by
    refine ⟨⟨((u⁻¹ : Afˣ) : Af) • 𝟙 K, ?_, ?_⟩⟩
    · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← hu_eq,
        Units.mul_inv, one_smul]
    · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← hu_eq,
        Units.inv_mul, one_smul]
  have hRK : (R.mapHomologicalComplex (.up ℤ)).map ((algebraMap A Af f) • 𝟙 K) =
      f • 𝟙 ((R.mapHomologicalComplex (.up ℤ)).obj K) := by
    ext n x
    exact (ModuleCat.restrictScalars.smul_def (algebraMap A Af) f x).symm
  have hQ : IsIso (f • 𝟙 (DerivedCategory.Q.obj ((R.mapHomologicalComplex (.up ℤ)).obj K))) := by
    have : IsIso (DerivedCategory.Q.map
        ((R.mapHomologicalComplex (.up ℤ)).map ((algebraMap A Af f) • 𝟙 K))) := inferInstance
    rw [hRK, Functor.map_smul, CategoryTheory.Functor.map_id] at this
    exact this
  have hconj : f • 𝟙 (R.mapDerivedCategory.obj E) =
      eW.inv ≫ (f • 𝟙 (DerivedCategory.Q.obj ((R.mapHomologicalComplex (.up ℤ)).obj K))) ≫
        eW.hom := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  rw [hconj]
  infer_instance

private theorem sec7h_isDerivedCompleteAt_iff {A : Type} [CommRing A] (f : A)
    (Z : DerivedCategory (ModuleCat.{0} A)) :
    letI : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} A)) :=
      Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
    IsDerivedCompleteAt Z f ↔
      ∀ W : DerivedCategory (ModuleCat.{0} A), IsIso (f • 𝟙 W) → Subsingleton (W ⟶ Z) := by
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} A)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  constructor
  · intro hZ W hW
    refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
    exact DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hZ
      ⟨fun _ _ e ↦ (cancel_epi (f • 𝟙 W)).mp e,
       fun g ↦ ⟨inv (f • 𝟙 W) ≫ g, IsIso.hom_inv_id_assoc (f • 𝟙 W) g⟩⟩ φ
  · intro hZ
    have htfae := (DerivedHomAway.tfae_ext_localization_vanishing A f Z).2.2
    have h1 : ∀ E : DerivedCategory (ModuleCat.{0} (Localization.Away f)),
        Subsingleton (((ModuleCat.restrictScalars.{0}
          (algebraMap A (Localization.Away f))).mapDerivedCategory.obj E) ⟶ Z) :=
      fun E ↦ hZ _ (sec7h_isIso_smul_restrictScalars f E)
    have h6 : IsIso (Pi.lift fun n : ℕ ↦
        Pi.π (fun _ : ℕ ↦ Z) n - f • Pi.π (fun _ : ℕ ↦ Z) (n + 1)) :=
      (htfae.out 2 7).mp h1
    have heq : oneSubSmulShift Z f =
        Pi.lift fun n : ℕ ↦ Pi.π (fun _ : ℕ ↦ Z) n - f • Pi.π (fun _ : ℕ ↦ Z) (n + 1) := by
      apply Pi.hom_ext
      intro n
      rw [oneSubSmulShift_π, Pi.lift_comp_π]
    rw [isDerivedCompleteAt_iff_isIso, heq]
    exact h6

private theorem sec7h_isDerivedComplete_pair_iff {A : Type} [CommRing A] (a b : A)
    (Z : DerivedCategory (ModuleCat.{0} A)) :
    letI : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} A)) :=
      Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
    IsDerivedComplete (Ideal.span {a, b}) Z ↔
      (∀ W : DerivedCategory (ModuleCat.{0} A), IsIso (a • 𝟙 W) → Subsingleton (W ⟶ Z)) ∧
      (∀ W : DerivedCategory (ModuleCat.{0} A), IsIso (b • 𝟙 W) → Subsingleton (W ⟶ Z)) := by
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} A)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  obtain ⟨I, _, hI⟩ := exists_isRadical_ideal_isDerivedCompleteAt A Z
  have hle : IsDerivedComplete (Ideal.span {a, b}) Z ↔ Ideal.span {a, b} ≤ I := by
    simp only [IsDerivedComplete, le_iff_mem_imp_mem, hI]
  rw [hle, Ideal.span_le, Set.pair_subset_iff, SetLike.mem_coe, SetLike.mem_coe,
    hI a, hI b, sec7h_isDerivedCompleteAt_iff a Z, sec7h_isDerivedCompleteAt_iff b Z]

end Sec7hCompletionHelpers

section PeriodCompletion

/-- Paper: Complete §A.7.6. An object `Z` of `D(A_inf)` is derived `(p, ξ)`-complete when it receives
no nonzero map from any complex on which `p` or `ξ` acts invertibly. -/
@[expose] def PeriodComplete (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    (Z : DerivedCategory (ModuleCat.{0} (Ainf(p.val, C)))) : Prop :=
  (∀ W : DerivedCategory (ModuleCat.{0} (Ainf(p.val, C))),
    IsIso (((p.val : ℕ) : Ainf(p.val, C)) • 𝟙 W) → Subsingleton (W ⟶ Z)) ∧
  (∀ W : DerivedCategory (ModuleCat.{0} (Ainf(p.val, C))),
    IsIso ((xi p.val C ε hε) • 𝟙 W) → Subsingleton (W ⟶ Z))

/-- Paper: Complete §A.7.6. `u : X → Z` exhibits `Z` as the derived `(p, ξ)`-completion of `X` in
`D(A_inf)`. -/
@[expose] def PeriodUniversal (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    (X Z : DerivedCategory (ModuleCat.{0} (Ainf(p.val, C)))) (u : X ⟶ Z) : Prop :=
  PeriodComplete p C ε hε Z ∧
    ∀ W, PeriodComplete p C ε hε W → Function.Bijective (fun v : Z ⟶ W ↦ u ≫ v)

/-- Paper: Complete §A.7.6. The universal derived `(p, ξ)`-completion functor on `D(A_inf)`
(paralleling `DPCompletion` of `Sec6a`). -/
structure PeriodCompletion (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) where
  /-- The derived `(p, ξ)`-completion endofunctor of `D(A_inf)`. -/
  F : DerivedCategory (ModuleCat.{0} (Ainf(p.val, C))) ⥤
      DerivedCategory (ModuleCat.{0} (Ainf(p.val, C)))
  /-- The universal completion unit. -/
  u : 𝟭 _ ⟶ F
  /-- Universality of `u` for derived `(p, ξ)`-complete objects. -/
  spec : ∀ X, PeriodUniversal p C ε hε X (F.obj X) (u.app X)

/-- Paper: Complete §A.7.6. The universal derived `(p, ξ)`-completion exists on `D(A_inf)`. -/
theorem exists_periodCompletion (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    Nonempty (PeriodCompletion p C ε hε) := by
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} (Ainf(p.val, C)))) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  let gens : Fin 2 → Ainf(p.val, C) := ![((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε]
  have hrange : Set.range gens = {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      gens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
  have hRefl := DerivedCompletion.derivedCompletion_isReflection (Ainf(p.val, C)) gens
  rw [hrange] at hRefl
  refine ⟨⟨DerivedCompletion.derivedCompletionFunctor (Ainf(p.val, C)) gens,
    DerivedCompletion.derivedCompletionUnit (Ainf(p.val, C)) gens, fun X ↦ ?_⟩⟩
  refine ⟨(sec7h_isDerivedComplete_pair_iff _ _ _).mp (hRefl.1 X), fun W hW ↦ ?_⟩
  exact hRefl.2 X W ((sec7h_isDerivedComplete_pair_iff _ _ _).mpr hW)

/-- Paper: Complete Lemma A.7.6.2, p. 591. Because `(p, μ)`, `(p, ξ)` and `(p, ξ̃)` define the same topology,
derived `(p, ξ)`-completeness is equivalent to derived `(p, μ)`-completeness and to derived
`(p, ξ̃)`-completeness. -/
theorem periodComplete_iff_ideals (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    (Z : DerivedCategory (ModuleCat.{0} (Ainf(p.val, C)))) :
    (PeriodComplete p C ε hε Z ↔
      (∀ W, IsIso (((p.val : ℕ) : Ainf(p.val, C)) • 𝟙 W) → Subsingleton (W ⟶ Z)) ∧
      (∀ W, IsIso ((mu p.val C ε) • 𝟙 W) → Subsingleton (W ⟶ Z))) ∧
    (PeriodComplete p C ε hε Z ↔
      (∀ W, IsIso (((p.val : ℕ) : Ainf(p.val, C)) • 𝟙 W) → Subsingleton (W ⟶ Z)) ∧
      (∀ W, IsIso ((periodXiTilde p C ε hε) • 𝟙 W) → Subsingleton (W ⟶ Z))) := by
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} (Ainf(p.val, C)))) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  obtain ⟨I, hIrad, hI⟩ := exists_isRadical_ideal_isDerivedCompleteAt (Ainf(p.val, C)) Z
  have hpair : ∀ a b : Ainf(p.val, C),
      ((∀ W : DerivedCategory (ModuleCat.{0} (Ainf(p.val, C))),
          IsIso (a • 𝟙 W) → Subsingleton (W ⟶ Z)) ∧
        (∀ W : DerivedCategory (ModuleCat.{0} (Ainf(p.val, C))),
          IsIso (b • 𝟙 W) → Subsingleton (W ⟶ Z))) ↔
      Ideal.span {a, b} ≤ I := fun a b ↦ by
    rw [← sec7h_isDerivedComplete_pair_iff a b Z]
    simp only [IsDerivedComplete, le_iff_mem_imp_mem, hI]
  have htop := period_topologies_agree p C ε hε
  have hle_of_pow : ∀ J K : Ideal (Ainf(p.val, C)), J ^ p.val ≤ K → K ≤ I → J ≤ I := by
    intro J K hJK hKI x hx
    exact hIrad ⟨p.val, hKI (hJK (Ideal.pow_mem_pow hx p.val))⟩
  rw [PeriodComplete, hpair, hpair, hpair]
  exact ⟨⟨fun h ↦ htop.1.trans h, hle_of_pow _ _ htop.2.1⟩,
    ⟨fun h ↦ htop.2.2.1.trans h, hle_of_pow _ _ htop.2.2.2⟩⟩

/-- Paper: Complete §A.7.6. Derived `(p, ξ)`-completed scalar extension
`M ↦ M ⊗̂^L_{D_p, α} A_inf` along a coefficient map `α : D_p → A_inf`. -/
@[expose] def completedExt (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    {ε : tilt(p.val, C)} {hε : IsRootSystem p.val C ε}
    (LA : PeriodCompletion p C ε hε) (α : Dp[p] →+* Ainf(p.val, C)) :
    DerivedCategory (ModuleCat.{0} Dp[p]) ⥤ DerivedCategory (ModuleCat.{0} (Ainf(p.val, C))) :=
  (totalDerivedExtensionScalars.{0, 0, 0} α).functor ⋙ LA.F

end PeriodCompletion

end Masullo.ADI.Scholze
