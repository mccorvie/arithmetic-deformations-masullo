module

public import Masullo.AppendixA.SingularComparison.EllipticCurve
public import Masullo.PartI.Chapter3.Periods.PeriodRing
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Pullbacks
import Masullo.AppendixA.SingularComparison.ElementaryDivisors_Imports

/-! Complete, Appendix A.

ADI v1, §7.5.1 "The support of torsion away from `q = 1`", Part 2a, pp. 98–99 (TeX lines
7284–7430): coefficient homomorphisms `D → D_p`, `L → D_p[1/h]`, `D_p → A_inf`, `D_p[1/h] → A_inf[1/μ]`,
Lemma 7.5.7 (`lem:i7-linear-frobenius`, display (7.5.7)), Lemma 7.5.8 (`lem:i7-local-support`),
Lemma 7.5.9 (`lem:i7-pid`) and Proposition 7.5.10 (`prop:scholze-integral-support`). Example 7.5.1,
Lemma 7.5.11 (`betti_scalar_descent`) and the joint non-vacuity witness are in `Sec7g2`.

Displays: (7.5.7) `eq:i7-linear-frobenius`.

Conventions.
* Coefficient rings `B = ℤ[1/N]`, `D = B⟦h⟧`, `L = D[1/h]` are as in `Sec7f`; `D_p = ℤ_p⟦h⟧` is
  `Dp[p]` of `Sec6a`, `d_p = [p]_q`, and `A_inf = W(𝒪^♭)`, `μ = [ε] − 1`, `ξ`, `periodBase` are
  reused from `ADII/Sec9c`.
* In Lemma 7.5.7, `RealizesFr` exposes the witnesses of `Sec7c2.FrobeniusPart` (including
  `OnChartP` against `framedFrobenius`), and `GlobalFromCharts` ties the global semilinear
  endomorphism on `K ≃ C ⊗^L_D D_p` to the affine Frobenius diagram over the affine étale basis
  `chartRings` via a homotopy limit cone before testing invertibility of its linearization after
  inverting `d`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.Globalization Masullo.ADI.Comparison Masullo.ADI.Primewise
open Masullo.ADII.Scholze (ZFrame relDeRhamCoh valuationRing IsRootSystem mu xi periodBase
  framedFrobenius)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone)
open Masullo.ADII.Affine (smoothRings)
open Masullo.ADII.Descent (chartRings smoothSchemes)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "DpH[" p "]" => Localization.Away (algebraMap S (AdicCompletion (phIdeal p S) S) h)
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away ((N : ℕ+) : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away ((N : ℕ+) : ℤ))
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "oneI" => FintypeCat.of (Fin 1)

/-! ### Local and period-ring coefficient homomorphisms -/

section Ed341CoeffMapHelpers

private theorem ed341_shToBettiD_h (N : ℕ+) :
    shToBettiD N (algebraMap S Sh h) = (PowerSeries.X : D(N)) := by
  have hh : algebraMap S Sh h = algebraMap S Sh Polynomial.X - 1 := by
    rw [← map_one (algebraMap S Sh), ← map_sub]
    rfl
  rw [hh, map_sub, map_one, (shToBettiD_spec N).1, add_sub_cancel_left]

private theorem ed341_shToDp_h (p : Nat.Primes) :
    shToDp p (algebraMap S Sh h) = algebraMap S Dp[p] h := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [shToDp_def, AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.factor_mk]

private theorem ed341_powerSeries_ext {R T : Type*} [CommRing R] [CommRing T]
    (f g : PowerSeries R →+* PowerSeries T) (hf : f PowerSeries.X = PowerSeries.X)
    (hg : g PowerSeries.X = PowerSeries.X) (hC : f.comp PowerSeries.C = g.comp PowerSeries.C) :
    f = g := by
  have hcoeC : Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.C : R →+* Polynomial R) =
      PowerSeries.C := RingHom.ext fun r ↦ Polynomial.coe_C r
  have hpoly : f.comp Polynomial.coeToPowerSeries.ringHom =
      g.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext'
    · simpa only [RingHom.comp_assoc, hcoeC] using hC
    · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, hf, hg]
  refine RingHom.ext fun a ↦ PowerSeries.ext fun k ↦ ?_
  let n := k + 1
  have ht := RingHom.congr_fun hpoly (PowerSeries.trunc n a)
  simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] at ht
  have hfa := congrArg f (PowerSeries.eq_X_pow_mul_shift_add_trunc n a)
  have hga := congrArg g (PowerSeries.eq_X_pow_mul_shift_add_trunc n a)
  rw [map_add, map_mul, map_pow, hf] at hfa
  rw [map_add, map_mul, map_pow, hg] at hga
  have hd : (PowerSeries.X : PowerSeries T) ^ n ∣ f a - g a := by
    rw [hfa, hga, ht, add_sub_add_right_eq_sub, ← mul_sub]
    exact dvd_mul_right _ _
  rw [← sub_eq_zero, ← map_sub]
  exact PowerSeries.X_pow_dvd_iff.mp hd k (Nat.lt_succ_self k)

private theorem ed341_taylor_ext {T : Type*} [CommRing T]
    (f g : Sh →+* PowerSeries T) (hf : f (algebraMap S Sh h) = PowerSeries.X)
    (hg : g (algebraMap S Sh h) = PowerSeries.X) : f = g := by
  obtain ⟨e, he⟩ : ∃ e : Sh ≃+* PowerSeries ℤ,
      e (algebraMap S Sh h) = PowerSeries.X := Masullo.ADI.completion_base
  have hX : e.symm PowerSeries.X = algebraMap S Sh h := e.symm_apply_eq.mpr he.symm
  have hfg := ed341_powerSeries_ext (f.comp e.symm.toRingHom) (g.comp e.symm.toRingHom)
    ((congrArg f hX).trans hf) ((congrArg g hX).trans hg) (RingHom.ext_int _ _)
  exact RingHom.ext fun x ↦ by
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      e.symm_apply_apply] using RingHom.congr_fun hfg (e x)

private theorem ed341_localize {R T : Type*} [CommRing R] [CommRing T]
    (x : R) (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away x A]
    (y : T) (f : R →+* T) (hf : f x = y) :
    ∃! φ : A →+* Localization.Away y, φ.comp (algebraMap R A) =
      (algebraMap T (Localization.Away y)).comp f := by
  let g := (algebraMap T (Localization.Away y)).comp f
  have hg : IsUnit (g x) := by
    rw [RingHom.comp_apply, hf]
    exact IsLocalization.Away.algebraMap_isUnit _
  let φ : A →+* Localization.Away y := IsLocalization.Away.lift x hg
  have hφ : φ.comp (algebraMap R A) = g := IsLocalization.Away.lift_comp x hg
  exact ⟨φ, hφ, fun ψ hψ ↦ IsLocalization.ringHom_ext (Submonoid.powers x) (hψ.trans hφ.symm)⟩

end Ed341CoeffMapHelpers

section CoeffMaps

/-- Paper: Complete Lemma A.7.5.7, p. 588. For `p ∤ N`, the canonical `h`-adically continuous ring map
`D = B⟦h⟧ → D_p = ℤ_p⟦h⟧` extending `Ŝ → D_p` (since `N` is a unit of `D_p`). -/
theorem exists_bettiDToDp (N : ℕ+) (p : Nat.Primes) (_hpN : ¬ p.val ∣ N.val) :
    ∃! φ : D(N) →+* Dp[p],
      φ.comp (shToBettiD N) = shToDp p ∧
      ∀ n : ℕ, Ideal.map φ (Ideal.span {(PowerSeries.X : D(N))} ^ n) ≤
        Ideal.span {algebraMap S Dp[p] h} ^ n := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  have heh : e (algebraMap S Dp[p] h) = PowerSeries.X := (he h).trans (toAp_h p)
  let i : B(N) →+* PadicInt p.val :=
    IsLocalization.Away.lift ((N : ℕ+) : ℤ) (g := Int.castRingHom (PadicInt p.val)) (by
      rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact p.property.coprime_iff_not_dvd.mpr _hpN)
  let φ : D(N) →+* Dp[p] := e.symm.toRingHom.comp (PowerSeries.map i)
  have hφX : φ PowerSeries.X = algebraMap S Dp[p] h := by
    apply e.injective
    simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      PowerSeries.map_X, e.apply_symm_apply, heh]
  have hcomp : φ.comp (shToBettiD N) = shToDp p := by
    have hfg := ed341_taylor_ext (e.toRingHom.comp (φ.comp (shToBettiD N)))
      (e.toRingHom.comp (shToDp p))
      (by rw [RingHom.comp_apply, RingHom.comp_apply, ed341_shToBettiD_h, hφX]; exact heh)
      (by rw [RingHom.comp_apply, ed341_shToDp_h]; exact heh)
    exact RingHom.ext fun x ↦ e.injective (RingHom.congr_fun hfg x)
  refine ⟨φ, ⟨hcomp, fun n ↦ ?_⟩, ?_⟩
  · rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, hφX]
  · intro ψ hψ
    have hψX : ψ PowerSeries.X = algebraMap S Dp[p] h := by
      rw [← ed341_shToBettiD_h N, ← RingHom.comp_apply, hψ.1, ed341_shToDp_h]
    let f := e.toRingHom.comp ψ
    let g := e.toRingHom.comp φ
    have hf : f PowerSeries.X = PowerSeries.X := heh ▸ congrArg e hψX
    have hg : g PowerSeries.X = PowerSeries.X := heh ▸ congrArg e hφX
    have hfg := ed341_powerSeries_ext f g hf hg
      (IsLocalization.ringHom_ext (Submonoid.powers ((N : ℕ+) : ℤ)) (RingHom.ext_int _ _))
    exact RingHom.ext fun x ↦ e.injective (RingHom.congr_fun hfg x)

/-- Paper: Complete Lemma A.7.5.7, p. 588. The completion map `D = B⟦h⟧ → D_p = ℤ_p⟦h⟧` for `p ∤ N`. -/
def bettiDToDp (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) : D(N) →+* Dp[p] :=
  (exists_bettiDToDp N p hpN).exists.choose

/-- Paper: Complete Lemma A.7.5.7, p. 588. Characterizing lemma for `bettiDToDp`. -/
theorem bettiDToDp_spec (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    (bettiDToDp N p hpN).comp (shToBettiD N) = shToDp p ∧
      ∀ n : ℕ, Ideal.map (bettiDToDp N p hpN) (Ideal.span {(PowerSeries.X : D(N))} ^ n) ≤
        Ideal.span {algebraMap S Dp[p] h} ^ n :=
  (exists_bettiDToDp N p hpN).exists.choose_spec

/-- Paper: Complete Lemma A.7.5.9, p. 589. For `p ∤ N`, the localized ring map `L = D[1/h] → D_p[1/h]`. -/
theorem exists_bettiLToDpH (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    ∃! φ : L(N) →+* DpH[p],
      φ.comp (algebraMap D(N) L(N)) =
        (algebraMap Dp[p] DpH[p]).comp (bettiDToDp N p hpN) := by
  apply ed341_localize (PowerSeries.X : D(N)) L(N) (algebraMap S Dp[p] h) (bettiDToDp N p hpN)
  rw [← ed341_shToBettiD_h N, ← RingHom.comp_apply, (bettiDToDp_spec N p hpN).1,
    ed341_shToDp_h]

/-- Paper: Complete Lemma A.7.5.9, p. 589. The localized map `L → D_p[1/h]` for `p ∤ N`. -/
def bettiLToDpH (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) : L(N) →+* DpH[p] :=
  (exists_bettiLToDpH N p hpN).exists.choose

/-- Paper: Complete Lemma A.7.5.9, p. 589. Characterizing lemma for `bettiLToDpH`. -/
theorem bettiLToDpH_spec (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    (bettiLToDpH N p hpN).comp (algebraMap D(N) L(N)) =
      (algebraMap Dp[p] DpH[p]).comp (bettiDToDp N p hpN) :=
  (exists_bettiLToDpH N p hpN).exists.choose_spec

open Masullo.ADII.Scholze (periodBaseDp periodBaseDp_taylor periodBaseDp_X periodBaseDp_unique
  periodTaylorEquiv periodTaylorEquiv_h periodBase_h) in
/-- Paper: Complete Lemma A.7.5.12, p. 590, and Definition 7.6.1, p. 100, display (ADI 7.6.3). The canonical
`(p, h)`-adically continuous ring map `f : D_p → A_inf` sending `q ↦ [ε]` and `h ↦ μ = [ε] − 1`,
extending `ADII.Scholze.periodBase : Ŝ → A_inf`. -/
theorem exists_periodMapDp (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    ∃! f : Dp[p] →+* Ainf(p.val, C),
      f.comp (shToDp p) = periodBase p.val C ε hε ∧
      ∀ n : ℕ, Ideal.map f (Ideal.span {(p.val : Dp[p]), algebraMap S Dp[p] h} ^ n) ≤
        Ideal.span {(p.val : Ainf(p.val, C)), mu p.val C ε} ^ n := by
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  have heh : e (algebraMap S Dp[p] h) = PowerSeries.X := (he h).trans (toAp_h p)
  have ht : e.toRingHom.comp (shToDp p) =
      (PowerSeries.map (Int.castRingHom (PadicInt p.val))).comp periodTaylorEquiv.toRingHom := by
    apply ed341_taylor_ext
    · rw [RingHom.comp_apply, ed341_shToDp_h]
      exact heh
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        periodTaylorEquiv_h, PowerSeries.map_X]
  let f := (periodBaseDp p.val C ε hε).comp e.toRingHom
  have hf : f (algebraMap S Dp[p] h) = mu p.val C ε :=
    (congrArg (periodBaseDp p.val C ε hε) heh).trans (periodBaseDp_X p.val C ε hε)
  refine ⟨f, ⟨?_, fun n ↦ ?_⟩, ?_⟩
  · rw [RingHom.comp_assoc, ht]
    exact RingHom.ext (periodBaseDp_taylor p.val C ε hε)
  · rw [Ideal.map_pow, Ideal.map_span, Set.image_pair, map_natCast, hf]
  · intro g hg
    have hgX : (g.comp e.symm.toRingHom) PowerSeries.X = mu p.val C ε := by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← heh,
        e.symm_apply_apply, ← ed341_shToDp_h, ← RingHom.comp_apply, hg.1, periodBase_h]
    have hge := periodBaseDp_unique p.val C ε hε _ hgX
    refine RingHom.ext fun x ↦ ?_
    simpa only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      e.symm_apply_apply] using RingHom.congr_fun hge (e x)

/-- Paper: Complete Lemma A.7.5.12 and Definition A.7.6.1, pp. 590, 591. The coefficient map `f : D_p → A_inf`,
`q ↦ [ε]`, `h ↦ μ`. -/
def periodMapDp (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) : Dp[p] →+* Ainf(p.val, C) :=
  (exists_periodMapDp p C ε hε).exists.choose

/-- Paper: Complete Lemma A.7.5.12 and Definition A.7.6.1, pp. 590, 591. Characterizing lemma for `periodMapDp`. -/
theorem periodMapDp_spec (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    (periodMapDp p C ε hε).comp (shToDp p) = periodBase p.val C ε hε ∧
      ∀ n : ℕ, Ideal.map (periodMapDp p C ε hε)
          (Ideal.span {(p.val : Dp[p]), algebraMap S Dp[p] h} ^ n) ≤
        Ideal.span {(p.val : Ainf(p.val, C)), mu p.val C ε} ^ n :=
  (exists_periodMapDp p C ε hε).exists.choose_spec

/-- Paper: Complete Lemma A.7.5.12, p. 590. The localized map `D_p[1/h] → A_inf[1/μ]` induced by
`periodMapDp`. -/
theorem exists_periodMapDpH (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    ∃! f : DpH[p] →+* Localization.Away (mu p.val C ε),
      f.comp (algebraMap Dp[p] DpH[p]) =
        (algebraMap (Ainf(p.val, C)) (Localization.Away (mu p.val C ε))).comp
          (periodMapDp p C ε hε) := by
  apply ed341_localize (algebraMap S Dp[p] h) DpH[p] (mu p.val C ε) (periodMapDp p C ε hε)
  rw [← ed341_shToDp_h, ← RingHom.comp_apply, (periodMapDp_spec p C ε hε).1,
    Masullo.ADII.Scholze.periodBase_h]

/-- Paper: Complete Lemma A.7.5.12, p. 590. The localized coefficient map `D_p[1/h] → A_inf[1/μ]`. -/
def periodMapDpH (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    DpH[p] →+* Localization.Away (mu p.val C ε) :=
  (exists_periodMapDpH p C ε hε).exists.choose

/-- Paper: Complete Lemma A.7.5.12, p. 590. Characterizing lemma for `periodMapDpH`. -/
theorem periodMapDpH_spec (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    (periodMapDpH p C ε hε).comp (algebraMap Dp[p] DpH[p]) =
      (algebraMap (Ainf(p.val, C)) (Localization.Away (mu p.val C ε))).comp
        (periodMapDp p C ε hε) :=
  (exists_periodMapDpH p C ε hε).exists.choose_spec

end CoeffMaps

/-! ### Lemmas 7.5.7–7.5.9 and Proposition 7.5.10: Frobenius, torsion support and PID base -/

section TorsionSupport

/-- Paper: Complete Proposition A.7.2.4 and Lemma A.7.5.7, pp. 574, 588. Exposes the witnesses `(Φp, e, Fr)` of
`Sec7c2.FrobeniusPart`: naturality of `Fr`, the natural semilinear algebra map `u : Φ → Φp`
realizing the completion unit, and chart compatibility `OnChartP` with `framedFrobenius`. -/
@[expose] def RealizesFr (Φ : SmoothZ ⥤ IAlgebra)
    (c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
      DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅ DerivedCategory.Q.obj (chartCx F))
    (p : Nat.Primes) (L : DPCompletion p)
    (Φp : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Dp[p]))
    (e : Φp ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅
      Φ ⋙ IAlgebra.underlying ⋙ DerivedCategory.Q ⋙ L.F)
    (Fr : ∀ R, ChainAlgebra.SemilinearEnd (R := CommRingCat.of Dp[p]) (frobDp p) (Φp.obj R)) :
    Prop :=
  let U := ModuleCat.restrictScalars.{0} (shToDp p)
  let V := U.mapHomologicalComplex (.up ℤ)
  ∃ (u : ∀ (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ),
      (((Φ ⋙ IAlgebra.presentation.functor).obj R).level I).X n →+ ((Φp.obj R).level I).X n),
    SemilinearNatural Fr ∧
    (∀ R, PreservesAlgebra (shToDp p) ((Φ ⋙ IAlgebra.presentation.functor).obj R) (Φp.obj R) (u R)) ∧
    (∀ {R R' : SmoothZ} (f : R ⟶ R') (I : FintypeCat.{0}) (n : ℤ)
        (x : (((Φ ⋙ IAlgebra.presentation.functor).obj R).level I).X n),
      (((Φp.map f).app I).f n).hom (u R I n x) =
        u R' I n (((((Φ ⋙ IAlgebra.presentation.functor).map f).app I).f n).hom x)) ∧
    ∀ R : SmoothZ, ∃ uC : IAlgebra.underlying.obj (Φ.obj R) ⟶ V.obj ((Φp.obj R).level oneI),
      (∀ n x, (uC.f n).hom x = u R oneI n x) ∧
      (totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)).adjunction.homEquiv _ _
          (L.u.app _ ≫ e.inv.app R) =
        DerivedCategory.Q.map uC ≫ U.mapDerivedCategoryFactors.inv.app _ ∧
      ∀ {d : ℕ} (F : ZFrame d R.obj),
        ∃ cp : DerivedCategory.Q.obj (V.obj ((Φp.obj R).level oneI)) ≅
            DerivedCategory.Q.obj (chartCxP p F),
          DerivedCategory.Q.map uC ≫ cp.hom =
            (c R F).hom ≫ DerivedCategory.Q.map (chartCompletion p F) ∧
          OnChartP p ((Φp.obj R).level oneI) (chartCxP p F) cp
            (fun n ↦ ⇑((Fr R).app oneI n)) (chartDeg0P p F) (framedFrobenius p F.lift)

/-- Paper: Complete Lemma A.7.5.7, p. 588. Descent of a diagram of `σ`-semilinear cochain endomorphisms
`(X, φ)` to a global semilinear endomorphism `(K, F)` via an objectwise quasi-isomorphic diagram
`T` and a homotopy limit cone `π : const K ⟶ T`. -/
@[expose] def GlobalFromCharts {J : Type*} [Category* J] {R : Type} [CommRing R]
    (σ : R →+* R) (X : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (φ : X ⟶ X ⋙ (ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ))
    (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (F : K ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj K) : Prop :=
  let V := (ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)
  ∃ (T : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) (u : X ⟶ T) (v : T ⟶ T ⋙ V)
    (π : (Functor.const J).obj K ⟶ T),
    (∀ j, QuasiIso (u.app j)) ∧ IsHomotopyLimitCone (HomologicalComplex.quasiIso _ _) π ∧
    (∀ j, φ.app j ≫ V.map (u.app j) = u.app j ≫ v.app j) ∧
    ∀ j, F ≫ V.map (π.app j) = π.app j ≫ v.app j

/-- Paper: Complete Lemma A.7.5.7, p. 588, `lem:i7-linear-frobenius`, display (A.7.5.7), TeX 7291–7347.
For `Y` smooth and proper over `B = ℤ[1/N]`, `p ∤ N`, `CD` realizing `C = C_q(X)`, and
`d = [p]_q`: for every primewise `E∞`-algebra Frobenius `(Φp, e, Fr)` of Proposition A.7.2.4
(`RealizesFr`) on a Scholze functor `Φ`, every representative `K ≃ C ⊗^L_D D_p`, and every global
semilinear Frobenius `F : K → V(K)` descended from `Fr` on the affine étale chart basis `chartRings`
(`GlobalFromCharts`), the linearization `D_p ⊗_{D_p, φ} (C ⊗_D D_p) ⟶ C ⊗_D D_p` of `F` becomes
invertible in `D(D_p[1/d])` after inverting `d`. -/
theorem linear_frobenius (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (_hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD)
    (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val)
    (hY : smoothSchemes Y) (Φ : SmoothZ ⥤ IAlgebra) (D : Action)
    (c : ∀ (R : SmoothZ) {s : ℕ} (G : ZFrame s R.obj),
      DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅ DerivedCategory.Q.obj (chartCx G))
    (Lp : DPCompletion p)
    (Φp : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Dp[p]))
    (e : Φp ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅
      Φ ⋙ IAlgebra.underlying ⋙ DerivedCategory.Q ⋙ Lp.F)
    (Fr : ∀ R, ChainAlgebra.SemilinearEnd (R := CommRingCat.of Dp[p]) (frobDp p) (Φp.obj R))
    (K : CochainComplex (ModuleCat.{0} Dp[p]) ℤ)
    (F : K ⟶ (ModuleCat.restrictScalars.{0} (frobDp p)).mapHomologicalComplex (.up ℤ) |>.obj K)
    (hΦ : IsScholzeFunctor Φ D) (hFr : RealizesFr Φ c p Lp Φp e Fr)
    (hK : Nonempty (DerivedCategory.Q.obj K ≅
      (totalDerivedExtensionScalars.{0, 0, 0} (bettiDToDp N p hpN)).functor.obj
        (DerivedCategory.Q.obj CD)))
    (φ : (chartRings ⟨Y, hY⟩ ⋙ Φp ⋙ ChainAlgebra.evaluation _) ⟶
      (chartRings ⟨Y, hY⟩ ⋙ Φp ⋙ ChainAlgebra.evaluation _) ⋙
        (ModuleCat.restrictScalars.{0} (frobDp p)).mapHomologicalComplex (.up ℤ))
    (hφ : ∀ j n x, ((φ.app j).f n).hom x = (Fr ((chartRings ⟨Y, hY⟩).obj j)).app oneI n x)
    (hglue : GlobalFromCharts (frobDp p) (chartRings ⟨Y, hY⟩ ⋙ Φp ⋙ ChainAlgebra.evaluation _)
      φ K F) :
    IsIso ((totalDerivedExtensionScalars.{0, 0, 0}
      (algebraMap Dp[p] (Localization.Away (algebraMap S Dp[p] (qInt p.val))))).functor.map
        (((totalDerivedExtensionScalars.{0, 0, 0} (frobDp p)).adjunction.homEquiv _ _).symm
          (DerivedCategory.Q.map F ≫
            (ModuleCat.restrictScalars.{0} (frobDp p)).mapDerivedCategoryFactors.inv.app _))) := by
  sorry

/-- Paper: Complete Lemma A.7.5.8, p. 589, `lem:i7-local-support`, TeX 7349–7381. For `Y` smooth and proper
over `B = ℤ[1/N]`, `p ∤ N`, `CD` realizing `C = C_q(X)`, and every `i : ℤ`: the module
`Hⁱ(C) ⊗_D D_p[1/h]` is finite over `D_p[1/h]`, the only possible prime in the support of its
torsion submodule is `(p)`, and every torsion element is annihilated by a power of `p`. -/
theorem local_support (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (_hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD)
    (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) (i : ℤ) :
    letI : Algebra D(N) DpH[p] :=
      ((algebraMap Dp[p] DpH[p]).comp (bettiDToDp N p hpN)).toAlgebra
    let Mp := DpH[p] ⊗[D(N)] CD.homology i
    Module.Finite DpH[p] Mp ∧
      (∀ (P : Ideal DpH[p]) [P.IsPrime],
        Nontrivial (LocalizedModule P.primeCompl (Submodule.torsion DpH[p] Mp)) →
        P = Ideal.span {(p.val : DpH[p])}) ∧
      ∀ x : Submodule.torsion DpH[p] Mp, ∃ k : ℕ, (p.val : DpH[p]) ^ k • x = 0 := by
  sorry

end TorsionSupport

section Sec7gPidHelpers

private theorem sec7g_algebraMap_Sh_h :
    algebraMap S Sh h = algebraMap S Sh Polynomial.X - 1 := by
  rw [← map_one (algebraMap S Sh), ← map_sub]
  rfl

private theorem sec7g_shToBettiD_h (N : ℕ+) :
    shToBettiD N (algebraMap S Sh h) = (PowerSeries.X : D(N)) := by
  rw [sec7g_algebraMap_Sh_h, map_sub, map_one, (shToBettiD_spec N).1, add_sub_cancel_left]

private def sec7g_bettiToPadicInt (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime]
    (hpN : ¬ p.val ∣ N.val) : B(N) →+* PadicInt p.val :=
  IsLocalization.Away.lift ((N : ℕ+) : ℤ) (g := Int.castRingHom (PadicInt p.val)) (by
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr hpN)

private theorem sec7g_bettiToPadicInt_injective (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime]
    (hpN : ¬ p.val ∣ N.val) : Function.Injective (sec7g_bettiToPadicInt N p hpN) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers ((N : ℕ+) : ℤ)) x
  have hax : sec7g_bettiToPadicInt N p hpN (algebraMap ℤ B(N) a) = 0 := by
    rw [← hs, map_mul, hx, zero_mul]
  have hlift : sec7g_bettiToPadicInt N p hpN (algebraMap ℤ B(N) a) = (a : PadicInt p.val) := by
    simp [sec7g_bettiToPadicInt]
  rw [hlift] at hax
  have ha : a = 0 := Int.cast_eq_zero.mp hax
  rw [ha, map_zero] at hs
  exact (IsLocalization.map_units B(N) s).mul_left_eq_zero.mp hs

private theorem sec7g_away_isDomain (N : ℕ+) : IsDomain B(N) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.mpr N.ne_zero))

private theorem sec7g_away_isPIR (N : ℕ+) : IsPrincipalIdealRing B(N) :=
  ⟨fun I ↦ by
    rw [← IsLocalization.map_under (Submonoid.powers ((N : ℕ+) : ℤ)) B(N) I]
    exact (IsPrincipalIdealRing.principal _).map_ringHom _⟩

private theorem sec7g_dp_isDomain (p : Nat.Primes) : IsDomain Dp[p] := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, _⟩ := exists_apEquiv_adic p
  exact e.toMulEquiv.isDomain (PowerSeries (PadicInt p.val))

private theorem sec7g_dp_h_ne_zero (p : Nat.Primes) : algebraMap S Dp[p] h ≠ 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  intro h0
  have hX : (PowerSeries.X : PowerSeries (PadicInt p.val)) = 0 := by
    rw [← toAp_h p, ← he h, h0, map_zero]
  exact PowerSeries.X_ne_zero hX

private theorem sec7g_dpH_isDomain (p : Nat.Primes) : IsDomain DpH[p] := by
  have : IsDomain Dp[p] := sec7g_dp_isDomain p
  exact IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (sec7g_dp_h_ne_zero p))

private theorem sec7g_bettiDToDp_const (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime]
    (hpN : ¬ p.val ∣ N.val) (e : Dp[p] ≃+* PowerSeries (PadicInt p.val))
    (he : ∀ s : S, e (algebraMap S Dp[p] s) = toAp p s) (f : D(N)) :
    PowerSeries.constantCoeff ((e.toRingHom.comp (bettiDToDp N p hpN)) f) =
      sec7g_bettiToPadicInt N p hpN (PowerSeries.constantCoeff f) := by
  let ψ : D(N) →+* PowerSeries (PadicInt p.val) := e.toRingHom.comp (bettiDToDp N p hpN)
  have hC : ψ.comp PowerSeries.C = PowerSeries.C.comp (sec7g_bettiToPadicInt N p hpN) :=
    IsLocalization.ringHom_ext (Submonoid.powers ((N : ℕ+) : ℤ)) (RingHom.ext_int _ _)
  have hmemX : f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
      Ideal.span {(PowerSeries.X : D(N))} ^ 1 := by
    rw [pow_one, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
      PowerSeries.constantCoeff_C, sub_self]
  have hmemH : bettiDToDp N p hpN (f - PowerSeries.C (PowerSeries.constantCoeff f)) ∈
      Ideal.span {algebraMap S Dp[p] h} := by
    simpa only [pow_one] using
      (bettiDToDp_spec N p hpN).2 1 (Ideal.mem_map_of_mem (bettiDToDp N p hpN) hmemX)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmemH
  have hψsub : ψ (f - PowerSeries.C (PowerSeries.constantCoeff f)) = PowerSeries.X * e y := by
    change e (bettiDToDp N p hpN (f - PowerSeries.C (PowerSeries.constantCoeff f))) = _
    rw [hy, map_mul, he h, toAp_h p]
  have hc0 : PowerSeries.constantCoeff (ψ (f - PowerSeries.C (PowerSeries.constantCoeff f))) = 0 := by
    rw [hψsub, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  rw [map_sub, map_sub, sub_eq_zero] at hc0
  have hCe : ψ (PowerSeries.C (PowerSeries.constantCoeff f)) =
      PowerSeries.C (sec7g_bettiToPadicInt N p hpN (PowerSeries.constantCoeff f)) :=
    RingHom.congr_fun hC (PowerSeries.constantCoeff f)
  change PowerSeries.constantCoeff (ψ f) = _
  rw [hc0, hCe, PowerSeries.constantCoeff_C]

private theorem sec7g_bettiDToDp_X_ne_zero (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    bettiDToDp N p hpN PowerSeries.X ≠ 0 := by
  rw [← sec7g_shToBettiD_h N, ← RingHom.comp_apply, (bettiDToDp_spec N p hpN).1]
  exact (completion_witness p).2.1

private theorem sec7g_bettiDToDp_injective (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    Function.Injective (bettiDToDp N p hpN) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  let ψ : D(N) →+* PowerSeries (PadicInt p.val) := e.toRingHom.comp (bettiDToDp N p hpN)
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hψf : ψ f = 0 := by
    change e (bettiDToDp N p hpN f) = 0
    rw [hf, map_zero]
  by_contra hf0
  have hex : ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (PowerSeries.ext h)
  classical
  let m : ℕ := Nat.find hex
  have hm_ne : PowerSeries.coeff m f ≠ 0 := Nat.find_spec hex
  have hlt : ∀ d < m, PowerSeries.coeff d f = 0 := fun d hd ↦
    Classical.not_not.mp (Nat.find_min hex hd)
  obtain ⟨g, hg⟩ := PowerSeries.X_pow_dvd_iff.mpr hlt
  have hg_c0 : PowerSeries.constantCoeff g ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hcoeff : PowerSeries.coeff m f = PowerSeries.coeff 0 g := by
      rw [hg, PowerSeries.coeff_X_pow_mul']
      simp
    rwa [← hcoeff]
  rw [hg, map_mul, map_pow] at hψf
  have hψX : ψ PowerSeries.X ≠ 0 := fun h0 ↦
    sec7g_bettiDToDp_X_ne_zero N p hpN (e.injective (by simpa only [ψ, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_zero] using h0))
  have hψg : ψ g = 0 := (mul_eq_zero.mp hψf).resolve_left (pow_ne_zero m hψX)
  have hc0 : sec7g_bettiToPadicInt N p hpN (PowerSeries.constantCoeff g) = 0 := by
    rw [← sec7g_bettiDToDp_const N p hpN e he g, hψg, map_zero]
  exact hg_c0 (sec7g_bettiToPadicInt_injective N p hpN (hc0.trans (map_zero _).symm))

private theorem sec7g_bettiLToDpH_injective (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    Function.Injective (bettiLToDpH N p hpN) := by
  have : IsDomain Dp[p] := sec7g_dp_isDomain p
  have hD_inj : Function.Injective (bettiDToDp N p hpN) := sec7g_bettiDToDp_injective N p hpN
  have halg_inj : Function.Injective (algebraMap Dp[p] DpH[p]) :=
    IsLocalization.injective DpH[p]
      (powers_le_nonZeroDivisors_of_noZeroDivisors (sec7g_dp_h_ne_zero p))
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨d, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : D(N))) x
  have hdx : bettiLToDpH N p hpN (algebraMap D(N) L(N) d) = 0 := by
    rw [← hs, map_mul, hx, zero_mul]
  have hcomp : bettiLToDpH N p hpN (algebraMap D(N) L(N) d) =
      algebraMap Dp[p] DpH[p] (bettiDToDp N p hpN d) :=
    RingHom.congr_fun (bettiLToDpH_spec N p hpN) d
  rw [hcomp] at hdx
  have hbd0 : bettiDToDp N p hpN d = 0 := halg_inj (by rw [hdx, map_zero])
  have hd0 : d = 0 := hD_inj (by rw [hbd0, map_zero])
  rw [hd0, map_zero] at hs
  exact (IsLocalization.map_units L(N) s).mul_left_eq_zero.mp hs

private theorem sec7g_isUnit_nat_of_primes_dvd (N : ℕ+) :
    ∀ m : ℕ, m ≠ 0 → (∀ q : ℕ, q.Prime → q ∣ m → q ∣ N.val) →
      IsUnit (algebraMap ℤ B(N) (m : ℤ)) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm0 hprimes
    by_cases hm1 : m = 1
    · rw [hm1]; simp
    · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
      have hqN : q ∣ N.val := hprimes q hq hqm
      obtain ⟨k, hk⟩ := hqm
      have hunit_q : IsUnit (algebraMap ℤ B(N) (q : ℤ)) := by
        obtain ⟨t, ht⟩ := hqN
        have hNu : IsUnit (algebraMap ℤ B(N) ((N : ℕ+) : ℤ)) :=
          IsLocalization.map_units B(N) ⟨((N : ℕ+) : ℤ), Submonoid.mem_powers _⟩
        have hqt : (((N : ℕ+) : ℤ)) = (q : ℤ) * (t : ℤ) := by exact_mod_cast ht
        have hmul : algebraMap ℤ B(N) ((N : ℕ+) : ℤ) =
            algebraMap ℤ B(N) (q : ℤ) * algebraMap ℤ B(N) (t : ℤ) := by
          rw [← map_mul, ← hqt]
        rw [hmul] at hNu
        exact isUnit_of_mul_isUnit_left hNu
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hm0 hk
      have hkl : k < m := by
        calc k = 1 * k := (one_mul k).symm
          _ < q * k := Nat.mul_lt_mul_of_pos_right hq.one_lt (Nat.pos_of_ne_zero hk0)
          _ = m := hk.symm
      have hunit_k : IsUnit (algebraMap ℤ B(N) (k : ℤ)) :=
        ih k hkl hk0 fun p hp hpk ↦ hprimes p hp (hk ▸ dvd_mul_of_dvd_right hpk q)
      have hmk : (m : ℤ) = (q : ℤ) * (k : ℤ) := by exact_mod_cast hk
      rw [hmk, map_mul]
      exact hunit_q.mul hunit_k

private theorem sec7g_exists_prime_not_isUnit (N : ℕ+) {c : B(N)} (hc0 : c ≠ 0) (hcu : ¬ IsUnit c) :
    ∃ (p : Nat.Primes) (_ : Fact p.val.Prime) (hpN : ¬ p.val ∣ N.val),
      ¬ IsUnit (sec7g_bettiToPadicInt N p hpN c) := by
  have : IsDomain B(N) := sec7g_away_isDomain N
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers ((N : ℕ+) : ℤ)) c
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs
    exact hc0 ((IsLocalization.map_units B(N) s).mul_left_eq_zero.mp hs)
  have hau : ¬ IsUnit (algebraMap ℤ B(N) a) := by
    intro hu
    apply hcu
    rw [← hs] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hex : ∃ p : ℕ, p.Prime ∧ p ∣ a.natAbs ∧ ¬ p ∣ N.val := by
    by_contra h
    push Not at h
    have hunit_nat : IsUnit (algebraMap ℤ B(N) (a.natAbs : ℤ)) :=
      sec7g_isUnit_nat_of_primes_dvd N a.natAbs (Int.natAbs_ne_zero.mpr ha0) h
    rcases Int.natAbs_eq a with ha_eq | ha_eq
    · exact hau (ha_eq ▸ hunit_nat)
    · rw [ha_eq, map_neg] at hau
      exact hau hunit_nat.neg
  obtain ⟨p, hp, hpa, hpN⟩ := hex
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨p, hp⟩, ⟨hp⟩, hpN, fun hu ↦ ?_⟩
  have hsu : IsUnit (sec7g_bettiToPadicInt N ⟨p, hp⟩ hpN (algebraMap ℤ B(N) (s : ℤ))) :=
    (IsLocalization.map_units B(N) s).map _
  have hprod : IsUnit (sec7g_bettiToPadicInt N ⟨p, hp⟩ hpN (algebraMap ℤ B(N) a)) := by
    rw [← hs, map_mul]; exact hu.mul hsu
  have hlift : sec7g_bettiToPadicInt N ⟨p, hp⟩ hpN (algebraMap ℤ B(N) a) = (a : PadicInt p) := by
    simp [sec7g_bettiToPadicInt]
  rw [hlift] at hprod
  have hpdvd : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hpa
  obtain ⟨b, rfl⟩ := hpdvd
  rw [Int.cast_mul, Int.cast_natCast] at hprod
  have hpu : IsUnit (p : PadicInt p) := isUnit_of_mul_isUnit_left hprod
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff] at hpu
  exact (hp.coprime_iff_not_dvd.mp hpu) dvd_rfl

private theorem sec7g_ps_not_unit_of_const_not_unit {R : Type*} [CommRing R] [IsDomain R]
    {g : PowerSeries R} (hg0 : PowerSeries.constantCoeff g ≠ 0)
    (hgu : ¬ IsUnit (PowerSeries.constantCoeff g))
    {k : ℕ} {h : PowerSeries R} (hgh : g * h = PowerSeries.X ^ k) : False := by
  induction k generalizing h with
  | zero =>
    rw [pow_zero] at hgh
    have hc := congrArg PowerSeries.constantCoeff hgh
    rw [map_mul, map_one] at hc
    exact hgu (IsUnit.of_mul_eq_one _ hc)
  | succ k ih =>
    have hc := congrArg PowerSeries.constantCoeff hgh
    rw [map_mul, pow_succ, map_mul, PowerSeries.constantCoeff_X, mul_zero] at hc
    have hh0 : PowerSeries.constantCoeff h = 0 := (mul_eq_zero.mp hc).resolve_left hg0
    obtain ⟨h', rfl⟩ := PowerSeries.X_dvd_iff.mpr hh0
    rw [pow_succ', ← mul_assoc, mul_comm g PowerSeries.X, mul_assoc] at hgh
    exact ih (mul_left_cancel₀ PowerSeries.X_ne_zero hgh)

private theorem sec7g_isUnit_of_tensor_quot_subsingleton {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {f : R} (hsub : Subsingleton (A ⊗[R] (R ⧸ Ideal.span {f}))) :
    IsUnit (algebraMap R A f) := by
  let Q := A ⧸ Ideal.span {algebraMap R A f}
  let πa : A →ₐ[R] Q := Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R A f})
  let mulR (a : A) : R →ₗ[R] Q :=
    { toFun := fun r ↦ πa (a * algebraMap R A r)
      map_add' := fun r₁ r₂ ↦ by rw [map_add, mul_add, map_add]
      map_smul' := fun r₁ r₂ ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes]
        ring }
  have hker (a : A) : Ideal.span {f} ≤ LinearMap.ker (mulR a) := by
    intro r hr
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk _ (a * algebraMap R A r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, mul_left_comm]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let bil : A →ₗ[R] (R ⧸ Ideal.span {f}) →ₗ[R] Q :=
    { toFun := fun a ↦ Submodule.liftQ (Ideal.span {f}) (mulR a) (hker a)
      map_add' := fun a₁ a₂ ↦ by
        ext
        change πa ((a₁ + a₂) * algebraMap R A 1) =
          πa (a₁ * algebraMap R A 1) + πa (a₂ * algebraMap R A 1)
        rw [add_mul, map_add]
      map_smul' := fun r a ↦ by
        ext
        change πa ((r • a) * algebraMap R A 1) = r • πa (a * algebraMap R A 1)
        rw [smul_mul_assoc, map_smul] }
  let Φ : A ⊗[R] (R ⧸ Ideal.span {f}) →ₗ[R] Q := TensorProduct.lift bil
  have h0 : Φ ((1 : A) ⊗ₜ[R] Submodule.Quotient.mk (p := Ideal.span {f}) (1 : R)) = 0 := by
    rw [Subsingleton.elim ((1 : A) ⊗ₜ[R] Submodule.Quotient.mk (p := Ideal.span {f}) (1 : R)) 0,
      map_zero]
  have h1 : Ideal.Quotient.mk (Ideal.span {algebraMap R A f}) (1 : A) = 0 := by
    have hΦ : Φ ((1 : A) ⊗ₜ[R] Submodule.Quotient.mk (p := Ideal.span {f}) (1 : R)) =
        Ideal.Quotient.mk (Ideal.span {algebraMap R A f}) (1 : A) := by
      change πa ((1 : A) * algebraMap R A (1 : R)) = _
      rw [map_one, mul_one]; rfl
    rw [← hΦ]; exact h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  exact IsUnit.of_mul_eq_one c hc.symm

end Sec7gPidHelpers

section TorsionSupport

/-- Paper: Complete Lemma A.7.5.9, p. 589, `lem:i7-pid`, first assertion, TeX 7383–7403. The coefficient ring
`L = D[1/h] = B⸨h⸩` is a principal ideal domain. -/
theorem bettiL_pid (N : ℕ+) :
    IsDomain L(N) ∧ IsPrincipalIdealRing L(N) := by
  have : IsDomain B(N) := sec7g_away_isDomain N
  have : IsPrincipalIdealRing B(N) := sec7g_away_isPIR N
  refine ⟨inferInstance, IsPrincipalIdealRing.of_prime fun Q hQ ↦ ?_⟩
  let P : Ideal D(N) := Q.comap (algebraMap D(N) L(N))
  have : P.IsPrime := hQ.comap (algebraMap D(N) L(N))
  have hXP : (PowerSeries.X : D(N)) ∉ P := by
    intro hX
    have hu : IsUnit (algebraMap D(N) L(N) PowerSeries.X) :=
      IsLocalization.map_units L(N) ⟨PowerSeries.X, Submonoid.mem_powers _⟩
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hX hu)
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (P.map PowerSeries.constantCoeff)).principal
  obtain ⟨T, hPT, _, hTcard⟩ :=
    PowerSeries.exist_eq_span_eq_ncard_of_X_notMem hXP ha.symm (Set.finite_singleton a)
  rw [Set.ncard_singleton, Set.ncard_eq_one] at hTcard
  obtain ⟨f, rfl⟩ := hTcard
  have hQeq : Q = Ideal.span {algebraMap D(N) L(N) f} := by
    have hmc : P.map (algebraMap D(N) L(N)) = Q :=
      IsLocalization.map_under (Submonoid.powers (PowerSeries.X : D(N))) L(N) Q
    rw [← hmc, hPT, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨algebraMap D(N) L(N) f, hQeq⟩⟩

/-- Paper: Complete Lemma A.7.5.9, p. 589, `lem:i7-pid`, second assertion, TeX 7384–7403. The local
completions `D_p[1/h]`, for `p ∤ N`, form a jointly faithfully flat family over `L`: each
`L → D_p[1/h]` is flat, and any `L`-module vanishing after base change to every `D_p[1/h]`
(`p ∤ N`) is zero. -/
theorem bettiL_jointly_faithfully_flat (N : ℕ+) :
    (∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      letI : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
      Module.Flat L(N) DpH[p]) ∧
    ∀ (M : Type) [AddCommGroup M] [Module L(N) M],
      (∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
        letI : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
        Subsingleton (DpH[p] ⊗[L(N)] M)) →
      Subsingleton M := by
  have : IsDomain B(N) := sec7g_away_isDomain N
  have : IsDomain L(N) := (bettiL_pid N).1
  have : IsPrincipalIdealRing L(N) := (bettiL_pid N).2
  have hflat : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      letI : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
      Module.Flat L(N) DpH[p] := by
    intro p hpN
    let : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
    have : IsDomain DpH[p] := sec7g_dpH_isDomain p
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro y ⟨⟨r, hr⟩, hry⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have hfr0 : bettiLToDpH N p hpN r ≠ 0 := fun h0 ↦
      hr0 (sec7g_bettiLToDpH_injective N p hpN (h0.trans (map_zero _).symm))
    change bettiLToDpH N p hpN r * y = 0 at hry
    exact (mul_eq_zero.mp hry).resolve_left hfr0
  refine ⟨hflat, fun M _ _ hM ↦ subsingleton_of_forall_eq 0 fun m ↦ ?_⟩
  by_contra hm0
  let K : Submodule L(N) M := Submodule.span L(N) {m}
  let I : Ideal L(N) := LinearMap.ker (LinearMap.toSpanSingleton L(N) M m)
  obtain ⟨f, hf⟩ := (IsPrincipalIdealRing.principal I).principal
  have hfu : ¬ IsUnit f := by
    intro hu
    have h1 : (1 : L(N)) ∈ I := by
      rw [hf, Submodule.mem_span_singleton]
      obtain ⟨u, hu'⟩ := hu
      exact ⟨(u⁻¹ : L(N)ˣ), by simp [← hu']⟩
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact hm0 h1
  have hunit_all : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      IsUnit (bettiLToDpH N p hpN f) := by
    intro p hpN
    let : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
    have : Module.Flat L(N) DpH[p] := hflat p hpN
    have hsubM : Subsingleton (DpH[p] ⊗[L(N)] M) := hM p hpN
    have hinj : Function.Injective (K.subtype.lTensor DpH[p]) :=
      Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
    have hsubK : Subsingleton (DpH[p] ⊗[L(N)] K) := hinj.subsingleton
    have heqK : (L(N) ⧸ Ideal.span {f}) ≃ₗ[L(N)] K :=
      (Submodule.quotEquivOfEq (Ideal.span {f}) I hf.symm).trans
        (LinearMap.quotKerEquivRange (LinearMap.toSpanSingleton L(N) M m) ≪≫ₗ
          LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton (R := L(N)) (M := M) m))
    have hsubQ : Subsingleton (DpH[p] ⊗[L(N)] (L(N) ⧸ Ideal.span {f})) :=
      (heqK.lTensor DpH[p]).toEquiv.subsingleton
    exact sec7g_isUnit_of_tensor_quot_subsingleton (R := L(N)) (A := DpH[p]) hsubQ
  by_cases hf0 : f = 0
  · obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (N.val + 1)
    have hpN : ¬ p ∣ N.val := fun h ↦ by
      have := Nat.le_of_dvd N.pos h
      omega
    have : IsDomain DpH[⟨p, hp⟩] := sec7g_dpH_isDomain ⟨p, hp⟩
    have hu0 := hunit_all ⟨p, hp⟩ hpN
    rw [hf0, map_zero] at hu0
    exact not_isUnit_zero hu0
  · let g : D(N) := f.powerSeriesPart
    have hg0 : PowerSeries.constantCoeff g ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      change PowerSeries.coeff 0 f.powerSeriesPart ≠ 0
      rw [LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
      exact HahnSeries.coeff_order_eq_zero.not.mpr hf0
    have hgu : ¬ IsUnit (PowerSeries.constantCoeff g) := by
      intro hu
      apply hfu
      have hguD : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr hu
      have hguL : IsUnit (algebraMap D(N) L(N) g) := hguD.map _
      have hs_u : IsUnit (HahnSeries.single f.order (1 : B(N)) : L(N)) :=
        ⟨⟨HahnSeries.single f.order 1, HahnSeries.single (-f.order) 1, by simp, by simp⟩, rfl⟩
      have hfeq : HahnSeries.single f.order (1 : B(N)) * algebraMap D(N) L(N) g = f :=
        LaurentSeries.single_order_mul_powerSeriesPart f
      rw [← hfeq]
      exact hs_u.mul hguL
    obtain ⟨p, hpFact, hpN, hpu⟩ := sec7g_exists_prime_not_isUnit N hg0 hgu
    have huL : IsUnit (bettiLToDpH N p hpN f) := hunit_all p hpN
    have huG : IsUnit (algebraMap Dp[p] DpH[p] (bettiDToDp N p hpN g)) := by
      have hfeq : HahnSeries.single f.order (1 : B(N)) * algebraMap D(N) L(N) g = f :=
        LaurentSeries.single_order_mul_powerSeriesPart f
      rw [← hfeq, map_mul] at huL
      have hu2 : IsUnit (bettiLToDpH N p hpN (algebraMap D(N) L(N) g)) :=
        isUnit_of_mul_isUnit_right huL
      rwa [← RingHom.comp_apply, bettiLToDpH_spec N p hpN] at hu2
    obtain ⟨u, hu⟩ := huG
    obtain ⟨⟨z, ⟨_, k, rfl⟩⟩, hz⟩ :=
      IsLocalization.surj (Submonoid.powers (algebraMap S Dp[p] h)) (u⁻¹ : DpH[p]ˣ).1
    have hprod_loc : algebraMap Dp[p] DpH[p] (bettiDToDp N p hpN g * z) =
        algebraMap Dp[p] DpH[p] (algebraMap S Dp[p] h ^ k) := by
      rw [map_mul, ← hz, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
    have : IsDomain Dp[p] := sec7g_dp_isDomain p
    have halg_inj : Function.Injective (algebraMap Dp[p] DpH[p]) :=
      IsLocalization.injective DpH[p]
        (powers_le_nonZeroDivisors_of_noZeroDivisors (sec7g_dp_h_ne_zero p))
    have hprod : bettiDToDp N p hpN g * z = algebraMap S Dp[p] h ^ k := halg_inj hprod_loc
    obtain ⟨e, he⟩ := exists_apEquiv_adic p
    have he_prod : (e.toRingHom.comp (bettiDToDp N p hpN)) g * e z = PowerSeries.X ^ k := by
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
        map_pow, he h, toAp_h p] using congrArg e hprod
    have hgp0 : PowerSeries.constantCoeff ((e.toRingHom.comp (bettiDToDp N p hpN)) g) ≠ 0 := by
      rw [sec7g_bettiDToDp_const N p hpN e he g]
      exact fun h0 ↦ hg0 (sec7g_bettiToPadicInt_injective N p hpN (h0.trans (map_zero _).symm))
    have hgpu : ¬ IsUnit (PowerSeries.constantCoeff
        ((e.toRingHom.comp (bettiDToDp N p hpN)) g)) := by
      rwa [sec7g_bettiDToDp_const N p hpN e he g]
    exact sec7g_ps_not_unit_of_const_not_unit hgp0 hgpu he_prod

/-- Paper: Complete Proposition A.7.5.10, p. 589. Scalar-multiplication commutativity of `B` and `L = B⸨h⸩`
on `L` (for the `L`-module structure on `L ⊗_B M`). -/
theorem laurent_smulCommClass (N : ℕ+) : SMulCommClass B(N) L(N) L(N) :=
  ⟨fun b x y ↦ by
    change b • (x * y) = x * (b • y)
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]
    ring⟩

section ElementaryDivisorHelpers

private theorem ed_prime_base (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    Prime (p.val : B(N)) := by
  have hp := Nat.prime_iff_prime_int.mp p.property
  have hi := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hd : Disjoint (Submonoid.powers (N.val : ℤ) : Set ℤ)
      (Ideal.span {(p.val : ℤ)} : Set ℤ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    exact hpN (Int.natCast_dvd_natCast.mp
      (hp.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hmem)))
  have hmap := IsLocalization.isPrime_of_isPrime_disjoint _ B(N) _ hi hd
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hmap
  have hinj : Function.Injective (algebraMap ℤ B(N)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors
      (Int.natCast_ne_zero.mpr N.ne_zero))
  have hn := hinj.ne hp.ne_zero
  rw [map_natCast, map_zero] at hn
  exact (Ideal.span_singleton_prime hn).mp hmap

private theorem ed_irreducible_laurent {R : Type} [CommRing R] [IsDomain R]
    (p : ℕ) (hp : Prime (p : R)) : Irreducible (p : LaurentSeries R) := by
  have hc : (p : LaurentSeries R).leadingCoeff = (p : R) := by
    rw [← map_natCast (HahnSeries.C : R →+* LaurentSeries R), HahnSeries.leadingCoeff_eq,
      HahnSeries.order_C, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  refine ⟨fun hu ↦ hp.not_isUnit (hc ▸ HahnSeries.isUnit_iff.mp hu), ?_⟩
  intro a b hab
  rw [hab, HahnSeries.leadingCoeff_mul] at hc
  exact (hp.irreducible.isUnit_or_isUnit hc.symm).imp
    HahnSeries.isUnit_iff.mpr HahnSeries.isUnit_iff.mpr

-- Constant terms detect divisibility between constants. Hence extension to L
-- reflects equality of principal ideals, in particular the Fitting ideals below.
private theorem ed_map_injective (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Function.Injective (Ideal.map (HahnSeries.C : R →+* LaurentSeries R)) := by
  have hd (a b : R) (h : (HahnSeries.C a : LaurentSeries R) ∣ HahnSeries.C b) : a ∣ b := by
    obtain ⟨f, hf⟩ := h
    refine ⟨f.coeff 0, ?_⟩
    have h0 := congrArg (fun z : LaurentSeries R ↦ z.coeff 0) hf
    simpa only [HahnSeries.C_apply, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_zero_mul] using h0
  intro I J hij
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  obtain ⟨b, rfl⟩ := (IsPrincipalIdealRing.principal J).principal
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    Ideal.span_singleton_eq_span_singleton,
    ← dvd_dvd_iff_associated] at hij
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (dvd_dvd_iff_associated.mp ⟨hd _ _ hij.1, hd _ _ hij.2⟩)

private theorem ed_unique (R T U V : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing T] [Algebra R T] [AddCommGroup U] [Module R U] [Module.Finite R U]
    [AddCommGroup V] [Module R V] [Module.Finite R V]
    (hi : Function.Injective (Ideal.map (algebraMap R T)))
    (e : (T ⊗[R] U) ≃ₗ[T] (T ⊗[R] V)) : Nonempty (U ≃ₗ[R] V) := by
  apply Masullo.nonempty_linearEquiv_of_fittingIdeal_eq
  intro k
  apply hi
  rw [← (fittingIdeal_basic_properties.{0,0,0,0} (R := R) (M := U)).2.2.1 T k,
    ← (fittingIdeal_basic_properties.{0,0,0,0} (R := R) (M := V)).2.2.1 T k]
  exact fittingIdeal_eq_of_linearEquiv e k

private def ed_extend (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (r s : ℕ) (q : Fin s → Nat.Primes) (e : Fin s → ℕ) :
    (T ⊗[R] ((Fin r → R) × ∀ k : Fin s, R ⧸ Ideal.span {((q k).val : R) ^ e k})) ≃ₗ[T]
      ((Fin r → T) × ∀ k : Fin s, T ⧸ Ideal.span {((q k).val : T) ^ e k}) := by
  refine TensorProduct.prodRight R T T _ _ ≪≫ₗ LinearEquiv.prodCongr
    (TensorProduct.piRight R T T (fun _ : Fin r ↦ R) ≪≫ₗ
      LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid R T T)
    (TensorProduct.piRight R T T _ ≪≫ₗ LinearEquiv.piCongrRight fun k ↦ ?_)
  refine (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T _).symm.toLinearEquiv ≪≫ₗ
    Submodule.quotEquivOfEq _ _ ?_
  rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

section LaurentAlgebra

-- Use the coefficientwise action in the statement for base change from the constants.
attribute [-instance] HahnSeries.powerSeriesAlgebra

private theorem ed_descent (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type) [AddCommGroup M] [Module (LaurentSeries R) M]
    (r s : ℕ) (q : Fin s → Nat.Primes) (e : Fin s → ℕ)
    (u : M ≃ₗ[LaurentSeries R] ((Fin r → LaurentSeries R) ×
      ∀ k : Fin s, LaurentSeries R ⧸ Ideal.span {((q k).val : LaurentSeries R) ^ e k})) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module R V), Module.Finite R V ∧
      Nonempty (M ≃ₗ[LaurentSeries R] (LaurentSeries R ⊗[R] V)) ∧
      Module.finrank R V = Module.finrank (LaurentSeries R) M := by
  have : FaithfulSMul R (LaurentSeries R) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr HahnSeries.C_injective
  let V := (Fin r → R) × ∀ k : Fin s, R ⧸ Ideal.span {((q k).val : R) ^ e k}
  let v := u ≪≫ₗ (ed_extend R (LaurentSeries R) r s q e).symm
  exact ⟨V, inferInstance, inferInstance, inferInstance, ⟨v⟩,
    (TensorProduct.isBaseChange R V (LaurentSeries R)).finrank_eq.symm.trans v.symm.finrank_eq⟩

private theorem ed_laurent_unique (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (U V : Type) [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [Module.Finite R U] [Module.Finite R V]
    (e : (LaurentSeries R ⊗[R] U) ≃ₗ[LaurentSeries R] (LaurentSeries R ⊗[R] V)) :
    Nonempty (U ≃ₗ[R] V) :=
  ed_unique R (LaurentSeries R) U V (ed_map_injective R) e

end LaurentAlgebra

-- Coprime annihilators force the whole base change of the torsion submodule to vanish.
private theorem ed_vanish {R T M P : Type} [CommRing R] [CommRing T] [IsDomain T]
    [Algebra R T] [Module.Flat R T] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module T P] (u : (T ⊗[R] M) ≃ₗ[T] P)
    (p : ℕ) (hs : ∀ x : Submodule.torsion T P, ∃ k : ℕ, (p : T) ^ k • x = 0)
    (f : R) (hf : algebraMap R T f ≠ 0) (hcop : IsCoprime f (p : R)) (e : ℕ) :
    Subsingleton (T ⊗[R] Submodule.torsionBy R M (f ^ e)) := by
  let K := Submodule.torsionBy R M (f ^ e)
  have hinj : Function.Injective (K.subtype.lTensor T) :=
    Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
  refine subsingleton_of_forall_eq 0 fun z ↦ hinj (u.injective ?_)
  rw [map_zero, map_zero]
  let y := u (K.subtype.lTensor T z)
  have hz : (algebraMap R T f) ^ e • y = 0 := by
    dsimp only [y]
    rw [← map_pow, ← map_smul, algebraMap_smul, ← map_smul]
    suffices (f ^ e) • z = 0 by rw [this, map_zero, map_zero]
    induction z using TensorProduct.inductionOn with
    | tmul t x =>
      have hx : f ^ e • x = 0 := Subtype.ext x.property
      rw [← TensorProduct.tmul_smul, hx, TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  have hy : y ∈ Submodule.torsion T P :=
    ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero e hf)⟩, hz⟩
  obtain ⟨k, hk⟩ := hs ⟨y, hy⟩
  have hk' : (p : T) ^ k • y = 0 := congrArg Subtype.val hk
  have hc := hcop.map (algebraMap R T)
  rw [map_natCast] at hc
  obtain ⟨a, b, hab⟩ := (hc.pow : IsCoprime ((algebraMap R T f) ^ e) ((p : T) ^ k))
  change y = 0
  calc
    y = (1 : T) • y := (one_smul T y).symm
    _ = 0 := by rw [← hab, add_smul, mul_smul, mul_smul, hz, hk', smul_zero, smul_zero, add_zero]

private theorem ed_has_torsion {R M : Type} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] {ι : Type} {r : ℕ} (f : ι → R) (e : ι → ℕ)
    (u : M ≃ₗ[R] ((Fin r → R) × ∀ i, R ⧸ Ideal.span {f i ^ e i}))
    (i : ι) (hi : Irreducible (f i)) (he : e i ≠ 0) :
    Nontrivial (Submodule.torsionBy R M (f i ^ e i)) := by
  classical
  let A := fun j ↦ R ⧸ Ideal.span {f j ^ e j}
  have : Nontrivial (A i) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
    hi.not_isUnit ((isUnit_pow_iff he).mp (Ideal.span_singleton_eq_top.mp h))
  let x : (Fin r → R) × ∀ j, A j := (0, LinearMap.single R A i 1)
  have hx : u.symm x ∈ Submodule.torsionBy R M (f i ^ e i) := by
    rw [Submodule.mem_torsionBy_iff, ← map_smul]
    have h1 : (f i ^ e i) • (1 : A i) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [show (f i ^ e i) • x = 0 from Prod.ext (smul_zero _) (by
      exact (map_smul (LinearMap.single R A i) _ _).symm.trans
        ((congrArg _ h1).trans (map_zero _))), map_zero]
  refine ⟨⟨⟨u.symm x, hx⟩, 0, fun h ↦ ?_⟩⟩
  have h0 : u.symm x = 0 := congrArg Subtype.val h
  have hx0 := congrArg (fun y ↦ (u y).2 i) h0
  simp [x] at hx0

-- The PID structure theorem may include zero cyclic modules. Restrict its index
-- type to the positive exponents before applying the support test.
-- Delete the zero-exponent summands before testing support on each remaining factor.
private theorem ed_decompose (R M : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (N : ℕ+)
    (hs : ∀ (f : R) (_ : Irreducible f) (n : ℕ),
      Nontrivial (Submodule.torsionBy R M (f ^ n)) →
      ∃ p : Nat.Primes, ¬ p.val ∣ N.val ∧ Associated f (p.val : R)) :
    ∃ (r s : ℕ) (q : Fin s → Nat.Primes) (e : Fin s → ℕ),
      (∀ k, ¬ (q k).val ∣ N.val ∧ 1 ≤ e k) ∧
      Nonempty (M ≃ₗ[R] ((Fin r → R) × ∀ k : Fin s, R ⧸ Ideal.span {((q k).val : R) ^ e k})) := by
  classical
  obtain ⟨r, ι, _, f, hf, e, ⟨v⟩⟩ := Module.equiv_free_prod_directSum R M
  let A := fun i ↦ R ⧸ Ideal.span {f i ^ e i}
  let u : M ≃ₗ[R] ((Fin r → R) × ∀ i, A i) := v ≪≫ₗ
    (Finsupp.linearEquivFunOnFinite R R _).prodCongr DFinsupp.linearEquivFunOnFintype
  let J := {i // e i ≠ 0}
  let a : (∀ i, A i) →ₗ[R] (∀ i : J, A i.val) := LinearMap.pi fun i ↦ LinearMap.proj i.val
  have ha : Function.Bijective a := by
    constructor
    · intro x y h
      funext i
      by_cases hi : e i ≠ 0
      · exact congrFun h ⟨i, hi⟩
      · have : Subsingleton (A i) := by
          dsimp only [A]
          rw [not_ne_iff.mp hi, pow_zero, Ideal.span_singleton_one]
          infer_instance
        exact Subsingleton.elim _ _
    · intro y
      refine ⟨fun i ↦ if hi : e i ≠ 0 then y ⟨i, hi⟩ else 0, ?_⟩
      funext i
      exact dite_eq_left i.property
  choose p hp hfp using fun i : J ↦ hs _ (hf i.val) _ (ed_has_torsion f e u i.val (hf _) i.2)
  let b := Fintype.equivFin J
  refine ⟨r, Fintype.card J, fun k ↦ p (b.symm k), fun k ↦ e (b.symm k).val,
    fun k ↦ ⟨hp _, Nat.one_le_iff_ne_zero.mpr (b.symm k).2⟩, ⟨u ≪≫ₗ
      (LinearEquiv.refl _ _).prodCongr (LinearEquiv.ofBijective a ha ≪≫ₗ
        LinearEquiv.piCongrLeft' R (fun i : J ↦ A i.val) b ≪≫ₗ
        LinearEquiv.piCongrRight fun k ↦ ?_)⟩⟩
  exact Submodule.quotEquivOfEq _ _ (by
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow,
      Ideal.span_singleton_eq_span_singleton.mpr (show Associated _ _ from hfp (b.symm k))])

private theorem ed_finite_of_perfect {R : Type} [CommRing R] [IsNoetherianRing R]
    {C : CochainComplex (ModuleCat.{0} R) ℤ} (hC : IsPerfectComplex R C) (i : ℤ) :
    Module.Finite R (C.homology i) := by
  obtain ⟨P, _, _, _, _, hP, ⟨e⟩⟩ := hC
  have := (hP i).1
  have : Module.Finite R (P.cycles i) := Module.Finite.of_injective (P.iCycles i).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have : Module.Finite R (P.homology i) := Module.Finite.of_surjective (P.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let η := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) i
  let u : P.homology i ≅ C.homology i := (η.app P).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫ η.app C
  exact Module.Finite.equiv u.toLinearEquiv

private theorem ed_support (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (hCD : IsBettiComplex g M CD) (i : ℤ)
    (f : L(N)) (hf : Irreducible f) (n : ℕ)
    (hne : Nontrivial (Submodule.torsionBy L(N) (L(N) ⊗[D(N)] CD.homology i) (f ^ n))) :
    ∃ p : Nat.Primes, ¬ p.val ∣ N.val ∧ Associated f (p.val : L(N)) := by
  have : IsDomain B(N) := sec7g_away_isDomain N
  have := (bettiL_pid N).2
  by_contra h
  apply (not_nontrivial_iff_subsingleton.mpr ((bettiL_jointly_faithfully_flat N).2 _ ?_)) hne
  intro p hpN
  let : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
  let : Algebra D(N) DpH[p] := ((algebraMap Dp[p] DpH[p]).comp (bettiDToDp N p hpN)).toAlgebra
  have : IsScalarTower D(N) L(N) DpH[p] := IsScalarTower.of_algebraMap_eq'
    (bettiLToDpH_spec N p hpN).symm
  have : Module.Flat L(N) DpH[p] := (bettiL_jointly_faithfully_flat N).1 p hpN
  have : IsDomain DpH[p] := sec7g_dpH_isDomain p
  have hcop : IsCoprime f (p.val : L(N)) := (hf.isCoprime_or_dvd _).resolve_right fun hd ↦
    h ⟨p, hpN, hf.associated_of_dvd (ed_irreducible_laurent p.val (ed_prime_base N p hpN)) hd⟩
  have hne' : algebraMap L(N) DpH[p] f ≠ 0 :=
    (sec7g_bettiLToDpH_injective N p hpN).ne_iff' (map_zero _ ) |>.mpr hf.ne_zero
  exact ed_vanish (TensorProduct.AlgebraTensorModule.cancelBaseChange D(N) L(N)
    DpH[p] DpH[p] (CD.homology i)) p.val (local_support N g hg hp M CD hCD p hpN i).2.2
      f hne' hcop n

private theorem ed_rat_inj (N : ℕ+) : Function.Injective (bettiToRat N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (N.val : ℤ)) x
  have he : algebraMap ℤ B(N) a = (a : B(N)) := by
    simpa only [Int.cast_id] using map_intCast (algebraMap ℤ B(N)) a
  have ha : (a : ℚ) = 0 := by
    rw [← map_intCast (bettiToRat N), ← he, ← hs, map_mul, hx, zero_mul]
  rw [Int.cast_eq_zero.mp ha, map_zero] at hs
  exact (IsLocalization.map_units B(N) s).mul_left_eq_zero.mp hs

-- A.7.5.2 supplies one perfect representative and comparisons at every precision.
-- The action of h determines the power series action on finite cohomology.
private theorem ed_rank_integral (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (hCD : IsBettiComplex g M CD) (i : ℤ) :
    letI : Smooth g := hg
    letI : Algebra B(N) ℚ := (bettiToRat N).toAlgebra
    Module.Finite D(N) (CD.homology i) ∧ Module.Finite ℚ (ℚ ⊗[B(N)] relDeRhamCoh g i) ∧
      Module.finrank L(N) (L(N) ⊗[D(N)] CD.homology i) =
        Module.finrank ℚ (ℚ ⊗[B(N)] relDeRhamCoh g i) := by
  let : Algebra B(N) ℚ := (bettiToRat N).toAlgebra
  have : IsDomain B(N) := sec7g_away_isDomain N
  have : IsPrincipalIdealRing B(N) := sec7g_away_isPIR N
  have : FaithfulSMul B(N) ℚ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (ed_rat_inj N)
  obtain ⟨K, ⟨hK⟩, hPerf, _, hprec⟩ := betti_perfect N g hg hp M
  have hf := ed_finite_of_perfect hPerf
  have := hf i
  obtain ⟨e⟩ := hCD
  obtain ⟨u⟩ := homology_equiv_of_restriction N (shToBettiD N) (algebraMap S Sh h)
    (sec7g_shToBettiD_h N) CD K i (e ≪≫ hK.symm)
  have : FaithfulSMul D(N) L(N) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsLocalization.injective L(N) (powers_le_nonZeroDivisors_of_noZeroDivisors
      (PowerSeries.X_ne_zero (R := B(N)))))
  refine ⟨Module.Finite.equiv u.symm, ?_⟩
  rw [(TensorProduct.isBaseChange D(N) (CD.homology i) L(N)).finrank_eq, u.finrank_eq]
  apply rank_from_cones (R := B(N)) (V := relDeRhamCoh g i) K i hf
  intro m
  let : Module B(N) ((bettiRed N m K).homology i) := Module.compHom _ (algebraMap B(N) D(N))
  have : IsScalarTower B(N) D(N) ((bettiRed N m K).homology i) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let Qm := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m.val}
  let : Algebra D(N) Qm := (bettiDToRatMod N m).toAlgebra
  have : IsScalarTower B(N) D(N) Qm := bettiDToRatMod_tower N m
  exact ⟨(hprec m i).some.toAddEquiv⟩

/-- Paper: Complete Proposition A.7.5.10, pp. 589–590. Flat base change for relative
de Rham cohomology along the inclusion of the coefficients into their fraction field. -/
private theorem relDeRhamCoh_bettiToRat (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (hp : IsProper g) (i : ℤ) :
    letI : Smooth g := hg
    letI : Smooth (baseChangeToRat g) := baseChangeToRat_smooth g hg
    letI : Algebra B(N) ℚ := (bettiToRat N).toAlgebra
    Nonempty ((ℚ ⊗[B(N)] relDeRhamCoh g i) ≃ₗ[ℚ] relDeRhamCoh (baseChangeToRat g) i) := by
  let : Algebra B(N) ℚ := (bettiToRat N).toAlgebra
  have : IsDomain B(N) := sec7g_away_isDomain N
  have : IsPrincipalIdealRing B(N) := sec7g_away_isPIR N
  have : FaithfulSMul B(N) ℚ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (ed_rat_inj N)
  have : CharZero B(N) := charZero_of_injective_algebraMap
    (IsLocalization.injective B(N) (powers_le_nonZeroDivisors_of_noZeroDivisors
      (Int.natCast_ne_zero.mpr N.ne_zero)))
  have hf : (bettiToRat N).Flat := RingHom.flat_algebraMap_iff.mpr
    (inferInstanceAs (Module.Flat B(N) ℚ))
  -- The generic lemma uses the canonical integer algebra, while the open immersion
  -- instance is stated for the localization algebra.
  have hB (v : ℤ →+* B(N)) : IsOpenImmersion (Spec.map (CommRingCat.ofHom v)) := by
    rw [Subsingleton.elim v (algebraMap ℤ B(N))]
    infer_instance
  have := hB (@algebraMap ℤ B(N) _ _ (Ring.toIntAlgebra B(N)))
  exact GenericFibre.flat_base_change g (bettiToRat N) hf i

end ElementaryDivisorHelpers

/-- Paper: Complete Proposition A.7.5.10, p. 589, `prop:scholze-integral-support`, TeX 7405–7429. Every
torsion elementary divisor of `Hⁱ(C) ⊗_D L` is a power of an ordinary prime `p ∤ N`, up to a
unit of `L`. Consequently `Hⁱ(C) ⊗_D L ≃ M_i ⊗_B L` for a finitely generated `B`-module `M_i`,
unique up to isomorphism, of rank `dim_ℚ Hⁱ_dR(Y_ℚ/ℚ)` (with `Hⁱ_dR(Y_ℚ/ℚ)` finite over `ℚ`). -/
theorem scholze_integral_support (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD) (i : ℤ) :
    let ML := L(N) ⊗[D(N)] CD.homology i
    letI : SMulCommClass B(N) L(N) L(N) := laurent_smulCommClass N
    (∃ (r s : ℕ) (q : Fin s → Nat.Primes) (e : Fin s → ℕ),
      (∀ k, ¬ (q k).val ∣ N.val ∧ 1 ≤ e k) ∧
      Nonempty (ML ≃ₗ[L(N)]
        ((Fin r → L(N)) × ∀ k : Fin s, L(N) ⧸ Ideal.span {((q k).val : L(N)) ^ (e k)}))) ∧
    (∃ (Mi : Type) (_ : AddCommGroup Mi) (_ : Module B(N) Mi),
      Module.Finite B(N) Mi ∧
      Nonempty (ML ≃ₗ[L(N)] (L(N) ⊗[B(N)] Mi)) ∧
      (letI : Smooth (baseChangeToRat g) := baseChangeToRat_smooth g hg
       Module.Finite ℚ (relDeRhamCoh (baseChangeToRat g) i) ∧
       Module.finrank B(N) Mi = Module.finrank ℚ (relDeRhamCoh (baseChangeToRat g) i))) ∧
    ∀ (M₁ M₂ : Type) [AddCommGroup M₁] [Module B(N) M₁] [AddCommGroup M₂] [Module B(N) M₂],
      Module.Finite B(N) M₁ → Module.Finite B(N) M₂ →
      Nonempty ((L(N) ⊗[B(N)] M₁) ≃ₗ[L(N)] (L(N) ⊗[B(N)] M₂)) →
      Nonempty (M₁ ≃ₗ[B(N)] M₂) := by
  have : IsDomain B(N) := sec7g_away_isDomain N
  have : IsPrincipalIdealRing B(N) := sec7g_away_isPIR N
  have := (bettiL_pid N).2
  let : Algebra B(N) ℚ := (bettiToRat N).toAlgebra
  obtain ⟨_, _, hRank⟩ := ed_rank_integral N g hg _hp M CD _hCD i
  let H := L(N) ⊗[D(N)] CD.homology i
  obtain ⟨r, s, q, e, hq, ⟨u⟩⟩ := ed_decompose L(N) H N (ed_support N g hg _hp M CD _hCD i)
  obtain ⟨V, _, _, hV, hv, hr⟩ := ed_descent B(N) H r s q e u
  refine ⟨⟨r, s, q, e, hq, ⟨u⟩⟩, ⟨V, _, _, hV, hv, ?_⟩, ?_⟩
  · obtain ⟨a⟩ := relDeRhamCoh_bettiToRat N g hg _hp i
    exact ⟨Module.Finite.equiv a, hr.trans (hRank.trans a.finrank_eq)⟩
  · intro U W _ _ _ _ hu hw uw
    exact ed_laurent_unique B(N) U W uw.some

end TorsionSupport

end Masullo.ADI.Scholze
