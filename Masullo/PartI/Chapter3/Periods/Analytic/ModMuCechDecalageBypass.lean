module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Basis
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Restricted
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Tower
import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Imports

/-!
# The almost comparison for the fixed-frame tower via reduction modulo μ

Paper: Complete I.3.5.3.1, p. 102. For the local comparison of BMS
Theorem 9.4(iii), p. 70, use the decomposition in Lemma 9.13, pp. 76–77,
and apply the triangle criterion of BhattBMS Lemma 5.14, p. 25.

* `isIso_of_noSimultaneousTorsion` is the general criterion.
* `boundary_iff_weights` gives the uniform lifting argument.
* `frameModMu` verifies the cohomological hypotheses on the source.
* `fixedFrameBypass` only requires completeness of the target and the
  almost comparison modulo p.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
open CategoryTheory Limits DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "α" n:max => (fractionalCharacter c n - 1)

open Ideal PeriodChart EtaleKummerTower KummerTorus EnlargedKummer FrameLift Filter
open scoped TensorProduct

section Characters

private theorem geom_unit {R : Type} [CommRing R] [CharP R p.val] (x : R)
    (m a : ℕ) (hx : x ^ (q^m) = 1) (ha : ¬q ∣ a) :
    IsUnit (∑ j ∈ Finset.range a, x^j) := by
  rw [← isUnit_pow_iff (pow_ne_zero m hp.out.ne_zero), ← iterateFrobenius_def, map_sum]
  have e : iterateFrobenius R q m x = 1 := hx
  simp only [map_pow, e, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact (CharP.isUnit_natCast_iff hp.out).mpr ha

private theorem geom_character (m a : ℕ) (ha : ¬q ∣ a) :
    IsUnit (∑ j ∈ Finset.range a, fractionalCharacter c m ^ j) := by
  rw [WittVector.isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply]
  apply isUnit_of_map_unit (PreTilt.coeff 0)
  simp only [map_sum, map_pow]
  apply geom_unit (p := p) _ m a _ ha
  rw [← map_pow, ← map_pow, fractionalCharacter_pow, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, ← PreTilt.mk_untilt_eq_coeff_zero, c.roots.1, map_one]

private theorem nested {i j : ℕ} (h : i ≤ j) : α j ∣ α i := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    have h' := sub_one_dvd_pow_sub_one (fractionalCharacter c (j+1)) q
    rw [fractionalCharacter_step] at h'
    exact h'.trans ih

/-- Select a largest denominator among the nonzero coordinates. After
division by its Frobenius translate of μ the pivot is a unit. -/
private theorem weightOfDigits {d : ℕ} (m a : Fin d → ℕ)
    (ha : ∀ i, a i ≠ 0 → ¬q ∣ a i)
    (N : Type) [AddCommGroup N] [Module W₀ N] :
    Weight c μ (fun i => (fractionalCharacter c (m i) ^ a i - 1) •
      (LinearMap.id : Module.End W₀ N)) := by
  classical
  let s := Finset.univ.filter (fun i => a i ≠ 0)
  by_cases h : s.Nonempty
  · obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image s m h
    have hd (i : Fin d) : α (m t) ∣ fractionalCharacter c (m i) ^ a i - 1 := by
      by_cases hi : a i = 0
      · rw [hi,pow_zero,sub_self]; exact dvd_zero _
      exact (nested c (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))).trans
        (sub_one_dvd_pow_sub_one _ _)
    choose u hu using hd
    have hn : α (m t) ≠ 0 := by
      intro he
      exact cyclotomicMu_ne c (by rw [← dividedXi_mul c (m t),he,mul_zero])
    have hu' : IsUnit (u t) := by
      have he : u t = ∑ j ∈ Finset.range (a t), fractionalCharacter c (m t) ^ j := by
        apply mul_left_cancel₀ hn
        rw [← hu,mul_comm,geom_sum_mul]
      rw [he]
      exact geom_character c _ _ (ha t (Finset.mem_filter.mp ht).2)
    right
    refine ⟨α (m t),dividedXi c (m t),fun i => u i • LinearMap.id,t,
      (mul_comm _ _).trans (dividedXi_mul c _),fun i j x => smul_comm (u i) (u j) x,
      hu'.smul_bijective,fun i x => ?_⟩
    dsimp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [hu,mul_smul]
  left
  intro i
  have hi : a i = 0 := by
    by_contra hi
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  dsimp only
  rw [hi,pow_zero,sub_self,zero_smul]

end Characters

variable {R : Type} [CommRing R] (F : VerySmallFrame R)
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "w" => towerScalars c b U
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))

private theorem hpIdeal : (q : W₀) ∈ I := Ideal.subset_span (Set.mem_insert ..)

private theorem idealBound : I^3 ≤ Ideal.span {(q : W₀)} ⊔ Ideal.span {μ} := by
  rw [Ideal.span_insert,← frameXi]
  exact cyclotomic_ideal_pow_le c

variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]

local instance frameBypassScalars : Algebra W₀ W := (w).toAlgebra

include F in
/-- Paper: BMS Lemma 9.13, p. 77. The regularity, divided intersection
and p-saturation conditions on the integral lift. -/
public theorem frameCoefficients : DividedCoefficients c M := by
  obtain ⟨ι,⟨e⟩⟩ := frameBasis c F
  exact DividedCoefficients.of_equiv c ((dividedCoefficients_ainf c).restricted c I
    (hpIdeal c) (frameMu c) ⟨3,idealBound c⟩ ι) e

private theorem completeIntegral :
    TauCeti.IsDerivedComplete (Ideal.span {(q : W₀)}) M := by
  have := frameComplete c (R := R)
  exact (TauCeti.IsDerivedComplete.of_isAdicComplete («I» := I) («M» := M)).of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (hpIdeal c))

include F in
/-- Both the integral reduction and the kernel and cokernel coefficients
at all fractional levels are p-regular, separated and free of simultaneous torsion. -/
public theorem frameFactorQuotient (f : W₀) (hf : f ∣ μ) :
    IsSMulRegular (QuotSMulTop f M) (q : W₀) ∧
    IsAdicComplete (Ideal.span {(q : W₀)}) (QuotSMulTop f M) ∧
    NoSimultaneousTorsion c (QuotSMulTop f M) :=
  factorQuotient c (frameCoefficients c F) (completeIntegral c) f hf

private def scalar (z : J) (i : Fin F.d) : Module.End W₀ M :=
  (frameCharacter c F z i - 1) • LinearMap.id

private theorem scalarWeight (z : J) : Weight c μ (scalar c F z) := by
  have he : scalar c F z = fun i => (fractionalCharacter c (denominator q F.d z i + 1) ^
      numerator q F.d z i - 1) • (LinearMap.id : Module.End W₀ M) := by
    funext i
    rw [scalar,frameCharacter_apply]
  rw [he]
  apply weightOfDigits
  intro i hi
  exact (numerator_spec q F.d z i).2.2 (fun h => hi ((numerator_spec q F.d z i).2.1 h))

/-- The twisted generator difference on a single integral or fractional weight. -/
@[expose] public def frameWeightDiff (i : Fin F.d) (z : J) : Module.End W₀ M :=
  frameCharacter c F z i • (frameGamma c F i).toLinearMap - LinearMap.id

private theorem twist_apply (i : Fin F.d) (z : J) (x : M) : frameWeightDiff c F i z x =
    frameCharacter c F z i • frameGamma c F i x - x := by rfl

private theorem twist_action (i : Fin F.d) (z : J) (x : M) :
    towerDiff c b U i (frameExpansion c F (AdicCompletion.of I _ (Finsupp.single z x))) =
      frameExpansion c F (AdicCompletion.of I _ (Finsupp.single z (frameWeightDiff c F i z x))) := by
  rw [frameExpansion_single,frameExpansion_single,towerDiff_apply,map_mul,frameMonomial_action,
    twist_apply,map_sub,map_smul,frameToWitt_action,sub_mul]
  rw [Algebra.smul_def]
  change _ = w (frameCharacter c F z i) * _ * _ - _
  rw [mul_left_comm,← mul_assoc]

private theorem onSeries (i : Fin F.d) (x : W) (z : J) :
    (frameSeries c F (towerDiff c b U i x)).val z =
      frameWeightDiff c F i z ((frameSeries c F x).val z) := by
  classical
  have := frameComplete c (R := R)
  let e := frameExpansion c F
  let P : W →ₗ[W₀] M := (LinearMap.proj z).comp
    ((adicRestrictedSum I J M).subtype.comp (frameSeries c F).toLinearMap)
  have hP (t : J) (y : M) :
      P (e (AdicCompletion.of I _ (Finsupp.single t y))) = if t = z then y else 0 := by
    change (frameSeries c F (frameExpansion c F _)).val z = _
    rw [frameExpansion_single,frameSeries_single]
  obtain ⟨v,rfl⟩ := e.surjective x
  suffices (P.comp (towerDiff c b U i)).comp e.toLinearMap =
      ((frameWeightDiff c F i z).comp P).comp e.toLinearMap from DFunLike.congr_fun this v
  apply prolong_ext (frameIdeal_fg c)
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a l ha hl => rw [map_add,map_add,map_add,ha,hl]
  | single t a =>
    change P (towerDiff c b U i (frameExpansion c F (AdicCompletion.of I _ (Finsupp.single t a)))) =
      frameWeightDiff c F i z (P (e (AdicCompletion.of I _ (Finsupp.single t a))))
    rw [twist_action,hP,hP]
    split
    · subst t; rfl
    · rw [_root_.map_zero]

private theorem onSeriesMod (i : Fin F.d) (x : W) (z : J) :
    ∃ y, (frameSeries c F (towerDiff c b U i x)).val z =
      scalar c F z i ((frameSeries c F x).val z) + μ • y := by
  let v := (frameSeries c F x).val z
  obtain ⟨a,ha⟩ := frameGamma_mod c F i v
  refine ⟨frameCharacter c F z i • a,?_⟩
  rw [onSeries,twist_apply]
  change frameCharacter c F z i • frameGamma c F i v - v =
    (frameCharacter c F z i - 1) • v + μ • (frameCharacter c F z i • a)
  rw [sub_eq_iff_eq_add.mp ha,smul_add,sub_smul (frameCharacter c F z i),one_smul,
    smul_comm μ,add_sub_assoc,add_comm]

private theorem frameBoundary (n : ℕ) (x : (Fin (n+1) ↪o Fin F.d) → W)
    (hx : ∀ j, Boundary μ (differential (towerDiff c b U) n) ((α j)^2 • x)) :
    Boundary μ (differential (towerDiff c b U) n) x := by
  have := frameComplete c (R := R)
  have h := boundary_iff_weights c (frameSeries c F) (towerDiff c b U) (scalar c F)
    (hpIdeal c) (frameMu c) (idealBound c) (frameCoefficients c F)
    (scalarWeight c F) (onSeriesMod c F) n
  apply (h x).mpr
  intro z
  apply (weightSaturation c (frameCoefficients c F) (completeIntegral c) _
    (scalarWeight c F z) n _).1
  intro j
  have hj := (h _).mp (hx j) z
  simp only [Pi.smul_apply,map_smul,Submodule.coe_smul_of_tower] at hj
  exact hj

section Product
local notation "K" => towerKoszul c b U
local notation "E" n:max => (Fin n ↪o Fin (VerySmallFrame.d F))

private def projectCoeff (z : J) : W →ₗ[W₀] M :=
  (LinearMap.proj z).comp ((adicRestrictedSum I J M).subtype.comp (frameSeries c F).toLinearMap)

private theorem projectSurjective (z : J) : Function.Surjective (projectCoeff c F z) := by
  classical
  intro x
  refine ⟨frameToWitt c F x * frameMonomial c F z,?_⟩
  exact (frameSeries_single c F z z x).trans (ite_eq_left rfl)

private theorem projectComm (z : J) (i : Fin F.d) (x : W) :
    projectCoeff c F z (towerDiff c b U i x) = frameWeightDiff c F i z (projectCoeff c F z x) :=
  onSeries c F i x z

/-- The twisted operators on one weight commute by equivariance and surjectivity. -/
public theorem frameWeightCommute (z : J) (i j : Fin F.d) :
    Function.Commute (frameWeightDiff c F i z) (frameWeightDiff c F j z) := by
  intro y
  obtain ⟨x,rfl⟩ := projectSurjective c F z y
  rw [← projectComm,← projectComm,← projectComm,← projectComm,towerDiff_commute c b U i j]

local notation "Y" z:max => koszul (fun i => frameWeightDiff c F i z) (frameWeightCommute c F z)

/-- Paper: BMS Lemma 9.13, pp. 76–77. Cochain projection to the specified weight. -/
public def frameWeightProjection (z : J) : K ⟶ Y z :=
  koszulMap (towerDiff_commute c b U) (frameWeightCommute c F z) (projectCoeff c F z)
    (projectComm c F z)

public theorem frameWeightProjection_apply (z : J) (n : ℕ) (x : E n → W) :
    (frameWeightProjection c F z).f n x = (fun j => (frameSeries c F (x j)).val z) := by rfl

private theorem projectionOnto (z : J) (n : ℕ) :
    Function.Surjective ((frameWeightProjection c F z).f n) := by
  intro x
  choose y hy using fun j => projectSurjective c F z ((show E n → M from x) j)
  exact ⟨y,funext hy⟩

private theorem detectsMu (n : ℕ) (x : (K).X n)
    (hx : ∀ z, ∃ y, μ • y = (frameWeightProjection c F z).f n x) : ∃ y, μ • y = x := by
  choose y hy using hx
  let v (j : E n) (z : J) := (show E n → M from y z) j
  have he (j : E n) (z : J) : μ • v j z = (frameSeries c F ((show E n → W from x) j)).val z :=
    congrFun (hy z) j
  have hv (j : E n) : v j ∈ adicRestrictedSum I J M := by
    intro k
    obtain ⟨l,hl⟩ := (frameCoefficients c F).strict c I (hpIdeal c) (frameMu c)
      ⟨3,idealBound c⟩ k
    filter_upwards [(frameSeries c F ((show E n → W from x) j)).property l] with z hz
    exact hl _ (by rw [he]; exact hz)
  refine ⟨fun j => (frameSeries c F).symm ⟨_,hv j⟩,funext fun j => ?_⟩
  change μ • (frameSeries c F).symm ⟨_,hv j⟩ = _
  apply (frameSeries c F).injective
  rw [map_smul,LinearEquiv.apply_symm_apply]
  exact Subtype.ext (funext (he j))

private theorem liftWeightBoundary (z : J) (n : ℕ) (x : (K).X (n+1))
    (hx : Boundary μ ((Y z).d n (n+1)).hom ((frameWeightProjection c F z).f (n+1) x)) :
    ∃ v, Boundary μ ((K).d n (n+1)).hom v ∧
      (frameWeightProjection c F z).f (n+1) v = (frameWeightProjection c F z).f (n+1) x := by
  obtain ⟨a,y,hy⟩ := hx
  obtain ⟨a,rfl⟩ := projectionOnto c F z n a
  obtain ⟨y,rfl⟩ := projectionOnto c F z (n+1) y
  let v := (K).d n (n+1) a + μ • y
  have hv : (frameWeightProjection c F z).f (n+1) v =
      (frameWeightProjection c F z).f (n+1) x := by
    dsimp only [v]
    rw [map_add,map_smul,← ModuleCat.comp_apply,← (frameWeightProjection c F z).comm]
    exact hy.symm
  exact ⟨v,⟨a,y,rfl⟩,hv⟩

private theorem projectScalarBoundary (z : J) (n : ℕ) (x v : (K).X (n+1))
    (hv : (frameWeightProjection c F z).f (n+1) v = (frameWeightProjection c F z).f (n+1) x)
    (hb : Boundary μ (differential (scalar c F z) n)
      (fun j => (frameSeries c F ((show E (n+1) → W from v) j)).val z)) :
    Boundary μ (differential (scalar c F z) n)
      (fun j => (frameSeries c F ((show E (n+1) → W from x) j)).val z) := by
  have he := congrArg (fun u : (Y z).X (n+1) => Boundary μ (differential (scalar c F z) n) u) hv
  exact he.mp hb

private theorem detectsBoundaries (n : ℕ) (x : (K).X (n+1))
    (hx : ∀ z, Boundary μ ((Y z).d n (n+1)).hom ((frameWeightProjection c F z).f (n+1) x)) :
    Boundary μ ((K).d n (n+1)).hom x := by
  have := frameComplete c (R := R)
  have h := boundary_iff_weights c (frameSeries c F) (towerDiff c b U) (scalar c F)
    (hpIdeal c) (frameMu c) (idealBound c) (frameCoefficients c F)
    (scalarWeight c F) (onSeriesMod c F) n
  have hd : ((K).d n (n+1)).hom = differential (towerDiff c b U) n := by
    simp only [towerKoszul,koszul,CochainComplex.of_d,ModuleCat.hom_ofHom]
    rfl
  rw [hd]
  apply (h x).mpr
  intro z
  obtain ⟨v,hb,hv⟩ := liftWeightBoundary c F z n x (hx z)
  rw [hd] at hb
  exact projectScalarBoundary c F z n x v hv ((h _).mp hb z)

/-- Paper: BMS Lemma 9.13, pp. 76–77. The maps to all individual weights
are jointly injective on cohomology of the derived reduction modulo μ. -/
public theorem frameWeightInjective (i : ℤ) :
    Function.Injective (fun x : (koszulModObj μ ((K).extend ComplexShape.embeddingUpNat)).homology i =>
      fun z => HomologicalComplex.homologyMap ((koszulModComplex μ).map
        (HomologicalComplex.extendMap (frameWeightProjection c F z) ComplexShape.embeddingUpNat)) i x) := by
  have hm := DividedCoefficients.of_equiv c ((frameCoefficients c F).restricted c I
    (hpIdeal c) (frameMu c) ⟨3,idealBound c⟩ J) (frameSeries c F)
  exact injectiveOnReduction c K (fun z => Y z) (frameWeightProjection c F)
    (fun _ _ _ h => funext fun j => hm.regular (congrFun h j)) (detectsMu c F)
    (detectsBoundaries c F) i

end Product

local notation "C₀" =>
  Q.obj (HomologicalComplex.extend (continuousCochains c b U) ComplexShape.embeddingUpNat)

/-- Paper: Complete I.3.5.3.1, p. 102, BMS Theorem 9.4(iii).
The fixed-frame continuous cochains are derived p-complete and their
derived reduction modulo μ has no simultaneous torsion in any degree. -/
public theorem frameModMu :
    completeCohomology (q : W₀) C₀ ∧
      ∀ i, NoSimultaneousTorsion c ((modHomology μ i).obj C₀) := by
  have hd : TauCeti.IsDerivedComplete (Ideal.span {(q : W₀)}) W :=
    (frameDerived c F).2.of_le ((Ideal.span_singleton_le_iff_mem _).mpr (hpIdeal c))
  have hm := DividedCoefficients.of_equiv c ((frameCoefficients c F).restricted c I
    (hpIdeal c) (frameMu c) ⟨3,idealBound c⟩ J) (frameSeries c F)
  have := (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
    (towerCochainMap_quasiIso c b U)
  let e := asIso (Q.map (HomologicalComplex.extendMap (towerCochainMap c b U)
    ComplexShape.embeddingUpNat))
  exact ofKoszulModel c (towerDiff c b U) (towerDiff_commute c b U) hm hd (frameBoundary c F) C₀ e

/-- Paper: Complete I.3.5.3.1, p. 102. On the fixed-frame Kummer tower
an almost comparison modulo p with a derived p-complete target becomes
an isomorphism under Lη_μ, by BhattBMS Lemma 5.14 and Example 5.15. -/
public theorem fixedFrameBypass {D : DerivedCategory (ModuleCat W₀)} (g : C₀ ⟶ D)
    (hD : completeCohomology (q : W₀) D) (ha : AlmostModPrime c g) :
    IsIso ((moduleLEta μ).map g) :=
  isIso_of_noSimultaneousTorsion c g (frameModMu c F).1 hD ha (frameModMu c F).2

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
