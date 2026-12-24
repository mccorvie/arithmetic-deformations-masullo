module

public import Masullo.PartIV.Chapter1.LargeGenericLocus_Annuli
public import Masullo.PartIV.Chapter1.LocalChartTower
import Masullo.PartIV.Chapter1.LargeGenericLocus_Local_Imports

/-! Specialization by iteration and extension on the mixed punctures of Complete IV.1.5.2.1. -/

public section
noncomputable section

namespace Masullo.PartIV.Chapter1.LargeComparison

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped nonZeroDivisors TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

open LargeGenericTest

variable {S : Transport M} {w z : HeightOneSpectrum (𝓞 H)} {ρ : ℝ}

/-- A mixed test has a unique finite centre as soon as it is nonempty. -/
theorem centre (W : LocalTestOverX M w) {t : W.test.carrier}
    (x : RankOneSpectrum W.test t ρ) (b : 𝓞 H) :
    b ∈ w.asIdeal ↔ x.seminorm (W.test.algebraMapB b) < 1 := by
  constructor
  · intro hb
    rw [← w.under_maximalIdeal_adicCompletionIntegers (K := H)] at hb
    let i := algebraMap (𝓞 H) (w.adicCompletionIntegers H)
    have hb' : i b ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) := hb
    have ht : IsTopologicallyNilpotent (i b) := by
      intro S hS
      obtain ⟨n, hn⟩ := w.exists_maximalIdeal_pow_subset_of_mem_nhds (K := H) hS
      exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop n).mono fun k hk ↦
        hn (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hb' k)))
    have hnil : IsTopologicallyNilpotent (W.test.algebraMapB b) :=
      (show W.integral.toV (i b) = W.test.algebraMapB b from RingHom.congr_fun W.integral.commutes b) ▸
        ht.map W.integral.continuous_toV
    have h : Filter.Tendsto (fun n : ℕ ↦ x.seminorm (W.test.algebraMapB b) ^ n)
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, map_zero, map_pow] using
        (x.continuous_seminorm.tendsto 0).comp hnil
    obtain ⟨n, hn⟩ := (h.eventually_mem (Iio_mem_nhds zero_lt_one)).exists
    exact lt_of_not_ge fun he ↦ (not_lt_of_ge (one_le_pow₀ he)) hn

  · intro hb
    by_contra hn
    let k := algebraMap (𝓞 H) (w.adicCompletion H)
    have hv : Valued.v (k b) = 1 :=
      (w.valuedAdicCompletion_eq_valuation (K := H) b).trans
        ((w.valuation_le_one (K := H) b).antisymm
          (not_lt.mp (mt (w.valuation_lt_one_iff_mem (K := H) b).mp hn)))
    have h0 : k b ≠ 0 := fun hz ↦ zero_ne_one ((map_zero Valued.v).symm.trans (hz ▸ hv))
    have hp := x.le_one_on_plus _ (W.toK_map_plus (k b)⁻¹ (by rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv, inv_one]))
    have he : W.toK (k b) = W.test.algebraMapB b := RingHom.congr_fun W.toK_comp_algebraMapB b
    rw [← he] at hb
    have h := mul_le_of_le_one_right (apply_nonneg x.seminorm (W.toK (k b))) hp
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one] at h
    exact hb.not_ge h

private theorem same_place (W : LocalTestOverX M w) (Z : LocalTestOverX M z)
    (p : W.toTestOverX ⟶ Z.toTestOverX) (hn : Nontrivial Z.test.carrier) : w = z := by
  let Q : LocalTestOverX M w :=
    ⟨Z.toTestOverX, p.hom.toRingHom.comp W.toK, p.hom.continuous_toRingHom.comp W.continuous_toK,
      fun b hb ↦ p.hom.map_mem_plus _ (W.toK_map_plus b hb),
      by rw [RingHom.comp_assoc, W.toK_comp_algebraMapB, p.hom.commutes]⟩
  obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := Z.test.carrier)
  have : Nonempty (RankOneSpectrum Z.test t (1/2)) := by
    by_contra! h
    have hz := (normalizedSpectralNorm_spec Z.test t ht.isUnit ht.isTopologicallyNilpotent
      (1/2) (by norm_num) (by norm_num)).2.2.2.2.2.2.1 1
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  obtain ⟨x⟩ := this
  exact HeightOneSpectrum.ext (SetLike.ext fun b ↦ (centre Q x b).trans (centre Z x b).symm)

private def asLocal {W Z : LocalTestOverX M w} (p : W.toTestOverX ⟶ Z.toTestOverX) :
    LocalTestOverX.Hom W Z := by
  refine ⟨p, ?_⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors (w.adicCompletionIntegers H))
  have he := (w.denseRange_algebraMap_adicCompletionIntegers (K := H)).equalizer
    (p.hom.continuous_toRingHom.comp W.integral.continuous_toV) Z.integral.continuous_toV
    (funext fun b ↦ (congrArg p.hom.toRingHom (RingHom.congr_fun W.integral.commutes b)).trans
      ((RingHom.congr_fun p.hom.commutes b).trans (RingHom.congr_fun Z.integral.commutes b).symm))
  exact RingHom.ext (congrFun he)

private theorem scalar_commute (U : LargeGenericTest M) (a b : Fˣ)
    (f : ((U.scalar a).scalar b).toTestOverX ⟶ ((U.scalar b).scalar a).toTestOverX)
    (hf : f.hom = 𝟙 U.test) (x : S.I ((U.scalar a).scalar b)) :
    S.act U a (S.act (U.scalar a) b x) =
      S.act U b (S.act (U.scalar b) a (S.pull f x)) := by
  let i := scalarEndoMulIso M b a U.toTestOverX
  let y := S.pull (U := (U.scalar a).scalar b) (V := U.scalar (b*a)) i.inv x
  have h : S.pull (V := (U.scalar a).scalar b) i.hom y = x := by
    dsimp only [y]
    erw [S.comp, i.inv_hom_id, S.id]
  have hm (c : Fˣ) (hc : c = a*b) (z : S.I (U.scalar c))
      (j : (U.scalar c).toTestOverX ⟶ ((U.scalar b).scalar a).toTestOverX)
      (hj : j.hom = 𝟙 U.test) :
      S.act U c z = S.act U b (S.act (U.scalar b) a (S.pull j z)) := by
    subst c
    rw [show j = (scalarEndoMulIso M a b U.toTestOverX).hom from TestOverX.Hom.ext hj]
    exact S.mul U a b z
  have h' := hm (b*a) (mul_comm b a) y (i.hom ≫ f) (by
    change 𝟙 U.test ≫ f.hom = _
    rw [Category.id_comp, hf])
  rw [S.mul] at h'
  erw [← S.comp (V := (U.scalar a).scalar b), h] at h'
  exact h'

namespace Boundary

variable (E : Boundary S) {p : ℕ} {hp : p.Prime} {hw : (p : 𝓞 H) ∈ w.asIdeal}
  {W : InvertibleLogTest M w} {h₀ : 0 < ρ} {h₁ : ρ < 1}

/-- Being the eventual value after transporting the lifts back by the scalar action. -/
private def Stable (p : ℕ) (hp : p.Prime) (hw : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (x : S.I (ofLocal W.toLocalTestOverX)) : Prop :=
  ∀ᶠ i in cofinite, E.At (pIterationFamily M w p hp hw W ρ h₀ h₁)
    (fun _ ↦ (ofLocal W.toLocalTestOverX).inverts) i
    ((S.act (ofLocal W.toLocalTestOverX) (pUnit F p hp ^ i)).symm x)

private theorem act_step (U : LargeGenericTest M) (a b c : Fˣ) (hc : c = a*b)
    (f : (U.scalar c).toTestOverX ⟶ ((U.scalar b).scalar a).toTestOverX)
    (hf : f.hom = 𝟙 U.test) (x : S.I (U.scalar c)) :
    S.act U c x = S.act U b (S.act (U.scalar b) a (S.pull f x)) := by
  subst c
  rw [show f = (scalarEndoMulIso M a b U.toTestOverX).hom from TestOverX.Hom.ext hf]
  exact S.mul U a b x

private theorem stationary (hp : p.Prime) (hw : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    ∃ x, E.Stable p hp hw W ρ h₀ h₁ x := by
  let U := ofLocal W.toLocalTestOverX
  let a := pUnit F p hp
  let B := pIterationFamily M w p hp hw W ρ h₀ h₁
  let h : Inverts B := fun _ ↦ U.inverts
  let ht : Inverts (B.tail 1) := fun _ ↦ U.inverts
  let f (i : ℕ) : (B.tail 1).member i ⟶ (scalarEndo M a).obj (B.member i) :=
    ⟨𝟙 W.test, by
      erw [PuncturedTowerPoint.map_id]
      change a ^ (i+1) • W.pt = a • (a^i • W.pt)
      rw [pow_succ', mul_smul]⟩
  obtain ⟨hf, hb, hs⟩ := pIterationShiftFamilyHom_spec M w p hp hw W ρ h₀ h₁
  have htend : Tendsto (fun i ↦ i+1) cofinite cofinite := Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat 1
  have hm := E.map h ht _ htend (fun i ↦ 𝟙 (B.member (i+1)))
  have ha := E.translate ht h a (pIterationShiftFamilyHom M w p hp hw W ρ h₀ h₁)
    hs hb f (fun i ↦ (hf i).symm) (fun _ ↦ Function.injective_id)
  let R (i : ℕ) (x : S.I U) := E.At B h i ((S.act U (a^i)).symm x)
  have step : ∀ᶠ i in cofinite, ∀ x, R (i+1) x → R i x := by
    filter_upwards [hm, ha] with i hi hj x hx
    let z := (S.act U (a^(i+1))).symm x
    have hh := hi z hx
    erw [S.id] at hh
    have he : S.act (U.scalar (a^i)) a (S.pull (f i) z) = (S.act U (a^i)).symm x :=
      (S.act U (a^i)).eq_symm_apply.mpr ((act_step U a (a^i) _ (pow_succ' a i) (f i) rfl z).symm.trans
        ((S.act U (a^(i+1))).apply_symm_apply x))
    dsimp only [R]
    erw [← he]
    exact hj z hh
  have hd : ∀ᶠ i in cofinite, ∃! x, R i x := by
    filter_upwards [E.defined h] with i hi
    obtain ⟨y, hy, hu⟩ := hi
    refine ⟨S.act U (a^i) y, ?_, fun z hz ↦ (S.act U (a^i)).symm.injective ?_⟩
    · dsimp only [R]
      erw [Equiv.symm_apply_apply]
      exact hy
    · erw [Equiv.symm_apply_apply]
      exact hu _ hz
  have he := step.and hd
  rw [Nat.cofinite_eq_atTop] at he
  obtain ⟨n, hn⟩ := eventually_atTop.mp he
  obtain ⟨x, hx, _⟩ := (hn n le_rfl).2
  refine ⟨x, ?_⟩
  change ∀ᶠ i in cofinite, R i x
  rw [Nat.cofinite_eq_atTop]
  refine eventually_atTop.mpr ⟨n, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hx
  | succ i hi ih =>
    obtain ⟨y, hy, _⟩ := (hn (i+1) (by omega)).2
    exact (hn i hi).2.unique ((hn i hi).1 y hy) ih ▸ hy

private theorem stable_map {V : InvertibleLogTest M w} {σ : ℝ} {g₀ : 0 < σ} {g₁ : σ < 1}
    (f : W.toTestOverX ⟶ V.toTestOverX)
    {x : S.I (ofLocal W.toLocalTestOverX)} {y : S.I (ofLocal V.toLocalTestOverX)}
    (hx : E.Stable p hp hw W ρ h₀ h₁ x) (hy : E.Stable p hp hw V σ g₀ g₁ y) :
    S.pull f x = y := by
  let A := pIterationFamily M w p hp hw W ρ h₀ h₁
  let B := pIterationFamily M w p hp hw V σ g₀ g₁
  let U := ofLocal W.toLocalTestOverX
  let Z := ofLocal V.toLocalTestOverX
  let ha : Inverts A := fun _ ↦ U.inverts
  let hb : Inverts B := fun _ ↦ Z.inverts
  have hm := E.map ha hb id tendsto_id (fun i ↦ scalarEndoMap M (pUnit F p hp ^ i) f)
  obtain ⟨i, hi, hj, hk, hl⟩ := (hm.and ((E.defined hb).and (hx.and hy))).exists
  let a := pUnit F p hp ^ i
  let r := (S.act U a).symm x
  have he := hj.unique (hi r hk) hl
  exact (congrArg (S.pull (U := U) (V := Z) f) ((S.act U a).apply_symm_apply x).symm).trans
    ((S.natural (U := U) (V := Z) f a r).trans
      ((congrArg (S.act Z a) he).trans ((S.act Z a).apply_symm_apply y)))

private theorem stable_act (a : Fˣ)
    {x : S.I (ofLocal W.toLocalTestOverX)} {y : S.I (ofLocal (W.scalarAct a).toLocalTestOverX)}
    (hx : E.Stable p hp hw W ρ h₀ h₁ x) (hy : E.Stable p hp hw (W.scalarAct a) ρ h₀ h₁ y) :
    S.act (ofLocal W.toLocalTestOverX) a y = x := by
  let A := pIterationFamily M w p hp hw (W.scalarAct a) ρ h₀ h₁
  let B := pIterationFamily M w p hp hw W ρ h₀ h₁
  let U := ofLocal W.toLocalTestOverX
  let ha : Inverts A := fun _ ↦ U.inverts
  let hb : Inverts B := fun _ ↦ U.inverts
  let f (i : ℕ) : A.member i ⟶ (scalarEndo M a).obj (B.member i) :=
    ⟨𝟙 W.test, by
      erw [PuncturedTowerPoint.map_id]
      change pUnit F p hp ^ i • (a • W.pt) = a • (pUnit F p hp ^ i • W.pt)
      rw [← mul_smul, mul_comm, mul_smul]⟩
  obtain ⟨hf, hφ, hs⟩ := pIterationScalarFamilyHom_spec M w p hp hw W a ρ h₀ h₁
  have hm := E.translate ha hb a (pIterationScalarFamilyHom M w p hp hw W a ρ h₀ h₁)
    hs hφ f (fun i ↦ (hf i).symm) (fun _ ↦ Function.injective_id)
  obtain ⟨i, hi, hj, hk, hl⟩ := (hm.and ((E.defined hb).and (hx.and hy))).exists
  let b := pUnit F p hp ^ i
  let r := (S.act (U.scalar a) b).symm y
  have he := hj.unique (hi r hl) hk
  exact (congrArg (S.act U a) ((S.act (U.scalar a) b).apply_symm_apply y).symm).trans
    ((scalar_commute U a b (f i) rfl r).trans
      ((congrArg (S.act U b) he).trans ((S.act U b).apply_symm_apply x)))

private theorem char_mem (w : HeightOneSpectrum (𝓞 H)) : (residueChar w : 𝓞 H) ∈ w.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero (𝓞 H ⧸ w.asIdeal) (residueChar w)

private def logIso (W : InvertibleLogTest M w) : S.I (ofLocal W.toLocalTestOverX) :=
  (E.stationary (residueChar_prime w) (char_mem w) W (ρ := 1/2) (by norm_num) (by norm_num)).choose

private theorem logIso_spec (W : InvertibleLogTest M w) :
    E.Stable (residueChar w) (residueChar_prime w) (char_mem w) W (1/2)
      (by norm_num) (by norm_num) (E.logIso W) :=
  (E.stationary (residueChar_prime w) (char_mem w) W (ρ := 1/2) (by norm_num) (by norm_num)).choose_spec

private theorem logIso_stable (v : ChartPlace H) (W : InvertibleLogTest M v.w)
    (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    E.Stable v.p v.prime v.above W ρ h₀ h₁ (E.logIso W) := by
  have hp : (v.p : 𝓞 H ⧸ v.w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.w.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr v.above
  have he := (Nat.prime_dvd_prime_iff_eq (residueChar_prime v.w) v.prime).mp
    ((CharP.cast_eq_zero_iff _ (residueChar v.w) v.p).mp hp)
  obtain ⟨x, hx⟩ := E.stationary (residueChar_prime v.w) (char_mem v.w) W h₀ h₁
  have hg := E.stable_map (𝟙 W.toTestOverX) (E.logIso_spec W) hx
  erw [S.id] at hg
  have changePrime (p : ℕ) (hp : p.Prime) (hw : (p : 𝓞 H) ∈ v.w.asIdeal)
      (e : residueChar v.w = p) : E.Stable p hp hw W ρ h₀ h₁ (E.logIso W) := by
    subst p
    exact hg.symm ▸ hx
  exact changePrime _ _ _ he

end Boundary

/-- The mixed locus as a predicate on the larger tests. -/
@[expose] def Mixed (U : LargeGenericTest M) : Prop :=
  ∃ (w : HeightOneSpectrum (𝓞 H)) (W : LocalTestOverX M w), W.toTestOverX = U.toTestOverX

/-- The open where the logarithm is a unit on a nonempty local test. -/
@[expose] def Log (U : LargeGenericTest M) : Prop :=
  ∃ (w : HeightOneSpectrum (𝓞 H)) (W : InvertibleLogTest M w), W.toTestOverX = U.toTestOverX

/-- A compatible choice of sections on a locus of tests. -/
structure Section (S : Transport M) (P : LargeGenericTest M → Prop) where
  val : ∀ U, P U → S.I U
  natural : ∀ {U V} (hu : P U) (hv : P V) (p : U.toTestOverX ⟶ V.toTestOverX),
    S.pull p (val U hu) = val V hv
  scalar : ∀ U (a : Fˣ) (hu : P U) (hv : P (U.scalar a)),
    S.act U a (val (U.scalar a) hv) = val U hu

private theorem eq_test {U V : LargeGenericTest M} (e : U.toTestOverX = V.toTestOverX) : U = V := by
  cases U
  cases V
  cases e
  rfl

private theorem glue (R : ∀ U, Nonempty (Rep S U))
    (X : HeightOneSpectrum (𝓞 H) → Type (u+1)) (j : ∀ {w}, X w → LocalTestOverX M w)
    (k : ∀ {w} (x : X w), S.I (ofLocal (j x)))
    (nat : ∀ {w} (x y : X w) (p : (j x).toTestOverX ⟶ (j y).toTestOverX),
      S.pull p (k x) = k y) :
    let P := fun U : LargeGenericTest M ↦ ∃ w, ∃ x : X w, (j x).toTestOverX = U.toTestOverX
    ∃ f : ∀ U, P U → S.I U,
      (∀ {U V} (hu : P U) (hv : P V) (p : U.toTestOverX ⟶ V.toTestOverX),
        S.pull p (f U hu) = f V hv) ∧
      ∀ {w} (x : X w), f (ofLocal (j x)) ⟨w, x, rfl⟩ = k x := by
  intro P
  have all {v w} (x : X v) (y : X w) (p : (j x).toTestOverX ⟶ (j y).toTestOverX) :
      S.pull p (k x) = k y := by
    rcases subsingleton_or_nontrivial (j y).test.carrier with h | h
    · exact (empty_value (R (ofLocal (j y))).some h).unique trivial trivial
    obtain rfl := same_place (j x) (j y) p h
    exact nat x y p
  have pick (U : LargeGenericTest M) (h : P U) :
      ∃ r : S.I U, ∀ w (x : X w) (p : (j x).toTestOverX ⟶ U.toTestOverX),
        S.pull p (k x) = r := by
    obtain ⟨w, x, hx⟩ := h
    obtain rfl : U = ofLocal (j x) := eq_test hx.symm
    exact ⟨k x, fun _ y p ↦ all y x p⟩
  choose f hf using pick
  have he {w} (x : X w) : f (ofLocal (j x)) ⟨w,x,rfl⟩ = k x :=
    (hf _ ⟨w,x,rfl⟩ w x (𝟙 _)).symm.trans (S.id _)
  refine ⟨f, ?_, he⟩
  intro U V hu hv p
  obtain ⟨w, x, hx⟩ := hu
  obtain rfl : U = ofLocal (j x) := eq_test hx.symm
  rw [he]
  exact hf _ hv w x p

/-- Paper: Complete IV.1.3.2, p. 385. A single natural and equivariant choice
on the log-unit locus, normalized at every place and every radius. -/
theorem Boundary.specialize (E : Boundary S) (R : ∀ U, Nonempty (Rep S U)) :
    ∃ f : Section S Log,
      ∀ (v : ChartPlace H) (W : InvertibleLogTest M v.w) (ρ : ℝ) (h₀ : 0 < ρ) (h₁ : ρ < 1),
      let A := pIterationFamily M v.w v.p v.prime v.above W ρ h₀ h₁
      let h : Inverts A := fun _ ↦ (ofLocal W.toLocalTestOverX).inverts
      ∀ᶠ i in cofinite, E.At A h i (f.val (member A h i)
        ⟨v.w, W.scalarAct (pUnit F v.p v.prime ^ i), rfl⟩) := by
  obtain ⟨k, hn, he⟩ := glue R (InvertibleLogTest M) (fun x ↦ x.toLocalTestOverX)
    (fun x ↦ E.logIso x) (fun x y p ↦ E.stable_map p (E.logIso_spec x) (E.logIso_spec y))
  have hact (U : LargeGenericTest M) (a : Fˣ) (h : Log U) (h' : Log (U.scalar a)) :
      S.act U a (k (U.scalar a) h') = k U h := by
    obtain ⟨w, x, hx⟩ := h
    obtain rfl : U = ofLocal x.toLocalTestOverX := eq_test hx.symm
    exact (congrArg (S.act _ a) (he (x.scalarAct a))).trans
      ((E.stable_act a (E.logIso_spec x) (E.logIso_spec (x.scalarAct a))).trans (he x).symm)
  refine ⟨⟨k, hn, hact⟩, ?_⟩
  intro v W r h₀ h₁ A h
  filter_upwards [E.logIso_stable v W h₀ h₁] with i hi
  let U := ofLocal W.toLocalTestOverX
  let a := pUnit F v.p v.prime ^ i
  have hg := (S.act U a).eq_symm_apply.mpr
    ((hact U a ⟨_, W, rfl⟩ ⟨_, W.scalarAct a, rfl⟩).trans (he W))
  exact (congrArg (E.At A h i) hg).mpr hi

private theorem mixed_val (R : ∀ U, Nonempty (Rep S U)) (L : Section S Log)
    (W : LocalTestOverX M w) (h : IsUnit (evalIdealLog W (W.pt.coord 1))) :
    ∃ x : S.I (ofLocal W), ∀ hn : Nontrivial W.test.carrier,
      x = L.val (ofLocal W) ⟨w, ⟨W, hn, h⟩, rfl⟩ := by
  rcases subsingleton_or_nontrivial W.test.carrier with hn | hn
  · obtain ⟨x, _⟩ := (empty_value (R (ofLocal W)).some hn).exists
    exact ⟨x, fun hc ↦ False.elim ((not_nontrivial_iff_subsingleton.mpr hn) hc)⟩
  exact ⟨L.val _ ⟨w, ⟨W, hn, h⟩, rfl⟩, fun _ ↦ rfl⟩

private def logSection (R : ∀ U, Nonempty (Rep S U)) (L : Section S Log)
    (w : HeightOneSpectrum (𝓞 H)) : OpenSection S w where
  val W h := (mixed_val R L W h).choose
  natural {W Z} p hw hz := by
    rcases subsingleton_or_nontrivial Z.test.carrier with hn | hn
    · exact (empty_value (R (ofLocal Z)).some hn).unique trivial trivial
    rw [(mixed_val R L W hw).choose_spec p.hom.toRingHom.domain_nontrivial,
      (mixed_val R L Z hz).choose_spec hn]
    exact L.natural (U := ofLocal W) (V := ofLocal Z) _ _ p.toHom

private theorem extend_act (R : ∀ U, Nonempty (Rep S U)) (L : Section S Log)
    (k : ∀ W : LocalTestOverX M w, S.I (ofLocal W))
    (hk : (logSection R L w).Extends k) (a : Fˣ) :
    (logSection R L w).Extends (fun W ↦ S.act (ofLocal W) a (k (W.scalarAct a))) := by
  have nat {W Z : LocalTestOverX M w} (p : LocalTestOverX.Hom W Z) :
      S.pull p.toHom (S.act (ofLocal W) a (k (W.scalarAct a))) =
        S.act (ofLocal Z) a (k (Z.scalarAct a)) :=
    (S.natural (U := ofLocal W) (V := ofLocal Z) p.toHom a _).trans
      (congrArg (S.act (ofLocal Z) a)
        (hk.2 (W := W.scalarAct a) (Z := Z.scalarAct a) ⟨scalarEndoMap M a p.toHom, p.comm_toK⟩))
  refine ⟨?_, nat⟩
  intro W Z p hz
  refine (nat p).trans ?_
  rcases subsingleton_or_nontrivial Z.test.carrier with hn | hn
  · exact (empty_value (R (ofLocal Z)).some hn).unique trivial trivial
  let X : InvertibleLogTest M w := ⟨Z, hn, hz⟩
  let Y := X.scalarAct a
  have he := (S.id (k Y.toLocalTestOverX)).symm.trans
    (hk.1 Y.toLocalTestOverX Y.toLocalTestOverX (𝟙 Y.toLocalTestOverX) Y.isUnit_log_h)
  exact (congrArg (S.act (ofLocal Z) a)
    (he.trans ((mixed_val R L _ Y.isUnit_log_h).choose_spec Y.nontrivial))).trans
    ((L.scalar (ofLocal Z) a ⟨w,X,rfl⟩ ⟨w,Y,rfl⟩).trans
      ((mixed_val R L Z hz).choose_spec hn).symm)

/-- Paper: Complete Lemma IV.1.4.2.1, pp. 386–387. Uniqueness on each mixed
puncture makes the extensions equivariant and independent of local presentations. -/
theorem extend (R : ∀ U, Nonempty (Rep S U)) (L : Section S Log) :
    ∃ f : Section S Mixed, ∀ U (h : Log U) (h' : Mixed U), f.val U h' = L.val U h := by
  choose k hk using fun w ↦ ((logSection R L w).extend R).exists
  obtain ⟨f, hf, he⟩ := glue R (LocalTestOverX M) (fun W ↦ W)
    (fun {w} W ↦ k w W) (fun {w} W Z p ↦ (hk w).2 (asLocal (W := W) (Z := Z) p))
  refine ⟨⟨f, hf, ?_⟩, ?_⟩
  · intro U a hu hv
    obtain ⟨w, W, hw⟩ := hu
    obtain rfl : U = ofLocal W := eq_test hw.symm
    have eq := ((logSection R L w).extend R).unique (extend_act R L (k w) (hk w) a) (hk w)
    exact (congrArg (S.act _ a) (he (W.scalarAct a))).trans ((congrFun eq W).trans (he W).symm)
  · intro U h h'
    obtain ⟨w, W, hw⟩ := h
    obtain rfl : U = ofLocal W.toLocalTestOverX := eq_test hw.symm
    have eq := (S.id (k w W.toLocalTestOverX)).symm.trans
      ((hk w).1 W.toLocalTestOverX W.toLocalTestOverX (𝟙 W.toLocalTestOverX) W.isUnit_log_h)
    exact (he W.toLocalTestOverX).trans
      (eq.trans ((mixed_val R L _ W.isUnit_log_h).choose_spec W.nontrivial))

end Masullo.PartIV.Chapter1.LargeComparison
