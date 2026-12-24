module

public import Masullo.PartIV.Chapter1.LargeGenericLocus_Local
public import Masullo.PartIV.Chapter1.LocalCharts
import Masullo.PartIV.Chapter1.LargeGenericLocus_Branches_Imports

/-! Comparisons along families of fields in Complete IV.1.5.2.1. -/

public section
noncomputable section

namespace Masullo.PartIV.Chapter1.LargeComparison

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped nonZeroDivisors TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

variable {S : Transport M} {ρ : ℝ}

/-- The field values, their local realization, and the normalization on each
iteration family in Complete IV.1.5.1–2, pp. 387–390. -/
structure Prescription (E : Boundary S) where
  val : ∀ U : LargeGenericTest M, RankOneFieldTest U.toTestOverX → S.I U
  natural : ∀ {U V : LargeGenericTest M} (hu : RankOneFieldTest U.toTestOverX)
    (hv : RankOneFieldTest V.toTestOverX) (p : U.toTestOverX ⟶ V.toTestOverX),
    S.pull p (val U hu) = val V hv
  scalar : ∀ U (a : Fˣ) (hu : RankOneFieldTest U.toTestOverX),
    S.act U a (val (U.scalar a) hu) = val U hu
  localValue : ∀ w (W : LocalTestOverX M w), ∃ x : S.I (LargeGenericTest.ofLocal W),
    ∀ (V : LargeGenericTest M) (hv : RankOneFieldTest V.toTestOverX)
      (p : W.toTestOverX ⟶ V.toTestOverX), S.pull p x = val V hv
  iterate : ∀ (v : ChartPlace H) (W : InvertibleLogTest M v.w) (hf : RankOneFieldTest W.toTestOverX)
    (ρ : ℝ) (h₀ : 0 < ρ) (h₁ : ρ < 1),
    let A := pIterationFamily M v.w v.p v.prime v.above W ρ h₀ h₁
    let h : Inverts A := fun _ ↦ (LargeGenericTest.ofLocal W.toLocalTestOverX).inverts
    ∀ᶠ i in cofinite, E.At A h i (val (member A h i) hf)

namespace Prescription

variable {E : Boundary S} (D : Prescription E)
  {A B : AdmissibleFamily M ρ}

/-- Agreement with the field value at an index where the boundary value is defined. -/
def Good (A : AdmissibleFamily M ρ) (i : ℕ) : Prop :=
  ∃ (h : Inverts A) (hf : RankOneFieldTest (A.member i)), E.At A h i (D.val (member A h i) hf)

private theorem good_iff (h : Inverts A) (i : ℕ) (hf : RankOneFieldTest (A.member i)) :
    D.Good A i ↔ E.At A h i (D.val (member A h i) hf) :=
  ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨h, hf, hx⟩⟩

private theorem maps (ha : Inverts A) (hb : Inverts B)
    (fa : ∀ i, RankOneFieldTest (A.member i)) (fb : ∀ i, RankOneFieldTest (B.member i))
    (μ : ℕ → ℕ) (hm : Tendsto μ cofinite cofinite) (f : ∀ i, A.member (μ i) ⟶ B.member i) :
    ∀ᶠ i in cofinite, D.Good A (μ i) ↔ D.Good B i := by
  filter_upwards [E.map ha hb μ hm f, hm.eventually (E.defined ha), E.defined hb] with i hi h₁ h₂
  have h := D.natural (U := member A ha (μ i)) (V := member B hb i) (fa _) (fb _) (f i)
  rw [D.good_iff ha _ (fa _), D.good_iff hb _ (fb _), ← h]
  refine ⟨hi _, fun hx ↦ ?_⟩
  obtain ⟨z, hz, _⟩ := h₁
  have hinj : Function.Injective (f i).hom.toRingHom := by
    let := (fa (μ i)).1.toField
    have := (fb i).1.nontrivial
    exact (f i).hom.toRingHom.injective
  have he := h₂.unique (hi z hz) hx
  exact S.injective (U := member A ha (μ i)) (V := member B hb i) (f i) hinj he ▸ hz

private theorem subfamily (ha : Inverts A) (fa : ∀ i, RankOneFieldTest (A.member i))
    (μ : ℕ → ℕ) (hm : Tendsto μ cofinite cofinite) :
    ∀ᶠ i in cofinite, D.Good A (μ i) ↔ D.Good (A.subfamily μ hm) i :=
  D.maps ha (fun i ↦ ha (μ i)) fa (fun i ↦ fa (μ i)) μ hm (fun i ↦ 𝟙 (A.member (μ i)))

private theorem family_eq_of_members {A B : AdmissibleFamily M ρ} (h : A.member = B.member) : A = B := by
  cases A
  cases B
  cases h
  rfl

section Fixed

open Approach.Fixed

-- A single finite exceptional set of pairs suffices for the backward implication.
private theorem step {U : TestOverX M} {X : Approach U ρ} {v : ChartPlace H}
    (d : X.Fixed v) (e : ℕ × ℕ ≃ ℕ) (ha : Inverts (d.array e)) :
    ∀ᶠ k : ℕ × ℕ in cofinite, D.Good (d.array e) (e (k.1, k.2 + 1)) → D.Good (d.array e) (e k) := by
  let A := d.array e
  let B := A.subfamily (shift e) (shift_cofinite e)
  let p := pUnit F v.p v.prime
  have hb : Inverts B := fun i ↦ ha (shift e i)
  have hf (i : ℕ) : RankOneFieldTest (A.member i) :=
    U.atRankOne_isFieldTest (X.x (e.symm i).1) X.pos X.lt
  obtain ⟨Φ, _, hs, hφ, hmem⟩ := d.shift_map e
  choose f hfm _ bij using hmem
  have h : ∀ᶠ i in cofinite, D.Good A (shift e i) → D.Good A i := by
    filter_upwards [D.subfamily ha hf _ (shift_cofinite e),
      E.translate hb ha p Φ hs hφ f hfm (fun i ↦ (bij i).1)] with i hi hj hx
    have hy := hj _ ((D.good_iff hb i (hf (shift e i))).mp (hi.mp hx))
    erw [D.natural (U := member B hb i) (V := (member A ha i).scalar p) _ (hf i) (f i),
      D.scalar] at hy
    exact ⟨ha, hf i, hy⟩
  simpa only [shift, Equiv.symm_apply_apply] using e.injective.tendsto_cofinite.eventually h

private theorem column {U : TestOverX M} {X : Approach U ρ} {v : ChartPlace H}
    (d : X.Fixed v) (e : ℕ × ℕ ≃ ℕ) (hx : Inverts X.family) :
    ∀ᶠ i in cofinite, D.Good X.family i := by
  have ha : Inverts (d.array e) := fun i ↦ hx (e.symm i).1
  have hf (i : ℕ) : RankOneFieldTest ((d.array e).member i) :=
    U.atRankOne_isFieldTest (X.x (e.symm i).1) X.pos X.lt
  have rows (i : ℕ) : ∀ᶠ j in cofinite, D.Good (d.array e) (e (i, j)) := by
    obtain ⟨W, hW⟩ := d.log_test i
    have hWfield : RankOneFieldTest W.toTestOverX :=
      hW.symm ▸ U.atRankOne_isFieldTest (X.x i) X.pos X.lt
    let σ (j : ℕ) := e (i, j)
    have hσ : Tendsto σ cofinite cofinite :=
      Function.Injective.tendsto_cofinite fun _ _ h ↦ congrArg Prod.snd (e.injective h)
    let R := pIterationFamily M v.w v.p v.prime v.above W ρ X.pos X.lt
    have hR : (d.array e).subfamily σ hσ = R := by
      apply family_eq_of_members
      funext j
      have he := congrArg (fun k : ℕ × ℕ ↦
        (scalarEndo M (pUnit F v.p v.prime ^ k.2)).obj (X.family.member k.1)) (e.symm_apply_apply (i, j))
      exact he.trans (congrArg ((scalarEndo M (pUnit F v.p v.prime ^ j)).obj) hW.symm)
    have h := D.subfamily ha hf σ hσ
    rw [hR] at h
    filter_upwards [h, D.iterate v W hWfield ρ X.pos X.lt] with j hj hy
    exact hj.mpr ⟨_, _, hy⟩
  let σ (i : ℕ) := e (i, 0)
  have hσ : Tendsto σ cofinite cofinite :=
    Function.Injective.tendsto_cofinite fun _ _ h ↦ congrArg Prod.fst (e.injective h)
  have hF : (d.array e).subfamily σ hσ = X.family := by
    apply family_eq_of_members
    funext i
    have he := congrArg (fun k : ℕ × ℕ ↦
      (scalarEndo M (pUnit F v.p v.prime ^ k.2)).obj (X.family.member k.1)) (e.symm_apply_apply (i, 0))
    have hp : pUnit F v.p v.prime ^ (0 : ℕ) • (X.family.member i).pt = (X.family.member i).pt := by
      rw [pow_zero, one_smul]
    exact he.trans (congrArg (TestOverX.mk (X.family.member i).test) hp)
  have h := D.subfamily ha hf σ hσ
  rw [hF] at h
  filter_upwards [h, cofinite_column_zero (fun k ↦ D.Good (d.array e) (e k))
    (D.step d e ha) rows] with i hi hj using hi.mp hj

private theorem approach {U : TestOverX M} {X : Approach U ρ} {v : ChartPlace H}
    (hx : Inverts X.family) (hv : ∀ i, X.over i v) :
    ∀ᶠ i in cofinite, D.Good X.family i := by
  have hs := X.small_eventually v hv
  rw [Nat.cofinite_eq_atTop] at hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  let σ (i : ℕ) := i + N
  have hσ : Tendsto σ cofinite cofinite := Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat N
  let Y : Approach U ρ :=
    ⟨X.pos, X.lt, X.unit, fun i ↦ X.x (σ i), fun i ↦ X.vertical (σ i),
      fun b hb ↦ (X.constants b hb).comp hσ⟩
  obtain ⟨d⟩ := Y.fixed_nonempty v (fun i ↦ hv (σ i)) (fun i ↦ hN (σ i) (Nat.le_add_left N i))
  have hfamily : X.family.subfamily σ hσ = Y.family := family_eq_of_members rfl
  have h := D.subfamily hx (fun i ↦ U.atRankOne_isFieldTest (X.x i) X.pos X.lt) σ hσ
  rw [hfamily] at h
  apply (Boundary.shift_iff _ N).mp
  filter_upwards [h, D.column d Nat.pairEquiv (fun i ↦ hx (σ i))] with i hi hj using hi.mpr hj

-- As in GluingCompatibility and GluingRows, normalize at the first coordinate.
private theorem chart_spectrum_nonempty (U : TestOverX M) [Nontrivial U.test.carrier]
    (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Nonempty (RankOneSpectrum U.test (U.pt.coord 1) ρ) := by
  by_contra! h
  have hz := (normalizedSpectralNorm_spec U.test _ hu (U.pt.isTopologicallyNilpotent 1)
    ρ hρ hρ').2.2.2.2.2.2.1 1
  exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))

private theorem field_spectral_eq {U : TestOverX M} (hf : RankOneFieldTest U)
    (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (a : U.test.carrier) :
    normalizedSpectralNorm U.test (U.pt.coord 1) ρ a = x.seminorm a := by
  let := hf.1.toField
  have hplus (z : RankOneSpectrum U.test (U.pt.coord 1) ρ) (b : U.test.carrier)
      (hb : z.seminorm b < 1) : b ∈ U.test.plus := by
    by_cases h : b = 0
    · exact h.symm ▸ U.test.plus.zero_mem
    refine (hf.2.2 b).resolve_right fun hi ↦ ?_
    rw [Ring.inverse_eq_inv] at hi
    have hc := (mul_le_of_le_one_right (apply_nonneg z.seminorm b)
      (z.le_one_on_plus _ hi)).trans_lt hb
    rw [← map_mul, mul_inv_cancel₀ h, map_one] at hc
    exact (lt_irrefl 1) hc
  have hlt (z w : RankOneSpectrum U.test (U.pt.coord 1) ρ) (b : U.test.carrier)
      (hb : z.seminorm b < 1) : w.seminorm b < 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ hb
    have h := w.le_one_on_plus _ (hplus z (b ^ n / U.pt.coord 1) (by
      rw [map_div₀, map_pow, z.normalized, div_lt_one hρ]
      exact hn))
    rw [map_div₀, map_pow, w.normalized, div_le_one hρ] at h
    by_contra! hn
    exact hρ'.not_ge ((one_le_pow₀ hn).trans h)
  let abv (z : RankOneSpectrum U.test (U.pt.coord 1) ρ) : AbsoluteValue U.test.carrier ℝ :=
    MulRingNorm.toAbsoluteValue
      { z.seminorm with
        eq_zero_of_map_eq_zero' := fun b hb ↦ by
          by_contra h
          exact ((isUnit_iff_ne_zero.mpr h).map z.seminorm).ne_zero hb }
  have he (y : RankOneSpectrum U.test (U.pt.coord 1) ρ) : abv y = abv x := by
    have heq : (abv y).IsEquiv (abv x) :=
      AbsoluteValue.isEquiv_iff_lt_one_iff.mpr (fun b ↦ ⟨hlt y x b, hlt x y b⟩)
    exact heq.eq_of_apply_eq hu.ne_zero (y.normalized.trans_ne hρ'.ne)
      (y.normalized.trans x.normalized.symm)
  have : Nonempty (RankOneSpectrum U.test (U.pt.coord 1) ρ) := ⟨x⟩
  rw [normalizedSpectralNorm, show Set.range (fun y : RankOneSpectrum U.test (U.pt.coord 1) ρ ↦
      y.seminorm a) = {x.seminorm a} from
    Set.range_eq_singleton_iff.mpr (fun y ↦ DFunLike.congr_fun (he y) a), csSup_singleton]

private theorem familyUnit_of_bounded_inverse (A : AdmissibleFamily M ρ) (f : FamilyTestRing A)
    (a : ∀ k, (A.member k).test.carrierˣ)
    (ha : ∀ k, (a k : (A.member k).test.carrier) = BoundedProduct.eval A k f.val)
    (hb : ∃ r : ℝ, ∀ k, A.memberNorm k (↑(a k)⁻¹) ≤ r) :
    ∃ z : (FamilyTestRing A)ˣ, (z : FamilyTestRing A) = f ∧
      ∀ k, BoundedProduct.eval A k (↑z⁻¹ : FamilyTestRing A).val = ↑(a k)⁻¹ := by
  let b : BoundedProduct A := ⟨fun k ↦ ↑(a k)⁻¹, hb⟩
  have hab : f.val * b = 1 := Subtype.ext (funext fun k ↦
    (congrArg (fun y ↦ y * (↑(a k)⁻¹ : (A.member k).test.carrier)) (ha k).symm).trans
      (Units.mul_inv (a k)))
  let q := Ideal.Quotient.mk (vanishingIdeal A)
  let y : HorizontalField H := (familyTestToHorizontal A).toRingHom f
  have hy : familyBoundaryMap A y = q f.val := (familyTestToHorizontal_spec A).1 f
  have hmul : familyBoundaryMap A y * q b = 1 := by rw [hy, ← map_mul, hab, map_one]
  have hy₀ : y ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, ← map_one (familyBoundaryMap A), ← map_zero (familyBoundaryMap A)] at hmul
    exact zero_ne_one ((familyBoundaryMap_spec A).2.2.2 hmul)
  have hyi : familyBoundaryMap A y⁻¹ = q b := by
    apply (IsUnit.map (familyBoundaryMap A) (isUnit_iff_ne_zero.mpr hy₀)).mul_left_cancel
    rw [← map_mul, mul_inv_cancel₀ hy₀, map_one, hmul]
  exact ⟨Units.mkOfMulEqOne f ⟨b, ⟨y⁻¹, hyi⟩⟩ (Subtype.ext hab), rfl, fun _ ↦ rfl⟩

private theorem family_coord_one_unit (A : AdmissibleFamily M ρ) :
    IsUnit ((familyTestObj A).pt.coord 1) := by
  let a (k : ℕ) := (A.isUnit_h k).unit
  have ha (k : ℕ) : (a k : (A.member k).test.carrier) =
      BoundedProduct.eval A k ((familyTestObj A).pt.coord 1).val :=
    (A.isUnit_h k).unit_spec.trans ((congrArg (fun p ↦ p.coord 1) ((familyTestObj_spec A).1 k)).symm)
  have hb : ∃ r : ℝ, ∀ k, A.memberNorm k (↑(a k)⁻¹) ≤ r := by
    refine ⟨1 / ρ, fun k ↦ Real.iSup_le (fun x ↦ ?_) (div_nonneg zero_le_one A.hρ₀.le)⟩
    have he := congrArg x.seminorm (Units.mul_inv (a k))
    rw [map_mul, map_one, (A.isUnit_h k).unit_spec, x.normalized] at he
    exact (le_div_iff₀ A.hρ₀).mpr ((mul_comm _ _).trans he).le
  obtain ⟨z, hz, _⟩ := familyUnit_of_bounded_inverse A ((familyTestObj A).pt.coord 1) a ha hb
  exact ⟨z, hz⟩

-- Single-coordinate elements have zero boundary, so every projection is onto.
private theorem proj_surjective (A : AdmissibleFamily M ρ) (i : ℕ) :
    Function.Surjective (familyTestProjHom A i).hom.toRingHom := by
  intro b
  let v : ∀ k, (A.member k).test.carrier := Pi.single i b
  have hv (k : ℕ) (hk : k ≠ i) : A.memberNorm k (v k) = 0 := by
    have h := normalizedSpectralNorm_spec _ _ (A.isUnit_h k)
      ((A.member k).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁
    exact (h.2.2.2.2.2.2.1 _).mpr (Pi.single_eq_of_ne hk _)
  have hb : ∃ r : ℝ, ∀ k, A.memberNorm k (v k) ≤ r := by
    refine ⟨max 0 (A.memberNorm i (v i)), fun k ↦ ?_⟩
    by_cases hk : k = i
    · subst k
      exact le_max_right _ _
    · exact (hv k hk).trans_le (le_max_left _ _)
  let z : BoundedProduct A := ⟨v, hb⟩
  have hz : z ∈ vanishingIdeal A := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cofinite_ne i] with k hk using (hv k hk).symm
  let x : FamilyTestRing A :=
    ⟨z, ⟨0, (map_zero _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hz).symm⟩⟩
  refine ⟨x, ?_⟩
  change v i = b
  simp only [v, Pi.single_eq_same]

private theorem residue_factor {U V : TestOverX M} (p : U ⟶ V)
    (hp : Function.Surjective p.hom.toRingHom) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (z : RankOneSpectrum V.test (V.pt.coord 1) ρ)
    (he : ∀ a, x.seminorm a = z.seminorm (p.hom.toRingHom a)) :
    Nonempty (V ⟶ U.atRankOne x h₀ h₁) := by
  have hk : RingHom.ker p.hom.toRingHom ≤ RingHom.ker x.residueMap := by
    intro a ha
    apply RingHom.mem_ker.mpr
    rw [← norm_eq_zero, x.norm_residueMap, he, RingHom.mem_ker.mp ha, map_zero]
  let f := p.hom.toRingHom.liftOfSurjective hp ⟨x.residueMap, hk⟩
  have hf (a) : f (p.hom.toRingHom a) = x.residueMap a :=
    RingHom.liftOfSurjective_comp_apply _ hp ⟨x.residueMap, hk⟩ a
  have hn (b) : ‖f b‖ = z.seminorm b := by
    obtain ⟨a, rfl⟩ := hp b
    rw [hf, x.norm_residueMap, he]
  have hc : Continuous f := by
    apply continuous_of_continuousAt_zero f
    change Tendsto f _ (𝓝 (f 0))
    rw [map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [hn]
    exact (map_zero z.seminorm) ▸ z.continuous_seminorm.continuousAt (x := 0)
  let q : V.test ⟶ (U.atRankOne x h₀ h₁).test :=
    { toRingHom := f
      continuous_toRingHom := hc
      map_mem_plus := fun b hb ↦ (hn b).trans_le (z.le_one_on_plus b hb)
      commutes := RingHom.ext fun b ↦ (congrArg f (RingHom.congr_fun p.hom.commutes b)).symm.trans
        (hf (U.test.algebraMapB b)) }
  refine ⟨⟨q, PuncturedTowerPoint.ext (funext fun n ↦ ?_)⟩⟩
  refine ((congrArg f (congrArg (fun t ↦ t.coord n) p.map_pt)).symm.trans (hf (U.pt.coord n))).trans ?_
  exact RingHom.congr_fun (x.residueFieldTestHom_toRingHom h₀ h₁).symm _

private theorem asApproach (A : AdmissibleFamily M ρ) (hf : ∀ i, RankOneFieldTest (A.member i))
    (v : ChartPlace H) (hw : ∀ i, ∃ W : LocalTestOverX M v.w, W.toTestOverX = A.member i) :
    ∃ X : Approach (familyTestObj A) ρ, (∀ i, X.over i v) ∧
      ∀ i, Nonempty (A.member i ⟶ X.family.member i) := by
  let U := familyTestObj A
  let p := familyTestProjHom A
  have hz (i : ℕ) : Nonempty (RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ) := by
    have := (hf i).1.nontrivial
    exact chart_spectrum_nonempty _ (A.isUnit_h i) A.hρ₀ A.hρ₁
  let z i := (hz i).some
  let x (i : ℕ) : RankOneSpectrum U.test (U.pt.coord 1) ρ := by
    let f := (p i).hom.toRingHom
    let s : MulRingSeminorm U.test.carrier :=
      { toFun := fun a ↦ (z i).seminorm (f a)
        map_zero' := by rw [map_zero, map_zero]
        add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add (z i).seminorm _ _
        neg' := fun a ↦ by rw [map_neg, map_neg_eq_map]
        map_one' := by rw [map_one, map_one]
        map_mul' := fun a b ↦ by rw [map_mul, map_mul] }
    exact ⟨s, (z i).continuous_seminorm.comp (p i).hom.continuous_toRingHom,
      fun a ha ↦ (z i).le_one_on_plus _ ((p i).hom.map_mem_plus a ha),
      (congrArg (z i).seminorm (congrArg (fun t ↦ t.coord 1) (p i).map_pt)).trans (z i).normalized⟩
  have he (i : ℕ) (b : 𝓞 H) : (x i).seminorm (U.test.algebraMapB b) =
      (z i).seminorm ((A.member i).test.algebraMapB b) :=
    congrArg (z i).seminorm (RingHom.congr_fun (p i).hom.commutes b)
  have hcentre (V : TestOverX M) (q : RankOneSpectrum V.test (V.pt.coord 1) ρ)
      (h : ∃ W : LocalTestOverX M v.w, W.toTestOverX = V) (b : 𝓞 H) :
      b ∈ v.w.asIdeal ↔ q.seminorm (V.test.algebraMapB b) < 1 := by
    obtain ⟨W, rfl⟩ := h
    exact centre W q b
  have hov (i : ℕ) (b : 𝓞 H) : b ∈ v.w.asIdeal ↔ (x i).seminorm (U.test.algebraMapB b) < 1 :=
    (he i b).symm ▸ hcentre _ (z i) (hw i) b
  refine ⟨⟨A.hρ₀, A.hρ₁, family_coord_one_unit A, x, ?_, ?_⟩, hov,
    fun i ↦ residue_factor (p i) (proj_surjective A i) A.hρ₀ A.hρ₁ (x i) (z i) (fun _ ↦ rfl)⟩
  · exact fun i h ↦ ((hov i _).mp v.above).ne
      (h _ (Nat.cast_ne_zero.mpr v.prime.ne_zero))
  · intro b hb
    exact (A.cond_a b hb).2.1.congr fun i ↦
      (field_spectral_eq (hf i) (A.isUnit_h i) A.hρ₀ A.hρ₁ (z i) _).trans (he i b).symm

end Fixed

/-- Paper: Complete IV.1.5.1.1, p. 388. The fixed-place comparison. -/
theorem fixed (ha : Inverts A) (hf : ∀ i, RankOneFieldTest (A.member i))
    (v : ChartPlace H) (hw : ∀ i, ∃ W : LocalTestOverX M v.w, W.toTestOverX = A.member i) :
    ∀ᶠ i in cofinite, D.Good A i := by
  obtain ⟨X, hv, hm⟩ := asApproach A hf v hw
  let f i := (hm i).some
  have hx : Inverts X.family := fun i b hb ↦
    (RingHom.congr_fun (f i).hom.commutes b) ▸ (ha i b hb).map (f i).hom.toRingHom
  filter_upwards [D.maps ha hx hf
    (fun i ↦ (familyTestObj A).atRankOne_isFieldTest (X.x i) X.pos X.lt) id tendsto_id f,
    D.approach hx hv] with i hi hj using hi.mpr hj

section Distinct

open LargeGenericTest

private theorem horizontal_id (hu : IsUnit ((horizontalTestObj M).pt.coord 1))
    (φ : horizontalTestObj M ⟶ horizontalTestObj M) : φ = 𝟙 _ := by
  let U := horizontalTestObj M
  have hf : IsField U.test.carrier := Field.toIsField (HorizontalField H)
  let := hf.toField
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨x⟩ := chart_spectrum_nonempty U hu h₀ h₁
  have hx : IsHorizontal x := fun b hb ↦ horizontal_constant x (algebraMap (𝓞 H) H b)
    ((IsFractionRing.injective (𝓞 H) H).ne hb)
  let f := x.residueFieldTestHom h₀ h₁
  have hm (θ : U ⟶ U) : (horizontalPoint M).map (θ.hom ≫ f) = U.pt.map f :=
    (PuncturedTowerPoint.map_comp _ _ _).trans (congrArg (PuncturedTowerPoint.map f) θ.map_pt)
  have ht := Huber.isPseudoUniformizer_iff.mpr ⟨hu, U.pt.isTopologicallyNilpotent 1⟩
  have he := (horizontal_factors_through_horizontalTest M U ht h₀ h₁ x hx).2.unique
    (hm φ) (hm (𝟙 U))
  have hi : Function.Injective f.toRingHom := by
    dsimp only [f]
    rw [x.residueFieldTestHom_toRingHom]
    exact x.residueMap.injective
  exact TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun a ↦
    hi (congrArg (fun θ ↦ θ.toRingHom a) he)))

-- The outer family specializes to the constant family at the horizontal point.
private theorem row_boundaries {v : ℕ → ChartPlace H} (P : PrimeRows M ρ v) (h : Inverts P.outer) :
    ∀ᶠ i in cofinite, ∀ x, E.At P.outer h i x →
      S.pull (familyTestToHorizontalHom (P.row i)) x = E.value := by
  obtain ⟨B, _, hB, _⟩ := P.boundaries
  let C : AdmissibleFamily M ρ := .realize (fun _ ↦ horizontalTestObj M) ⟨B, hB⟩
  have hc : Inverts C := fun _ ↦ (horizontal M).inverts
  obtain ⟨θ, hθ⟩ := large_family_horizontal_factor C (fun _ ↦ ⟨𝟙 _⟩)
  let y := S.pull (V := family C hc E.inv) θ E.value
  have hy : S.pull (familyTestToHorizontalHom C) y = E.value := by
    dsimp only [y]
    erw [S.comp, hθ, S.id]
  filter_upwards [E.map h hc id tendsto_id (fun i ↦ familyTestToHorizontalHom (P.row i)),
    E.of_lift hc y hy, E.defined hc] with i hi hj hu x hx
  refine (hu.unique (hi x hx) hj).trans ?_
  dsimp only [y]
  erw [S.comp, horizontal_id (C.isUnit_h i) (θ ≫ familyTestProjHom C i), S.id]

-- Select an index in each good row after comparison with its own horizontal boundary.
private theorem select {v : ℕ → ChartPlace H} (P : PrimeRows M ρ v) :
    ∃ j, ∀ᶠ i in cofinite, D.Good (P.diagonal j) i := by
  classical
  have hr (i : ℕ) : Inverts (P.row i) := fun _ ↦ (ofLocal (P.y i).toLocalTestOverX).inverts
  have ho : Inverts P.outer := fun i ↦ E.inv (P.row i) (hr i)
  let ok (i j : ℕ) := ∃ x, E.At P.outer ho i x ∧
    S.pull (familyTestProjHom (P.row i) j) x = D.val (member (P.row i) (hr i) j) (P.field i)
  have hs : ∀ᶠ i in cofinite, ∃ j, ok i j := by
    filter_upwards [E.defined ho, row_boundaries (E := E) P ho] with i hi hb
    obtain ⟨x, hx, _⟩ := hi
    have hg : ∀ᶠ j in cofinite, ok i j := by
      filter_upwards [E.of_lift (hr i) x (hb x hx), E.defined (hr i),
        D.iterate (v i) (P.y i) (P.field i) ρ P.pos P.lt] with j hj hu hy
      exact ⟨x, hx, hu.unique hj hy⟩
    exact hg.exists
  let j (i : ℕ) := if h : ∃ k, ok i k then h.choose else 0
  have hd : Inverts (P.diagonal j) := fun i ↦ hr i (j i)
  refine ⟨j, ?_⟩
  filter_upwards [hs, E.map ho hd id tendsto_id (fun i ↦ familyTestProjHom (P.row i) (j i))]
    with i hi hm
  have hj : ok i (j i) := by rw [show j i = hi.choose from dite_eq_left hi]; exact hi.choose_spec
  obtain ⟨x, hx, he⟩ := hj
  exact ⟨hd, P.field i, he ▸ hm x hx⟩

private theorem idempotent_value_clopen {U : TestOverX M} (d : U.test.carrier)
    (hd : IsIdempotentElem d) :
    IsClopen {x : RankOneSpectrum U.test (U.pt.coord 1) ρ | x.seminorm d = 1} := by
  have hc : Continuous fun x : RankOneSpectrum U.test (U.pt.coord 1) ρ ↦ x.seminorm d :=
    (continuous_apply d).comp continuous_induced_dom
  refine ⟨isClosed_eq hc continuous_const, ?_⟩
  have he : {x : RankOneSpectrum U.test (U.pt.coord 1) ρ | x.seminorm d = 1} =
      {x | x.seminorm d = 0}ᶜ := by
    ext x
    exact ⟨fun h₁ h₀ ↦ zero_ne_one (h₀.symm.trans h₁),
      fun h₀ ↦ (IsIdempotentElem.eq_zero_or_one (hd.map x.seminorm)).resolve_left h₀⟩
  rw [he]
  exact (isClosed_eq hc continuous_const).isOpen_compl

private theorem endpoint_idempotent {v : ChartPlace H} {W : IntegralLocalTest M v.w}
    {Z : TestOverX M} (x : ChartEndpoint (v := v) W Z ρ) (hu : IsUnit (Z.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) (d : W.test.carrier) (hd : IsIdempotentElem d) :
    x.map.hom.toRingHom d = 1 ↔ x.point.seminorm d = 1 := by
  let := x.field.1.toField
  obtain ⟨z⟩ := chart_spectrum_nonempty Z hu hρ hρ'
  rw [x.norm, field_spectral_eq x.field hu hρ hρ' z]
  rcases IsIdempotentElem.eq_zero_or_one (hd.map x.map.hom.toRingHom) with h | h
  · simp only [h, map_zero, zero_ne_one]
  · simp only [h, map_one]

private theorem across {v : ChartPlace H} {W : IntegralLocalTest M v.w}
    {X Y : TestOverX M} (x : ChartEndpoint (v := v) W X ρ) (y : ChartEndpoint (v := v) W Y ρ)
    (p : Path x.point y.point) (hx : IsUnit (X.pt.coord 1)) (hy : IsUnit (Y.pt.coord 1))
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (d : W.test.carrier) (hd : IsIdempotentElem d) :
    y.map.hom.toRingHom d = 1 → x.map.hom.toRingHom d = 1 := by
  rw [endpoint_idempotent x hx h₀ h₁ d hd, endpoint_idempotent y hy h₀ h₁ d hd]
  have hc := idempotent_value_clopen (ρ := ρ) (U := W.toTestOverX) d hd
  exact fun h ↦ (isConnected_range p.continuous).isPreconnected.subset_isClopen hc
    ⟨_, ⟨1, p.target⟩, h⟩ ⟨0, p.source⟩

private theorem charts (rep : ∀ U, Nonempty (Rep S U)) (ha : Inverts A) (hb : Inverts B)
    (v : ℕ → ChartPlace H) (hv : Function.Injective (fun i ↦ (v i).p))
    (W : ∀ i, IntegralLocalTest M (v i).w) (hu : ∀ i, IsUnit ((W i).pt.coord 1))
    (x : ∀ i, ChartEndpoint (v := v i) (W i) (A.member i) ρ)
    (y : ∀ i, ChartEndpoint (v := v i) (W i) (B.member i) ρ)
    (p : ∀ i, Nonempty (Path (x i).point (y i).point))
    (K : ∀ i, LocalTestOverX M (v i).w) (ι : ∀ i, (K i).test ⟶ (W i).test) :
    ∀ᶠ i in cofinite, D.Good B i → D.Good A i := by
  have hn (i : ℕ) : Nontrivial (W i).test.carrier :=
    have := (x i).field.1.nontrivial
    (x i).map.hom.toRingHom.domain_nontrivial
  obtain ⟨C', he, _⟩ := distinct_admissible v hv W hn hu A.hρ₀ A.hρ₁
  let C : AdmissibleFamily M ρ := .realize _ ⟨C', he⟩
  let L (i : ℕ) : LocalTestOverX M (v i).w :=
    ⟨(W i).toTestOverX, (ι i).toRingHom.comp (K i).toK,
      (ι i).continuous_toRingHom.comp (K i).continuous_toK,
      fun b hb ↦ (ι i).map_mem_plus _ ((K i).toK_map_plus b hb),
      by rw [RingHom.comp_assoc, (K i).toK_comp_algebraMapB, (ι i).commutes]⟩
  have hc : Inverts C := fun i ↦ (ofLocal (L i)).inverts
  filter_upwards [E.defined hc, E.map hc ha id tendsto_id (fun i ↦ (x i).map),
    E.map hc hb id tendsto_id (fun i ↦ (y i).map), E.defined hb] with i hi hxa hyb hub hg
  obtain ⟨k, hk, _⟩ := hi
  obtain ⟨l, hl⟩ := D.localValue _ (L i)
  obtain ⟨R⟩ := rep (ofLocal (L i))
  obtain ⟨d, hd, heq⟩ := R.equalizer k l
  have hy := (heq (V := member B hb i) (y i).map).mp
    ((hub.unique (hyb k hk) ((D.good_iff hb i (y i).field).mp hg)).trans
      (hl (member B hb i) (y i).field (y i).map).symm)
  have hx := across (x i) (y i) (p i).some (A.isUnit_h i) (B.isUnit_h i) A.hρ₀ A.hρ₁ d hd hy
  have he' := ((heq (V := member A ha i) (x i).map).mpr hx).trans (hl (member A ha i) (x i).field (x i).map)
  exact ⟨ha, (x i).field, he' ▸ hxa k hk⟩

/-- Paper: Complete IV.1.5.1.1, pp. 388–389. Choose a diagonal in the
iteration families and transport its agreement across mixed arcs. -/
theorem distinct (rep : ∀ U, Nonempty (Rep S U)) (ha : Inverts A)
    (hf : ∀ i, RankOneFieldTest (A.member i)) (v : ℕ → ChartPlace H)
    (hv : Function.Injective (fun i ↦ (v i).p))
    (hw : ∀ i, ∃ W : LocalTestOverX M (v i).w, W.toTestOverX = A.member i) :
    ∀ᶠ i in cofinite, D.Good A i := by
  obtain ⟨P, ⟨Q⟩, _⟩ := PrimeRows.enlarge A hv hf hw
  obtain ⟨j, hj⟩ := D.select P
  choose T W x y ι harc using fun i ↦ P.arc Q j i
  have hx : Inverts Q.x := fun i b hb ↦
    (RingHom.congr_fun (Q.extend i).hom.commutes b) ▸ (ha i b hb).map (Q.extend i).hom.toRingHom
  have hy : Inverts (P.diagonal j) := fun i ↦ (ofLocal (P.y i).toLocalTestOverX).inverts
  have ht := D.charts rep hx hy v hv W (fun i ↦ (harc i).1) x y
    (fun i ↦ (harc i).2.2.2.2.2.2) (fun i ↦ (P.y i).toLocalTestOverX) ι
  filter_upwards [D.maps ha hx hf Q.field id tendsto_id Q.extend, ht, hj] with i hi h h'
  exact hi.mpr (h h')

end Distinct

/-- Recover the actual family isomorphism from the cofinite statement. -/
theorem compare (ha : Inverts A) (hf : ∀ i, RankOneFieldTest (A.member i))
    (x : S.I (family A ha E.inv)) (hx : S.pull (familyTestToHorizontalHom A) x = E.value)
    (hg : ∀ᶠ i in cofinite, D.Good A i) :
    ∀ᶠ i in cofinite, S.pull (familyTestProjHom A i) x = D.val (member A ha i) (hf i) := by
  filter_upwards [E.of_lift ha x hx, E.defined ha, hg] with i hi hu hj
  exact hu.unique hi ((D.good_iff ha i (hf i)).mp hj)

end Prescription

end Masullo.PartIV.Chapter1.LargeComparison
