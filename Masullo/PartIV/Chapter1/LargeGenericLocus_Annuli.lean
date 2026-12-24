module

public import Masullo.PartIV.Chapter1.LargeGenericLocus_Tails
import Masullo.PartIV.Chapter1.LargeGenericLocus_Annuli_Imports

/-! Extension over logarithm zeros in Complete IV.1.4.2.1 (pp. 386–387).
We use the Laurent-coordinate and graph arguments of LocalChartTorsion with an
arbitrary representing algebra. Both covers need only exist on the generic locus. -/

noncomputable section

namespace Masullo.PartIV.Chapter1.LargeComparison

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped nonZeroDivisors TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

open LocalChart Masullo.PartIV.Chapter1.Torsion

variable {v : ChartPlace H}

/-- Representation of a functor on the tests under a fixed test. -/
public structure Rep (S : Transport M) (U : LargeGenericTest M) where
  alg : CommAlgCat.FiniteEtale.{u} U.test.carrier
  points : ∀ {V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX),
    letI := φ.hom.toRingHom.toAlgebra
    (alg.obj →ₐ[U.test.carrier] V.test.carrier) ≃ S.I V
  comp : ∀ {V W : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX)
    (ψ : V.toTestOverX ⟶ W.toTestOverX) (θ : U.toTestOverX ⟶ W.toTestOverX) (hθ : φ ≫ ψ = θ),
    letI := φ.hom.toRingHom.toAlgebra
    letI := θ.hom.toRingHom.toAlgebra
    let q : V.test.carrier →ₐ[U.test.carrier] W.test.carrier :=
      { ψ.hom.toRingHom with commutes' := fun r ↦ RingHom.congr_fun (congrArg (fun f ↦ f.hom.toRingHom) hθ) r }
    ∀ s : alg.obj →ₐ[U.test.carrier] V.test.carrier,
      points (V := W) θ (q.comp s) = S.pull ψ (points (V := V) φ s)

section
variable {D : CoeffField v} {B : Band} {A : LaurentChart D B}

private theorem exists_monomial (Z : LaurentChart D B) (j : exponents v.p) (b : D.L)
    (hb : ∀ N hN, B = .integral N hN → Valued.v b ≤ 1) :
    ∃ f, ∀ i, Z.coeff f i = if i = j then b else 0 := by
  classical
  let a (i : exponents v.p) : D.L := if i = j then b else 0
  have hc (r : ℚ) : Converges D r a := fun c ↦ (Set.finite_singleton j).subset
    (fun i hi ↦ by
      by_contra hij
      exact hi.1 (ite_eq_right hij))
  have ha : Expands D a B := by
    cases B with
    | integral N hN =>
      refine ⟨fun i ↦ ?_, hc N⟩
      dsimp only [a]
      split
      · exact hb N hN rfl
      · simp only [map_zero, zero_le_one]
    | mixed l r hl hlr => exact ⟨hc l, hc r⟩
  obtain ⟨f, hf, _⟩ := Z.existsUnique_of_expands a ha
  exact ⟨f, congrFun hf⟩

private theorem monomial_mul_coeff {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (g : A.test.carrier) (i : exponents v.p) :
    A.coeff (f * g) i = b * A.coeff g (i - j) := by
  classical
  have hsum := A.convolution f g i
  have hs (k : exponents v.p) (hk : k ≠ j) : A.coeff f k * A.coeff g (i - k) = 0 := by
    rw [hf, ite_eq_right hk, zero_mul]
  rw [hsum.unique (hasSum_single j hs), hf j, ite_eq_left rfl]

private theorem monomial_mul {f g : A.test.carrier} {j k : exponents v.p} {b c : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    (hg : ∀ i, A.coeff g i = if i = k then c else 0) (i : exponents v.p) :
    A.coeff (f * g) i = if i = j + k then b * c else 0 := by
  rw [monomial_mul_coeff hf, hg]
  simp only [sub_eq_iff_eq_add, add_comm k j, mul_ite, mul_zero]

private theorem monomial_pow {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (n : ℕ) :
    ∀ i : exponents v.p, A.coeff (f ^ n) i = if i = n • j then b ^ n else 0 := by
  induction n with
  | zero =>
    intro i
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [pow_zero, zero_nsmul, hi] using A.one i
  | succ n ih =>
    intro i
    simp only [pow_succ, monomial_mul ih hf, succ_nsmul]

end

private theorem pi_topologically_nilpotent (v : ChartPlace H) :
    IsTopologicallyNilpotent (v.π : v.w.adicCompletion H) :=
  Valued.tendsto_zero_pow_of_le_exp_neg_one v.uniformizer.le

private theorem map_root (T : TowerParameter v M) {W Z : IntegralLocalTest M v.w}
    (f : IntegralLocalTest.Hom W Z) (n : ℕ) :
    f.hom.toRingHom (T.root W n) = T.root Z n := by
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  have hcomp : IsTowerEvaluation v Z (f.hom.toRingHom.comp φ) := by
    refine ⟨fun b ↦ ?_, fun i ↦ ?_, fun U hU ↦ ?_⟩
    · rw [RingHom.comp_apply, hφ.constants]
      exact RingHom.congr_fun f.comm_toV b
    · rw [RingHom.comp_apply, hφ.coord]
      exact congrArg (fun x : PuncturedTowerPoint M.action Z.test ↦ x.coord
        ⟨v.p ^ i, pow_pos v.prime.pos i⟩) f.map_pt
    · have hpre := f.hom.continuous_toRingHom.continuousAt.preimage_mem_nhds
        (show U ∈ nhds (f.hom.toRingHom 0) by rwa [map_zero])
      obtain ⟨m, hm⟩ := hφ.continuous _ hpre
      exact ⟨m, fun x hx ↦ hm x hx⟩
  have he := (existsUnique_towerEvaluation v Z).unique hcomp
    (existsUnique_towerEvaluation v Z).exists.choose_spec
  exact RingHom.congr_fun he _

private theorem quotient_norm_le_one {L : Type*} [NormedField L] {a b : L}
    (hb : 0 < ‖b‖) (hab : ‖a‖ ≤ ‖b‖) : ‖a / b‖ ≤ 1 :=
  (norm_div a b).trans_le ((div_le_one hb).mpr hab)

private theorem pi_value_nonzero (v : ChartPlace H) : (v.π : v.w.adicCompletion H) ≠ 0 := by
  intro h
  have hv := v.uniformizer
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

private theorem mixed_logPoint (v : ChartPlace H) (M : IntegralModel c) :
    Nonempty (InvertibleLogTest M v.w) := by
  obtain ⟨T⟩ := towerParameter_nonempty v M
  obtain ⟨A⟩ := laurentChart_nonempty (baseField v) (.mixed 1 2 zero_lt_one (by decide))
  obtain ⟨x⟩ := chartPoint_nonempty T A
  have : IsDomain A.test.carrier := A.domain
  have h := T.punctured x.testOverV
  have h₀ : (0 : ℝ) < 1/2 := by norm_num
  have h₁ : (1/2 : ℝ) < 1 := by norm_num
  have : Nonempty (RankOneSpectrum x.testOverV.test (T.root x.testOverV 0) (1/2)) := by
    by_contra! hn
    have hz := (normalizedSpectralNorm_spec _ _ h.isUnit h.isTopologicallyNilpotent
      _ h₀ h₁).2.2.2.2.2.2.1 1
    exact (one_ne_zero (α := A.test.carrier)) (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  obtain ⟨_, W, _⟩ := (log_dense_in_chart x h₀ h₁).nonempty
  exact ⟨W⟩

variable {T : TowerParameter v M}

private theorem mixed_ratio {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a b : S.carrier) (ha : IsTopologicallyNilpotent a) (hb : IsUnit b) :
    ∀ᶠ n : ℕ in atTop, ∃ c ∈ S.plus, a ^ n = b * c := by
  obtain ⟨u, hu⟩ := hb.exists_right_inv
  have h : Tendsto (fun n : ℕ ↦ u * a ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using! (tendsto_const_nhds (x := u)).mul ha
  filter_upwards [h.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)] with n hn
  exact ⟨_, hn, by rw [← mul_assoc, hu, one_mul]⟩

private def mixed_band (n : ℕ) (hn : 1 < n) : Band :=
  let h : (1 : ℚ) < n := by exact_mod_cast hn
  .mixed (n : ℚ)⁻¹ n (inv_pos.mpr (zero_lt_one.trans h)) ((inv_lt_one_of_one_lt₀ h).trans h)

-- The same exponent works for both ratios, even on a test with zero carrier.
private theorem mixed_bound (T : TowerParameter v M) (W : LocalTestOverX M v.w) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 1 < n, Factors T W.integral (mixed_band n hn) := by
  have hp : IsUnit (W.integral.toV v.π) := (pi_value_nonzero v).isUnit.map W.toK
  have hπ : IsTopologicallyNilpotent (W.integral.toV v.π) :=
    (pi_topologically_nilpotent v).map W.continuous_toK
  have ht := T.punctured W.integral
  filter_upwards [mixed_ratio W.test _ _ hπ ht.isUnit,
    mixed_ratio W.test _ _ ht.isTopologicallyNilpotent hp] with n h₁ h₂ hn
  have hn' := Nat.zero_lt_of_lt hn
  simp only [mixed_band, Factors, Rat.inv_natCast_num_of_pos hn', Rat.inv_natCast_den_of_pos hn',
    Int.toNat_one, Rat.den_natCast, Rat.num_natCast, Int.toNat_natCast, pow_one]
  exact ⟨hp, h₁, h₂⟩

private theorem mixed_clearIndex (j : exponents v.p) :
    ∃ d k l : ℕ, j + k • rootIndex v.p d = l • rootIndex v.p d := by
  obtain ⟨d, m, hm⟩ := (mem_exponents v.prime _).mp j.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  have hp : (v.p : ℚ) ≠ 0 := by exact_mod_cast v.prime.ne_zero
  refine ⟨d, (-m).toNat, m.toNat, Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex]
  rw [(eq_div_iff (pow_ne_zero d hp)).mpr hm, div_eq_mul_inv, ← add_mul]
  exact congrArg (· * ((v.p : ℚ)^d)⁻¹) (by exact_mod_cast he)

variable {a b : ℚ}

-- The form with integral coefficients avoids choosing a field map on the
-- underlying integral test until after transport along the chart equality.
private def mixed_dense (T : TowerParameter v M) (W : IntegralLocalTest M v.w) : Prop :=
  ∀ R : Subring W.test.carrier, IsClosed (R : Set W.test.carrier) →
    (∀ b, W.toV b ∈ R) →
    (∀ b : v.w.adicCompletionIntegers H, b.val ≠ 0 → ∃ z ∈ R, W.toV b * z = 1) →
    (∀ n a b (w : W.test.carrier), w * T.root W n ^ a = T.root W n ^ b → w ∈ R) →
    ∀ w, w ∈ R

private theorem mixed_generate {ha : 0 < a} {hab : a < b}
    {Z : LaurentChart (baseField v) (.mixed a b ha hab)} (x : ChartPoint T Z) :
    mixed_dense T x.testOverV := by
  classical
  intro R hR hc hi hr a
  have hmono (j : exponents v.p) (y : Z.test.carrier)
      (hy : ∀ i, Z.coeff y i = if i = j then 1 else 0) : y ∈ R := by
    obtain ⟨d, k, l, he⟩ := mixed_clearIndex j
    let t : Z.test.carrier := T.root x.testOverV d
    have ht (i) : Z.coeff t i = if i = rootIndex v.p d then 1 else 0 := by
      simpa only [Subtype.val_inj] using! x.roots d i
    apply hr d k l y
    change y * t ^ k = t ^ l
    refine Z.ext fun i ↦ ?_
    simp only [monomial_mul hy (monomial_pow ht k), monomial_pow ht l, he, one_pow, one_mul]
  have hcoeff (j : exponents v.p) (c : v.w.adicCompletion H) (y : Z.test.carrier)
      (hy : ∀ i, Z.coeff y i = if i = j then c else 0) : y ∈ R := by
    have hb (u : v.w.adicCompletionIntegers H) (i) :
        Z.coeff (x.toV u) i = if i = 0 then u.val else 0 := by
      have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      simpa only [hi] using! x.constants u i
    by_cases h : Valued.v c ≤ 1
    · obtain ⟨z, hz⟩ := exists_monomial Z j 1 (fun _ _ h ↦ by cases h)
      let u : v.w.adicCompletionIntegers H := ⟨c, h⟩
      have he : y = z * x.toV u := Z.ext fun i ↦ by
        rw [hy, monomial_mul hz (hb u), add_zero]
        exact congrArg (fun d : (baseField v).L ↦ if i = j then d else 0) (one_mul u.val).symm
      rw [he]
      exact R.mul_mem (hmono j z hz) (hc u)
    have hn : c ≠ 0 := fun e ↦ h (by rw [e, map_zero]; exact zero_le_one)
    let u : v.w.adicCompletionIntegers H := ⟨c⁻¹, by
      show Valued.v c⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_not_ge h)⟩
    have hm := hmono j (y * x.toV u) (fun i ↦ by
      rw [monomial_mul hy (hb u), add_zero]
      exact congrArg (fun d : v.w.adicCompletion H ↦ if i = j then d else 0) (mul_inv_cancel₀ hn))
    obtain ⟨z, hz, he⟩ := hi u (inv_ne_zero hn)
    have hmem := R.mul_mem hm hz
    let z' : Z.test.carrier := z
    change (y * x.toV u) * z' ∈ R at hmem
    rwa [mul_assoc, show x.toV u * z' = 1 from he, mul_one] at hmem
  refine closure_minimal ?_ hR (Z.dense a)
  intro y hy
  have hfin : (Function.support (Z.coeff y)).Finite := hy
  choose z hz using fun i ↦ exists_monomial Z i (Z.coeff y i) (fun _ _ h ↦ by cases h)
  let s := hfin.toFinset
  have he : y = ∑ i ∈ s, z i := Z.ext fun i ↦ by
    simp only [map_sum, Finset.sum_apply, hz, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset,
      Function.mem_support]
    split
    · rfl
    · rename_i h
      exact not_not.mp h
  rw [he]
  exact R.sum_mem fun i _ ↦ hcoeff i _ _ (hz i)

-- Use the cofinal family [1/n, n], requiring a map to some nonzero
-- log-unit test so that a comparison on this chart can be detected there.
private def mixed_chart (T : TowerParameter v M) (U : LocalTestOverX M v.w) : Prop :=
  (∃ (n : ℕ) (hn : 1 < n) (A : LaurentChart (baseField v) (mixed_band n hn))
    (x : ChartPoint T A), U.integral = x.testOverV) ∧
  ∃ L : InvertibleLogTest M v.w, Nonempty (LocalTestOverX.Hom U L.toLocalTestOverX)

private theorem mixed_factor {ha : 0 < a} {hab : a < b}
    {Z : LaurentChart (baseField v) (.mixed a b ha hab)} (x : ChartPoint T Z)
    {U Q : LocalTestOverX M v.w}
    (he : U.integral = x.testOverV) (hf : Factors T Q.integral (.mixed a b ha hab)) :
    Nonempty (LocalTestOverX.Hom U Q) := by
  have h : Nonempty (IntegralLocalTest.Hom U.integral Q.integral) := by
    rw [he]
    exact (x.factor_iff _).mp hf
  obtain ⟨f⟩ := h
  refine ⟨f.toHom, ?_⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors (v.w.adicCompletionIntegers H))
  exact f.comm_toV

-- Enlarge one annulus to contain both tests and the log-unit point.
private theorem mixed_common (T : TowerParameter v M) (P Q : LocalTestOverX M v.w) :
    ∃ U, mixed_chart T U ∧ Nonempty (LocalTestOverX.Hom U P) ∧ Nonempty (LocalTestOverX.Hom U Q) := by
  obtain ⟨L⟩ := mixed_logPoint v M
  obtain ⟨n, hn, hp, hq, hl⟩ := ((eventually_gt_atTop 1).and ((mixed_bound T P).and
    ((mixed_bound T Q).and (mixed_bound T L.toLocalTestOverX)))).exists
  obtain ⟨A⟩ := laurentChart_nonempty (baseField v) (mixed_band n hn)
  obtain ⟨x⟩ := chartPoint_nonempty T A
  obtain ⟨U, he, _⟩ := x.mixed
  exact ⟨U, ⟨⟨n, hn, A, x, he⟩, L, mixed_factor x he (hl hn)⟩,
    mixed_factor x he (hp hn), mixed_factor x he (hq hn)⟩

private theorem mixed_unit (T : TowerParameter v M) (W : IntegralLocalTest M v.w) (d : ℕ) :
    IsUnit (T.root W d) := by
  induction d with
  | zero => exact (T.punctured W).isUnit
  | succ d ih => rw [← T.root_pow W d] at ih; exact (isUnit_pow_iff v.prime.ne_zero).mp ih

private def mixed_coords {U : LocalTestOverX M v.w} (hu : mixed_chart T U) :
    Torsion.Coordinates U.test.carrier (v.w.adicCompletion H) where
  c := U.toK
  t := T.root U.integral
  p := v.p
  step := T.root_pow U.integral
  pos := v.prime.pos
  unit := mixed_unit T U.integral
  dense := by
    have hd : mixed_dense T U.integral := by
      obtain ⟨n, hn, A, x, he⟩ := hu.1
      rw [he]
      exact mixed_generate x
    intro R hR hc hr
    refine hd R hR (fun u ↦ hc u.val) (fun u h ↦ ⟨_, hc u.val⁻¹, ?_⟩) hr
    exact (map_mul U.toK u.val u.val⁻¹).symm.trans
      ((congrArg U.toK (mul_inv_cancel₀ h)).trans (map_one _))

private theorem mixed_root {U Q : LocalTestOverX M v.w} (T : TowerParameter v M)
    (f : LocalTestOverX.Hom U Q) (n : ℕ) :
    f.hom.toRingHom (T.root U.integral n) = T.root Q.integral n :=
  map_root T (W := U.integral) (Z := Q.integral) ⟨f.toHom, congrArg (fun p ↦ RingHom.comp p (v.w.adicCompletionIntegers H).subtype)
    f.comm_toK⟩ n

private theorem mixed_hom {U Q : LocalTestOverX M v.w} (hu : mixed_chart T U)
    (f g : LocalTestOverX.Hom U Q) : f = g := by
  apply LocalTestOverX.Hom.ext
  apply UniformTateTest.Hom.ext
  apply RingHom.ext
  refine (mixed_coords hu).dense (f.hom.toRingHom.eqLocus g.hom.toRingHom)
    (isClosed_eq f.hom.continuous_toRingHom g.hom.continuous_toRingHom)
    (fun z ↦ RingHom.congr_fun (f.comm_toK.trans g.comm_toK.symm) z) ?_
  intro n a b w hw
  let z : Q.test.carrier := T.root Q.integral n
  have h (i : LocalTestOverX.Hom U Q) : i.hom.toRingHom w * z ^ a = z ^ b := by
    have hi : i.hom.toRingHom ((mixed_coords hu).t n) = z := mixed_root T i n
    have e := congrArg i.hom.toRingHom hw
    rwa [map_mul, map_pow, map_pow, hi] at e
  exact ((mixed_unit T Q.integral n).pow a).mul_left_inj.mp ((h f).trans (h g).symm)

variable {U W Z : LocalTestOverX M v.w}

private def mixed_join {w : HeightOneSpectrum (𝓞 H)} {U W Z : LocalTestOverX M w}
    (f : LocalTestOverX.Hom U W) (g : LocalTestOverX.Hom W Z) :
    LocalTestOverX.Hom U Z := by
  let i : U.toTestOverX ⟶ W.toTestOverX := f.toHom
  let j : W.toTestOverX ⟶ Z.toTestOverX := g.toHom
  refine ⟨i ≫ j, ?_⟩
  exact (RingHom.comp_assoc U.toK f.hom.toRingHom g.hom.toRingHom).trans
    ((congrArg g.hom.toRingHom.comp f.comm_toK).trans g.comm_toK)

variable {t : U.test.carrier} {ρ : ℝ}

private def changeTest (U : LocalTestOverX M v.w) {A : UniformTateTest (𝓞 H)}
    (f : U.test ⟶ A) (pt : PuncturedTowerPoint M.action A) : LocalTestOverX M v.w where
  test := A
  pt := pt
  toK := f.toRingHom.comp U.toK
  continuous_toK := f.continuous_toRingHom.comp U.continuous_toK
  toK_map_plus b hb := f.map_mem_plus _ (U.toK_map_plus b hb)
  toK_comp_algebraMapB := by
    rw [RingHom.comp_assoc, U.toK_comp_algebraMapB, f.commutes]

-- Choose the map to the residue field with its underlying ring map explicit.
private def resTestHom (x : RankOneSpectrum U.test t ρ) (h : 0 < ρ) (h' : ρ < 1) :
    U.test ⟶ x.residueFieldTest h h' where
  toRingHom := x.residueMap
  continuous_toRingHom := x.continuous_residueMap
  map_mem_plus a ha := (x.norm_residueMap a).trans_le (x.le_one_on_plus a ha)
  commutes := rfl

private def resLocal (x : RankOneSpectrum U.test t ρ) (h : 0 < ρ) (h' : ρ < 1) :
    LocalTestOverX M v.w :=
  let i := resTestHom (U := U) x h h'
  changeTest U i (U.pt.map i)

private def resLocalHom (x : RankOneSpectrum U.test t ρ) (h : 0 < ρ) (h' : ρ < 1) :
    LocalTestOverX.Hom U (resLocal (U := U) x h h') :=
  ⟨⟨resTestHom (U := U) x h h', rfl⟩, rfl⟩

-- Pull a field point back to the chart and compare the two completed residue fields.
private theorem resFactor (f : LocalTestOverX.Hom U Z)
    (q : RankOneSpectrum Z.test (f.hom.toRingHom t) ρ) (h : 0 < ρ) (h' : ρ < 1) :
    ∃ (x : RankOneSpectrum U.test t ρ)
      (m : LocalTestOverX.Hom (resLocal (U := U) x h h') (resLocal (U := Z) q h h'))
      (k : x.CompletedResidueField →+* q.CompletedResidueField),
      m.hom.toRingHom = k ∧ Isometry k ∧
        ∀ a, k (x.residueMap a) = q.residueMap (f.hom.toRingHom a) := by
  let s : MulRingSeminorm U.test.carrier :=
    { toFun := fun b ↦ q.seminorm (f.hom.toRingHom b)
      map_zero' := by rw [map_zero, map_zero]
      add_le' := fun b c ↦ by rw [map_add]; exact map_add_le_add _ _ _
      neg' := fun b ↦ by rw [map_neg]; exact map_neg_eq_map _ _
      map_one' := by rw [map_one, map_one]
      map_mul' := fun b c ↦ by rw [map_mul, map_mul] }
  let x : RankOneSpectrum U.test t ρ :=
    ⟨s, q.continuous_seminorm.comp f.hom.continuous_toRingHom,
      fun a ha ↦ q.le_one_on_plus _ (f.hom.map_mem_plus a ha), q.normalized⟩
  obtain ⟨k, hk, he⟩ := Torsion.extendResidue x (q.residueMap.comp f.hom.toRingHom)
    (fun a ↦ q.norm_residueMap _)
  let φ : x.residueFieldTest h h' ⟶ q.residueFieldTest h h' :=
    { toRingHom := k
      continuous_toRingHom := hk.continuous
      map_mem_plus := fun a ha ↦ (hk.norm_map_of_map_zero (map_zero k) a).trans_le ha
      commutes := RingHom.ext fun b ↦ (he _).trans
        (congrArg q.residueMap (RingHom.congr_fun f.hom.commutes b)) }
  refine ⟨x, ⟨⟨φ, PuncturedTowerPoint.ext (funext fun n ↦ ?_)⟩, RingHom.ext fun a ↦ ?_⟩,
    k, rfl, hk, he⟩
  · exact (he _).trans (congrArg q.residueMap (congrArg (fun p ↦ p.coord n) f.map_pt))
  · exact (he _).trans (congrArg q.residueMap (RingHom.congr_fun f.comm_toK a))

private theorem mapLog (f : LocalTestOverX.Hom W Z) :
    f.hom.toRingHom (evalIdealLog W (W.pt.coord 1)) = evalIdealLog Z (Z.pt.coord 1) := by
  have he : f.hom.toRingHom (W.pt.coord 1) = Z.pt.coord 1 :=
    congrArg (fun p ↦ p.coord 1) f.map_pt
  rw [evalIdealLog_map f _ (W.pt.isTopologicallyNilpotent 1), he]

-- A section over the complement is given on all log-unit tests under U.
private structure ChartRep (U : LocalTestOverX M v.w) where
  alg : CommAlgCat.FiniteEtale.{u} U.test.carrier
  value : ∀ {W : LocalTestOverX M v.w} (f : LocalTestOverX.Hom U W),
    IsUnit (evalIdealLog W (W.pt.coord 1)) →
    letI := f.hom.toRingHom.toAlgebra
    alg.obj →ₐ[U.test.carrier] W.test.carrier
  natural : ∀ {W Z : LocalTestOverX M v.w} (f : LocalTestOverX.Hom U W)
    (g : LocalTestOverX.Hom W Z) (hw : IsUnit (evalIdealLog W (W.pt.coord 1)))
    (hz : IsUnit (evalIdealLog Z (Z.pt.coord 1))) (b : alg.obj),
    g.hom.toRingHom (value f hw b) = value (mixed_join f g) hz b

-- The partial section is evaluated only at residue fields with invertible log.
private def logPoint (J : ChartRep U) (x : RankOneSpectrum U.test t ρ)
    (h : 0 < ρ) (h' : ρ < 1)
    (hx : let X := resLocal (U := U) x h h'; IsUnit (evalIdealLog X (X.pt.coord 1))) :
    letI := x.residueMap.toAlgebra
    J.alg.obj →ₐ[U.test.carrier] x.CompletedResidueField :=
  J.value (resLocalHom (U := U) x h h') hx

open Filter Topology

private def logDomain (U : LocalTestOverX M v.w) {t : U.test.carrier}
    (h : 0 < ρ) (h' : ρ < 1) (x : RankOneSpectrum U.test t ρ) : Prop :=
  let X := resLocal (U := U) x h h'
  IsUnit (evalIdealLog X (X.pt.coord 1))

private theorem logDomain_iff (h : 0 < ρ) (h' : ρ < 1) (x : RankOneSpectrum U.test t ρ) :
    logDomain U h h' x ↔ x.seminorm (evalIdealLog U (U.pt.coord 1)) ≠ 0 := by
  let i := resLocalHom (U := U) x h h'
  let X := resLocal (U := U) x h h'
  have hf : IsField X.test.carrier := Field.toIsField x.CompletedResidueField
  let := hf.toField
  have hn (a : U.test.carrier) : IsUnit (i.hom.toRingHom a) ↔ x.seminorm a ≠ 0 := by
    rw [isUnit_iff_ne_zero, ← x.norm_residueMap, norm_ne_zero_iff]
    exact Iff.rfl
  exact (iff_of_eq (congrArg IsUnit (mapLog i).symm)).trans (hn _)

private theorem logDomain_nonempty (hu : mixed_chart T U) (ht : Huber.IsPseudoUniformizer t)
    (h : 0 < ρ) (h' : ρ < 1) : ∃ x : RankOneSpectrum U.test t ρ, logDomain U h h' x := by
  obtain ⟨L, ⟨φ⟩⟩ := hu.2
  have : Nontrivial L.toLocalTestOverX.test.carrier := L.nontrivial
  let a := evalIdealLog U (U.pt.coord 1)
  have ha : a ≠ 0 := fun ha ↦ L.isUnit_log_h.ne_zero
    ((mapLog φ).symm.trans ((congrArg φ.hom.toRingHom ha).trans (map_zero _)))
  obtain ⟨_, hn, _, _, _, _, hz, _⟩ :=
    normalizedSpectralNorm_spec U.test t ht.isUnit ht.isTopologicallyNilpotent ρ h h'
  by_contra he
  apply ha
  apply (hz a).mp
  refine le_antisymm ?_ (hn a)
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨x, rfl⟩
  exact (not_ne_iff.mp fun hne ↦ he ⟨x, (logDomain_iff (U := U) h h' x).mpr hne⟩).le

private def logGraph (J : ChartRep U) (t : U.test.carrier) (h : 0 < ρ) (h' : ρ < 1) :
    Set (RankOneSpectrumOver U.test t ρ J.alg.obj) :=
  {y | ∃ (x : RankOneSpectrum U.test t ρ) (hx : logDomain U h h' x),
    x.liftPoint (logPoint J x h h' hx) = y}

private theorem logGraph_fibre (J : ChartRep U) (h : 0 < ρ) (h' : ρ < 1)
    (x : RankOneSpectrum U.test t ρ) (hx : logDomain U h h' x)
    (y : RankOneSpectrumOver U.test t ρ J.alg.obj) (hy : Torsion.overPoint y x) :
    x.liftPoint (logPoint J x h h' hx) = y ↔ y ∈ logGraph J t h h' := by
  refine ⟨fun he ↦ ⟨x, hx, he⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  have he := Torsion.over_lift z (logPoint J z h h' hz)
  have : z = x := RankOneSpectrum.ext (MulRingSeminorm.ext fun a ↦ (he a).symm.trans (hy a))
  subst z
  rfl

private theorem logValue_res (hu : mixed_chart T U) (J : ChartRep U)
    (f : LocalTestOverX.Hom U W) (hw : IsUnit (evalIdealLog W (W.pt.coord 1)))
    (h : 0 < ρ) (h' : ρ < 1) (q : RankOneSpectrum W.test (f.hom.toRingHom t) ρ) :
    ∃ (x : RankOneSpectrum U.test t ρ) (hx : logDomain U h h' x)
      (k : x.CompletedResidueField →+* q.CompletedResidueField), Isometry k ∧
      (∀ a, k (x.residueMap a) = q.residueMap (f.hom.toRingHom a)) ∧
      ∀ b : J.alg.obj, k (logPoint J x h h' hx b) = q.residueMap (J.value f hw b) := by
  obtain ⟨x, m, k, hm, hk, he⟩ := resFactor f q h h'
  let X := resLocal (U := U) x h h'
  let Q := resLocal (U := W) q h h'
  let i := resLocalHom (U := U) x h h'
  let j := resLocalHom (U := W) q h h'
  have hn : Nontrivial Q.test.carrier := inferInstanceAs (Nontrivial q.CompletedResidueField)
  have hq : IsUnit (evalIdealLog Q (Q.pt.coord 1)) :=
    (mapLog j) ▸ hw.map j.hom.toRingHom
  have hx : IsUnit (evalIdealLog X (X.pt.coord 1)) := by
    have hf : IsField X.test.carrier := Field.toIsField x.CompletedResidueField
    let := hf.toField
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hq.ne_zero ?_
    rw [← mapLog m, h0, map_zero]
  refine ⟨x, hx, k, hk, he, fun b ↦ ?_⟩
  have h1 := J.natural i m hx hq b
  rw [hm, mixed_hom (Q := Q) hu (mixed_join i m) (mixed_join f j)] at h1
  exact h1.trans (J.natural f j hw hq b).symm

private theorem logGraph_image (hu : mixed_chart T U) (J : ChartRep U)
    (f : LocalTestOverX.Hom U W) (hw : IsUnit (evalIdealLog W (W.pt.coord 1)))
    (h : 0 < ρ) (h' : ρ < 1) (q : RankOneSpectrum W.test (f.hom.toRingHom t) ρ) :
    ∃ y ∈ logGraph J t h h',
      (∀ b, y.seminorm b = q.seminorm (J.value f hw b)) ∧
      ∀ a, y.seminorm (algebraMap U.test.carrier J.alg.obj a) =
        q.seminorm (f.hom.toRingHom a) := by
  obtain ⟨x, hx, k, hk, he, hm⟩ := logValue_res hu J f hw h h' q
  let s := logPoint J x h h' hx
  refine ⟨x.liftPoint s, ⟨x, hx, rfl⟩, fun b ↦ ?_, fun a ↦ ?_⟩
  · rw [x.liftPoint_seminorm, ← hk.norm_map_of_map_zero (map_zero k), hm, q.norm_residueMap]
  · rw [over_lift x s a, ← x.norm_residueMap, ← hk.norm_map_of_map_zero (map_zero k),
      he, q.norm_residueMap]

-- The residue-field sections come from a single test on each closed
-- subdomain with a positive lower bound for the absolute value of the log.
private theorem logGraph_closed (hu : mixed_chart T U) (J : ChartRep U)
    (ht : Huber.IsPseudoUniformizer t) (h : 0 < ρ) (h' : ρ < 1) (δ : ℝ) (hδ : 0 < δ) :
    IsClosed {y | y ∈ logGraph J t h h' ∧
      δ ≤ y.seminorm (algebraMap U.test.carrier J.alg.obj (evalIdealLog U (U.pt.coord 1)))} := by
  let a := evalIdealLog U (U.pt.coord 1)
  obtain ⟨A, f, ha, hf⟩ := bounded_product ht h h' a hδ
  let W := changeTest U f (U.pt.map f)
  let i : LocalTestOverX.Hom U W := ⟨⟨f, rfl⟩, rfl⟩
  have hw : IsUnit (evalIdealLog W (W.pt.coord 1)) := (mapLog i) ▸ ha
  let X := RankOneSpectrum W.test (i.hom.toRingHom t) ρ
  have : CompactSpace X := RankOneSpectrum.compactSpace_rankOneSpectrum
    (ht.map f.continuous_toRingHom) h h'
  let Y := RankOneSpectrumOver U.test t ρ J.alg.obj
  have : T2Space Y := by
    let i : Y → J.alg.obj → ℝ := fun y b ↦ y.seminorm b
    have hi : Topology.IsInducing i := ⟨rfl⟩
    have hinj : Function.Injective i := fun _ _ e ↦ RankOneSpectrumOver.ext (DFunLike.coe_injective e)
    exact (⟨hi, hinj⟩ : Topology.IsEmbedding i).t2Space
  choose π hπ hv hb using logGraph_image hu J i hw (t := t) h h'
  have hc : Continuous π := by
    refine continuous_induced_rng.mpr (continuous_pi fun b ↦ ?_)
    exact ((continuous_apply (J.value i hw b)).comp continuous_induced_dom).congr
      fun q ↦ (hv q b).symm
  let b := algebraMap U.test.carrier J.alg.obj a
  have hY : Continuous (fun y : Y ↦ y.seminorm b) := (continuous_apply b).comp continuous_induced_dom
  suffices {y | y ∈ logGraph J t h h' ∧ δ ≤ y.seminorm b} =
      Set.range π ∩ {y | δ ≤ y.seminorm b} by
    rw [this]
    exact (isCompact_range hc).isClosed.inter (isClosed_le continuous_const hY)
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hle⟩
    have hxa := over_lift x (logPoint J x h h' hx) a
    obtain ⟨q, hq⟩ := hf x (hle.trans_eq hxa)
    have ho : overPoint (π q) x := fun z ↦ (hb q z).trans (hq z)
    exact ⟨⟨q, ((logGraph_fibre J h h' x hx _ ho).mpr (hπ q)).symm⟩, hle⟩
  · rintro ⟨⟨q, rfl⟩, hle⟩
    exact ⟨hπ q, hle⟩

-- A logarithm zero has algebraic division coordinates. Under a Gauss
-- motion each of them must therefore be unchanged. Naturality of the
-- tower evaluation then forces the radius to be zero.
private theorem mixed_avoids (hu : mixed_chart T U) (J : ChartRep U)
    (h : 0 < ρ) (h' : ρ < 1) :
    Avoids U.test (mixed_coords hu) ρ J.alg.obj (evalIdealLog U (U.pt.coord 1)) := by
  intro K _ _ _ f g y x hf hg m hr hz
  let ι := algebraMap U.test.carrier J.alg.obj
  let D := mixed_coords hu
  have hc := cont_base (D := D) hf
  have ht : ‖f (ι (D.t 0))‖ = ‖g (D.t 0)‖ :=
    ((hf _).trans y.normalized).trans ((hg _).trans x.normalized).symm
  have hg' (a) (ha : a ∈ U.test.plus) : ‖g a‖ ≤ 1 := (hg _).trans_le (x.le_one_on_plus a ha)
  have hn : ‖g (D.t 0)‖ = ρ := (hg _).trans x.normalized
  let A := normedFieldTest K (g (D.t 0)) (hn.trans_lt h')
    (norm_pos_iff.mp (h.trans_eq hn.symm)) (g.comp U.test.algebraMapB)
    (fun b ↦ hg' _ (U.test.map_mem_plus b))
  let i : U.test ⟶ A := ⟨g, m.cont, hg', rfl⟩
  have hbase : g.comp U.toK = (f.comp ι).comp U.toK := RingHom.ext m.base
  let j : U.test ⟶ A :=
    { toRingHom := f.comp ι
      continuous_toRingHom := hc
      map_mem_plus := fun a ha ↦ (hf _).trans_le (y.le_one_on_plus a ha)
      commutes := by
        show (f.comp ι).comp U.test.algebraMapB = g.comp U.test.algebraMapB
        rw [← U.toK_comp_algebraMapB, ← RingHom.comp_assoc, ← hbase, RingHom.comp_assoc] }
  let W := changeTest U i (U.pt.map i)
  let p : LocalTestOverX.Hom U W := ⟨⟨i, rfl⟩, rfl⟩
  have hzero : evalIdealLog W (W.pt.coord 1) = 0 := (mapLog p).symm.trans hz
  have hp : U.pt.map j = W.pt := by
    refine PuncturedTowerPoint.ext (funext fun n ↦ ?_)
    exact (m.integral hc ht (U.pt.coord n)
      (log_zero_algebraic v W (Field.toIsField K) hzero n)).symm
  let q : LocalTestOverX.Hom U W := ⟨⟨j, hp⟩, hbase.symm⟩
  have he : g (D.t 0) = f (ι (D.t 0)) := (mixed_root T p 0).trans (mixed_root T q 0).symm
  exact (norm_pos_iff.mp hr) (sub_eq_zero.mpr he)

-- Multiplication of the zeroth root by a unit of the plus ring preserves
-- both rational inequalities of the band.
private theorem mixed_change_factors {W Z : IntegralLocalTest M v.w}
    {l r : ℚ} {hl : 0 < l} {hlr : l < r} (i : W.test ⟶ Z.test)
    (hp : i.toRingHom (W.toV v.π) = Z.toV v.π)
    {u z : Z.test.carrier} (hu : u ∈ Z.test.plus) (hz : z ∈ Z.test.plus)
    (h₁ : i.toRingHom (T.root W 0) = T.root Z 0 * u)
    (h₂ : T.root Z 0 = i.toRingHom (T.root W 0) * z)
    (hf : Factors T W (.mixed l r hl hlr)) : Factors T Z (.mixed l r hl hlr) := by
  obtain ⟨hπ, ⟨a, ha, h⟩, ⟨b, hb, h'⟩⟩ := hf
  refine ⟨hp ▸ hπ.map i.toRingHom, ⟨u ^ l.num.toNat * i.toRingHom a,
    Z.test.plus.mul_mem (Z.test.plus.pow_mem hu _) (i.map_mem_plus _ ha), ?_⟩,
    ⟨i.toRingHom b * z ^ r.num.toNat,
      Z.test.plus.mul_mem (i.map_mem_plus _ hb) (Z.test.plus.pow_mem hz _), ?_⟩⟩
  · rw [← hp, ← map_pow, h, map_mul, map_pow, h₁, mul_pow, mul_assoc]
  · rw [h₂, mul_pow, ← map_pow, h', map_mul, map_pow, hp, mul_assoc]

-- Realize the new tower by a second map out of the same chart.
private theorem mixed_lift (hu : mixed_chart T U) {A : UniformTateTest (𝓞 H)}
    (i : U.test ⟶ A) (b : ℕ → A.carrier)
    (hb : ∀ n, b (n + 1) ^ v.p = b n) (hb₀ : IsUnit (b 0)) (ht : IsTopologicallyNilpotent (b 0))
    {u z : A.carrier} (h₁ : u ∈ A.plus) (h₂ : z ∈ A.plus)
    (he : i.toRingHom (T.root U.integral 0) = b 0 * u)
    (he' : b 0 = i.toRingHom (T.root U.integral 0) * z) :
    ∃ j : U.test ⟶ A, (∀ n, j.toRingHom (T.root U.integral n) = b n) ∧
      ∀ c, j.toRingHom (U.toK c) = i.toRingHom (U.toK c) := by
  have hn (n) : IsTopologicallyNilpotent (b n) := by
    induction n with
    | zero => exact ht
    | succ n ih => exact (isTopologicallyNilpotent_pow_iff v.prime.ne_zero).mp (hb n ▸ ih)
  let φ := i.toRingHom.comp U.integral.toV
  have hc : φ.comp (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)) = A.algebraMapB := by
    exact RingHom.ext fun z ↦ (congrArg i.toRingHom (RingHom.congr_fun U.integral.commutes z)).trans
      (RingHom.congr_fun i.commutes z)
  obtain ⟨pt, hpt⟩ := LocalCompletion.GeometricBand.division_of_roots T A φ
    (i.continuous_toRingHom.comp U.integral.continuous_toV)
    (fun a ↦ i.map_mem_plus _ (U.integral.map_plus a)) hc b hb₀ hn hb
  let W := changeTest U i pt
  have ht' (n) : T.root W.integral n = b n := hpt n
  obtain ⟨n, hn', A', x, hx⟩ := hu.1
  have hf : Factors T U.integral (mixed_band n hn') := by
    rw [hx]
    exact (x.factor_iff _).mpr ⟨⟨𝟙 x.testOverV.toTestOverX, rfl⟩⟩
  have hf' : Factors T W.integral (mixed_band n hn') := by
    refine mixed_change_factors (T := T) (W := U.integral) (Z := W.integral)
      i rfl h₁ h₂ ?_ ?_ hf
    · exact he.trans (congrArg (· * u) (ht' 0).symm)
    · exact (ht' 0).trans he'
  obtain ⟨j⟩ := mixed_factor x hx hf'
  exact ⟨j.hom, fun m ↦ (mixed_root T j m).trans (ht' m), RingHom.congr_fun j.comm_toK⟩

-- Normalize the displaced tower by the same zeroth norm as the original point.
private theorem mixed_movable (hu : mixed_chart T U) (J : ChartRep U)
    (h : 0 < ρ) (h' : ρ < 1) : Movable U.test (mixed_coords hu) ρ J.alg.obj := by
  intro y r hr hr'
  let D := mixed_coords hu
  let ι := algebraMap U.test.carrier J.alg.obj
  have hn (n : ℕ) : y.seminorm n ≤ 1 := by
    rw [← map_natCast ι]
    exact y.le_one_on_plus _ (natCast_mem U.test.plus n)
  have hy : y.seminorm (ι (D.t 0)) = ρ := y.normalized
  obtain ⟨K, _, _, _, f, b, hf, hb, h₀, hd, hg⟩ :=
    gaussTower y.seminorm hn D.pos (fun n ↦ ι (D.t n)) (fun n ↦ by rw [← map_pow, D.step])
      (h.trans_eq hy.symm) (hy.trans_lt h') r hr.le (hr'.le.trans_eq hy.symm)
  let a := f (ι (D.t 0))
  have ha : ‖a‖ = ρ := (hf _).trans hy
  have he : ‖b 0‖ = ρ := h₀.trans hy
  have ha' : 0 < ‖a‖ := h.trans_eq ha.symm
  have he' : 0 < ‖b 0‖ := h.trans_eq he.symm
  let e := f.comp ι
  have hep (a) (ha : a ∈ U.test.plus) : ‖e a‖ ≤ 1 :=
    (hf _).trans_le (y.le_one_on_plus a ha)
  let A := normedFieldTest K (b 0) (he.trans_lt h') (norm_pos_iff.mp he')
    (e.comp U.test.algebraMapB) (fun b ↦ hep _ (U.test.map_mem_plus b))
  let i : U.test ⟶ A := ⟨e, cont_base (K := K) (D := D) hf, hep, rfl⟩
  obtain ⟨j, hj, hc⟩ := mixed_lift hu i b hb (norm_pos_iff.mp he').isUnit
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (he.trans_lt h')) (u := a / b 0) (z := b 0 / a)
    (quotient_norm_le_one he' (ha.trans he.symm).le)
    (quotient_norm_le_one ha' (he.trans ha.symm).le)
    (mul_div_cancel₀ a (norm_pos_iff.mp he')).symm (mul_div_cancel₀ (b 0) (norm_pos_iff.mp ha')).symm
  let g : U.test.carrier →+* K := j.toRingHom
  have hgt (n) : g (D.t n) = b n := hj n
  let s : MulRingSeminorm U.test.carrier :=
    { toFun := fun z ↦ ‖g z‖
      map_zero' := by rw [map_zero, norm_zero]
      map_one' := by rw [map_one, norm_one]
      add_le' := fun a b ↦ by rw [map_add]; exact norm_add_le _ _
      neg' := fun a ↦ by rw [map_neg, norm_neg]
      map_mul' := fun a b ↦ by rw [map_mul, norm_mul] }
  have cg : Continuous g := j.continuous_toRingHom
  let x : RankOneSpectrum U.test (D.t 0) ρ :=
    ⟨s, continuous_norm.comp cg, j.map_mem_plus, (congrArg (fun z : K ↦ ‖z‖) (hgt 0)).trans he⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, f, g, x, hf, fun _ ↦ rfl,
    ⟨hc, cg, fun n ↦ ?_⟩, ?_⟩
  · rw [hgt]
    exact hg n
  · rw [hgt]
    exact hd

private theorem mixed_extend (hu : mixed_chart T U) (J : ChartRep U)
    (h : 0 < ρ) (h' : ρ < 1) :
    ∃ s : J.alg.obj →ₐ[U.test.carrier] U.test.carrier,
      ∀ (W : LocalTestOverX M v.w) (f : LocalTestOverX.Hom U W)
        (hw : IsUnit (evalIdealLog W (W.pt.coord 1))) (b : J.alg.obj),
        f.hom.toRingHom (s b) = J.value f hw b := by
  let D := mixed_coords hu
  let t := D.t 0
  have ht : Huber.IsPseudoUniformizer t := T.punctured U.integral
  let a := evalIdealLog U (U.pt.coord 1)
  have hg : PartialGraph U.test D ρ J.alg.obj a (logGraph J t h h') := by
    refine ⟨logGraph_closed hu J ht h h', fun x hx ↦ ?_⟩
    have hx' := (logDomain_iff (U := U) h h' x).mpr hx
    exact ⟨logPoint J x h h' hx', logGraph_fibre J h h' x hx'⟩
  obtain ⟨V, hV, he⟩ := extend_graph ht h h' hg (mixed_movable hu J h h')
    (mixed_avoids hu J h h')
  have : IsDomain U.test.carrier := by
    obtain ⟨n, hn, A, x, hx⟩ := hu.1
    suffices IsDomain U.integral.test.carrier from this
    rw [hx]
    exact A.domain
  have hv (x : RankOneSpectrum U.test t ρ) (hx : logDomain U h h' x)
      (y : RankOneSpectrumOver U.test t ρ J.alg.obj) (hy : overPoint y x) :
      x.liftPoint (logPoint J x h h' hx) = y ↔ y ∈ V :=
    (logGraph_fibre J h h' x hx y hy).trans
      (he y (fun h0 ↦ (logDomain_iff (U := U) h h' x).mp hx ((hy _).symm.trans h0))).symm
  obtain ⟨s, hs⟩ := partial_section ht h h' (logDomain U h h')
    (logDomain_nonempty hu ht h h') (fun x hx ↦ logPoint J x h h' hx) _ hV hv
  refine ⟨s, fun W f hw b ↦ ?_⟩
  have ht' := ht.map f.hom.continuous_toRingHom
  let a := f.hom.toRingHom (s b) - J.value f hw b
  obtain ⟨_, hn, _, _, _, _, hz, _⟩ :=
    normalizedSpectralNorm_spec W.test _ ht'.isUnit ht'.isTopologicallyNilpotent ρ h h'
  apply sub_eq_zero.mp
  apply (hz a).mp
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (hn a)
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx, k, _, he, hv⟩ := logValue_res hu J f hw h h' q
  have eq := (he (s b)).symm.trans ((congrArg k (hs x hx b)).trans (hv b))
  change q.seminorm a ≤ 0
  rw [← q.norm_residueMap]
  dsimp only [a]
  rw [map_sub, eq, sub_self, norm_zero]

section Represented

open LargeGenericTest Algebra.FormallyUnramified

variable {S : Transport M} {w : HeightOneSpectrum (𝓞 H)}

/-- The unique isomorphism over the empty test. -/
public theorem empty_value {U : LargeGenericTest M} (R : Rep S U) (h : Subsingleton U.test.carrier) :
    ∃! _ : S.I U, True := by
  let p := R.points (V := U) (𝟙 U.toTestOverX)
  let x : R.alg.obj →ₐ[U.test.carrier] U.test.carrier :=
    { toFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ h.elim _ _
      map_mul' := fun _ _ ↦ h.elim _ _
      map_one' := h.elim _ _
      map_zero' := rfl
      commutes' := fun _ ↦ h.elim _ _ }
  exact ⟨p x, trivial, fun y _ ↦ p.symm.injective (AlgHom.ext fun _ ↦ h.elim _ _)⟩

/-- The given section on the open locus of a single local puncture. -/
public structure OpenSection (S : Transport M) (w : HeightOneSpectrum (𝓞 H)) where
  val : ∀ W : LocalTestOverX M w, IsUnit (evalIdealLog W (W.pt.coord 1)) → S.I (ofLocal W)
  natural : ∀ {W Z : LocalTestOverX M w} (p : LocalTestOverX.Hom W Z) (hw hz),
    S.pull p.toHom (val W hw) = val Z hz

/-- Characterization of an extension by all its pullbacks on the open. -/
@[expose] public def OpenSection.Good (L : OpenSection S w) (W : LocalTestOverX M w)
    (x : S.I (ofLocal W)) : Prop :=
  ∀ (Z : LocalTestOverX M w) (p : LocalTestOverX.Hom W Z) (hz : IsUnit (evalIdealLog Z (Z.pt.coord 1))),
    S.pull p.toHom x = L.val Z hz

private theorem good_pull {W Z : LocalTestOverX M w} {L : OpenSection S w}
    (p : LocalTestOverX.Hom W Z) {x} (hx : L.Good W x) :
    L.Good Z (S.pull p.toHom x) := by
  intro Q q h
  erw [S.comp]
  exact hx Q (mixed_join p q) h

private theorem decode {U V W : LargeGenericTest M} (R : Rep S U)
    (f : U.toTestOverX ⟶ V.toTestOverX) (g : V.toTestOverX ⟶ W.toTestOverX)
    (x : S.I V) (y : S.I W) (h : S.pull g x = y) (b : R.alg.obj) :
    g.hom.toRingHom ((R.points (V := V) f).symm x b) =
      (R.points (V := W) (f ≫ g)).symm y b := by
  let := f.hom.toRingHom.toAlgebra
  let := (f ≫ g).hom.toRingHom.toAlgebra
  have he := R.comp (V := V) (W := W) f g _ rfl ((R.points (V := V) f).symm x)
  rw [Equiv.apply_symm_apply, h] at he
  exact DFunLike.congr_fun ((R.points (V := W) (f ≫ g)).eq_symm_apply.mpr he) b

private def chartRep (R : Rep S (ofLocal U)) (L : OpenSection S v.w) : ChartRep U where
  alg := R.alg
  value {W} f h := (R.points (V := ofLocal W) f.toHom).symm (L.val W h)
  natural {W Z} f g hw hz b := by
    exact decode (V := ofLocal W) (W := ofLocal Z) R f.toHom g.toHom _ _ (L.natural g hw hz) b

private theorem point_pull {U V : LargeGenericTest M} (R : Rep S U)
    (p : U.toTestOverX ⟶ V.toTestOverX) (s : R.alg.obj →ₐ[U.test.carrier] U.test.carrier) :
    letI := p.hom.toRingHom.toAlgebra
    R.points (V := V) p ((Algebra.ofId U.test.carrier V.test.carrier).comp s) =
      S.pull p (R.points (V := U) (𝟙 U.toTestOverX) s) :=
  R.comp (V := U) (W := V) (𝟙 U.toTestOverX) p p (Category.id_comp p) s

private theorem matches_section {U V : LargeGenericTest M} (R : Rep S U)
    (f : U.toTestOverX ⟶ V.toTestOverX) (s : R.alg.obj →ₐ[U.test.carrier] U.test.carrier)
    (x : S.I V) (h : ∀ b, f.hom.toRingHom (s b) = (R.points (V := V) f).symm x b) :
    S.pull f (R.points (V := U) (𝟙 U.toTestOverX) s) = x := by
  let := f.hom.toRingHom.toAlgebra
  refine (point_pull (V := V) R f s).symm.trans ?_
  apply (R.points (V := V) f).eq_symm_apply.mp
  exact AlgHom.ext h

/-- Paper: Complete IV.1.5.1, pp. 388–389. The equality locus of two
sections of a represented functor is cut out by an idempotent. -/
public theorem Rep.equalizer {U : LargeGenericTest M} (R : Rep S U) (x y : S.I U) :
    ∃ d : U.test.carrier, IsIdempotentElem d ∧
      ∀ {V : LargeGenericTest M} (f : U.toTestOverX ⟶ V.toTestOverX),
        S.pull (V := V) f x = S.pull f y ↔ f.hom.toRingHom d = 1 := by
  let p := R.points (V := U) (𝟙 U.toTestOverX)
  obtain ⟨r, rfl⟩ := p.surjective x
  obtain ⟨s, rfl⟩ := p.surjective y
  refine ⟨_, isIdempotentElem_equalizerIdempotent r s, ?_⟩
  intro V f
  let := f.hom.toRingHom.toAlgebra
  let φ := Algebra.ofId U.test.carrier V.test.carrier
  have h : S.pull (V := V) f (p r) = S.pull f (p s) ↔ φ.comp r = φ.comp s := by
    erw [← point_pull, ← point_pull, Equiv.apply_eq_iff_eq]
  erw [h, ← equalizerIdempotent_eq_one_iff, ← map_equalizerIdempotent r s φ]
  rfl

/-- Equality on one nonempty test detects equality over a domain. -/
private theorem rigid {U V : LargeGenericTest M} (R : Rep S U)
    (f : U.toTestOverX ⟶ V.toTestOverX) (hu : IsDomain U.test.carrier)
    (hv : Nontrivial V.test.carrier) :
    Function.Injective (S.pull (U := U) (V := V) f) := by
  intro x y h
  obtain ⟨d, hd, he⟩ := R.equalizer x y
  have hi := (he (V := V) f).mp h
  have ho := (IsIdempotentElem.iff_eq_zero_or_one.mp hd).resolve_left fun hz ↦ by
    rw [hz, map_zero] at hi
    exact zero_ne_one hi
  have hy := (he (V := U) (𝟙 U.toTestOverX)).mpr (by rw [ho, map_one])
  rwa [S.id, S.id] at hy

private theorem on_chart (R : Rep S (ofLocal U)) (L : OpenSection S v.w)
    (hu : mixed_chart T U) : ∃! x, L.Good U x := by
  obtain ⟨s, hs⟩ := mixed_extend hu (chartRep R L) (ρ := 1/2) (by norm_num) (by norm_num)
  let s' : R.alg.obj →ₐ[(ofLocal U).test.carrier] (ofLocal U).test.carrier := s
  let p := R.points (V := ofLocal U) (𝟙 U.toTestOverX)
  have hex : L.Good U (p s') := by
    intro W f hw
    exact matches_section (V := ofLocal W) R f.toHom s' _ (hs W f hw)
  refine ⟨_, hex, fun x hx ↦ ?_⟩
  obtain ⟨r, rfl⟩ := p.surjective x
  obtain ⟨W, ⟨f⟩⟩ := hu.2
  have : IsDomain U.test.carrier := by
    obtain ⟨n, hn, A, y, hy⟩ := hu.1
    suffices IsDomain U.integral.test.carrier from this
    rw [hy]
    exact A.domain
  exact rigid (V := ofLocal W.toLocalTestOverX) R f.toHom this W.nontrivial
    ((hx _ f W.isUnit_log_h).trans (hex _ f W.isUnit_log_h).symm)

/-- Natural extension on all tests at a fixed place. -/
@[expose] public def OpenSection.Extends (L : OpenSection S w)
    (k : ∀ W : LocalTestOverX M w, S.I (ofLocal W)) : Prop :=
  (∀ W, L.Good W (k W)) ∧
  ∀ {W Z : LocalTestOverX M w} (p : LocalTestOverX.Hom W Z), S.pull p.toHom (k W) = k Z

private theorem extend_at_place (R : ∀ U, Nonempty (Rep S U)) (L : OpenSection S v.w)
    (T : TowerParameter v M) : ∃! k, L.Extends k := by
  have chart := fun (U : LocalTestOverX M v.w) (hu : mixed_chart T U) ↦
    on_chart (R _).some L hu
  have value (W : LocalTestOverX M v.w) :
      ∃ x, L.Good W x ∧ ∀ U, mixed_chart T U → ∀ (f : LocalTestOverX.Hom U W) y,
        L.Good U y → S.pull f.toHom y = x := by
    obtain ⟨Z, hz, ⟨g⟩, _⟩ := mixed_common T W W
    obtain ⟨z, h⟩ := (chart Z hz).exists
    refine ⟨_, good_pull g h, fun U hu f y hy ↦ ?_⟩
    obtain ⟨P, hp, ⟨i⟩, ⟨j⟩⟩ := mixed_common T U Z
    obtain ⟨a, ha⟩ := (chart P hp).exists
    erw [(chart U hu).unique hy (good_pull i ha), (chart Z hz).unique h (good_pull j ha),
      S.comp, S.comp]
    exact congrArg (fun m : LocalTestOverX.Hom P W ↦ S.pull (V := ofLocal W) m.toHom a)
      (mixed_hom hp (mixed_join i f) (mixed_join j g))
  choose k hk using value
  refine ⟨k, ⟨fun W ↦ (hk W).1, ?_⟩, ?_⟩
  · intro W Z f
    obtain ⟨U, hu, ⟨i⟩, _⟩ := mixed_common T W W
    obtain ⟨x, hx⟩ := (chart U hu).exists
    erw [← (hk W).2 U hu i x hx, S.comp]
    exact (hk Z).2 U hu (mixed_join i f) x hx
  · intro l hl
    funext W
    obtain ⟨U, hu, ⟨i⟩, _⟩ := mixed_common T W W
    exact (hl.2 i).symm.trans ((hk W).2 U hu i _ (hl.1 U))

/-- Paper: Complete Lemma IV.1.4.2.1, pp. 386–387. The natural section of
a represented finite étale functor off the log zeros extends uniquely. -/
public theorem OpenSection.extend (R : ∀ U, Nonempty (Rep S U)) (L : OpenSection S w) :
    ∃! k, L.Extends k := by
  obtain ⟨v, rfl, _⟩ := chartPlace_exists w
  obtain ⟨T⟩ := towerParameter_nonempty v M
  exact extend_at_place R L T

end Represented

end Masullo.PartIV.Chapter1.LargeComparison
