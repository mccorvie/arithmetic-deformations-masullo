module

public import Masullo.PartIV.Chapter1.LocalChartTower
import Masullo.PartIV.Chapter1.LargeGenericLocus_FamilyTools_Imports

/-! Family restriction, horizontal factorization and boundary lifting for Complete IV.1.5.2. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1
open CategoryTheory Masullo.ADIII NumberField IsDedekindDomain Opposite TauCeti Filter
open scoped TensorProduct

universe u
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

/-- The supremum norm on a bounded family is bounded exactly when each coordinate is bounded. -/
theorem large_familyNorm_le_iff {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (a : BoundedProduct A) (r : ℝ) :
    BoundedProduct.norm A a ≤ r ↔ ∀ i, A.memberNorm i (a.val i) ≤ r := by
  obtain ⟨b, hb⟩ := a.property
  exact (csSup_le_iff ⟨b, Set.forall_mem_range.mpr hb⟩ (Set.range_nonempty _)).trans
    Set.forall_mem_range

/-- The continuous restriction to a cofinal subfamily, with its projections and boundary. -/
@[expose] def large_subfamilyMap {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (σ : ℕ → ℕ) (hσ : Tendsto σ cofinite cofinite) :
    {φ : familyTestObj A ⟶ familyTestObj (A.subfamily σ hσ) //
      φ.hom.toRingHom = subfamilyRingHom A σ hσ ∧
      (∀ i, φ ≫ familyTestProjHom (A.subfamily σ hσ) i = familyTestProjHom A (σ i)) ∧
      φ ≫ familyTestToHorizontalHom (A.subfamily σ hσ) = familyTestToHorizontalHom A} := by
  let T := A.subfamily σ hσ
  let f := subfamilyRingHom A σ hσ
  have hp (a : FamilyTestRing A) (i : ℕ) :
      (familyTestProj T i).toRingHom (f a) = (familyTestProj A (σ i)).toRingHom a :=
    (subfamilyRingHom_spec A σ hσ).1 a i
  have hn (a : FamilyTestRing A) : BoundedProduct.norm T (f a).val ≤ BoundedProduct.norm A a.val :=
    (large_familyNorm_le_iff T _ _).mpr fun i ↦ (congrArg (A.memberNorm (σ i)) (hp a i)).trans_le
      ((large_familyNorm_le_iff A _ _).mp le_rfl (σ i))
  have hc : Continuous f := by
    let : MetricSpace (FamilyTestRing A) := inferInstanceAs (MetricSpace (familyTestSubring A))
    let : MetricSpace (FamilyTestRing T) := inferInstanceAs (MetricSpace (familyTestSubring T))
    have h : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul]
      exact (congrArg (fun v : FamilyTestRing T ↦ BoundedProduct.norm T v.val)
        (f.map_sub a b)).symm.le.trans (hn (a - b))
    exact h.continuous
  have hext {a b : FamilyTestRing T}
      (h : ∀ i, (familyTestProj T i).toRingHom a = (familyTestProj T i).toRingHom b) : a = b :=
    Subtype.ext (Subtype.ext (funext h))
  let c : familyTest A ⟶ familyTest T :=
    { toRingHom := f
      continuous_toRingHom := hc
      map_mem_plus := fun a ha ↦ by
        obtain ⟨h, h'⟩ := (mem_compatiblePlus_iff A a).mp ha
        refine (mem_compatiblePlus_iff T _).mpr ⟨(hn a).trans h, fun i ↦ ?_⟩
        exact (hp a i).symm ▸ h' (σ i)
      commutes := RingHom.ext fun b ↦ hext fun i ↦ hp ((familyTest A).algebraMapB b) i }
  have hpt : (familyTestObj A).pt.map c = (familyTestObj T).pt := by
    apply PuncturedTowerPoint.ext
    funext m
    apply hext
    intro i
    exact (hp ((familyTestObj A).pt.coord m) i).trans
      ((congrArg (fun p ↦ p.coord m) ((familyTestObj_spec A).1 (σ i))).trans
        (congrArg (fun p ↦ p.coord m) ((familyTestObj_spec T).1 i)).symm)
  refine ⟨⟨c, hpt⟩, rfl, fun i ↦ ?_, ?_⟩
  · exact TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun a ↦ hp a i))
  · exact TestOverX.Hom.ext (UniformTateTest.Hom.ext (subfamilyRingHom_spec A σ hσ).2)

/-- Restriction to a cofinal subfamily as a map of tower tests. -/
theorem large_subfamily_map {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (σ : ℕ → ℕ) (hσ : Tendsto σ cofinite cofinite) :
    ∃ φ : familyTestObj A ⟶ familyTestObj (A.subfamily σ hσ),
      φ.hom.toRingHom = subfamilyRingHom A σ hσ ∧
      (∀ i, φ ≫ familyTestProjHom (A.subfamily σ hσ) i = familyTestProjHom A (σ i)) ∧
      φ ≫ familyTestToHorizontalHom (A.subfamily σ hσ) = familyTestToHorizontalHom A :=
  ⟨(large_subfamilyMap A σ hσ).val, (large_subfamilyMap A σ hσ).property⟩

/-- Paper: Complete Lemma IV.1.3.1.1, p. 384. Lift a tensor isomorphism from the boundary to a family tail. -/
theorem large_family_tensor_iso {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (E D : Type u) [CommRing E] [CommRing D]
    [Algebra (FamilyTestRing A) E] [Algebra (FamilyTestRing A) D]
    [Module.Finite (FamilyTestRing A) E] [Module.Finite (FamilyTestRing A) D]
    [Algebra.Etale (FamilyTestRing A) E] [Algebra.Etale (FamilyTestRing A) D] :
    letI : Algebra (FamilyTestRing A) (HorizontalField H) := (familyTestToHorizontal A).toRingHom.toAlgebra
    ∀ j : (HorizontalField H ⊗[FamilyTestRing A] E) ≃ₐ[HorizontalField H]
        (HorizontalField H ⊗[FamilyTestRing A] D),
      ∃ N : ℕ,
        letI : Algebra (FamilyTestRing A) (FamilyTestRing (A.tail N)) := (tailRingHom A N).toAlgebra
        let p : FamilyTestRing (A.tail N) →ₐ[FamilyTestRing A] HorizontalField H :=
          { (familyTestToHorizontal (A.tail N)).toRingHom with
            commutes' := RingHom.congr_fun (subfamilyRingHom_spec A (fun i ↦ i + N) _).2 }
        ∃ k : (FamilyTestRing (A.tail N) ⊗[FamilyTestRing A] E) ≃ₐ[FamilyTestRing (A.tail N)]
            (FamilyTestRing (A.tail N) ⊗[FamilyTestRing A] D),
          ∀ r, Algebra.TensorProduct.map p (AlgHom.id _ D) (k (1 ⊗ₜ[FamilyTestRing A] r)) =
            j (1 ⊗ₜ[FamilyTestRing A] r) := by
  let _ : Algebra (FamilyTestRing A) (HorizontalField H) := (familyTestToHorizontal A).toRingHom.toAlgebra
  dsimp only
  intro j
  obtain ⟨I, _, _, _, _, rep, hnatur⟩ := finiteEtale_isom_representable (R := FamilyTestRing A) E D
  let s₀ := (rep (HorizontalField H)).symm j
  obtain ⟨N, s, hs⟩ := tail_section_exists A I s₀
  let _ : Algebra (FamilyTestRing A) (FamilyTestRing (A.tail N)) := (tailRingHom A N).toAlgebra
  let p : FamilyTestRing (A.tail N) →ₐ[FamilyTestRing A] HorizontalField H :=
    { (familyTestToHorizontal (A.tail N)).toRingHom with
      commutes' := RingHom.congr_fun (subfamilyRingHom_spec A (fun i ↦ i + N) _).2 }
  refine ⟨N, rep _ s, fun r ↦ ?_⟩
  have hp : p.comp s = s₀ := AlgHom.ext hs
  have h := hnatur p s r
  rwa [hp, (rep _).apply_symm_apply j] at h

/-- Paper: Complete IV.1.5.1, p. 388. A sequence of places has a fixed-place or distinct-prime subsequence. -/
theorem large_family_place_dichotomy (v : ℕ → ChartPlace H) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ w, ∀ i, (v (σ i)).w = w) ∨ Function.Injective (fun i ↦ (v (σ i)).p)) := by
  classical
  let centre (i : ℕ) := (v i).w
  by_cases h : ∃ w, {i | centre i = w}.Infinite
  · obtain ⟨w, hw⟩ := h
    obtain ⟨σ, hσ, hwσ⟩ := Nat.exists_strictMono_subsequence (P := fun i ↦ centre i = w) fun N ↦ by
      obtain ⟨i, hi, hNi⟩ := hw.exists_gt N
      exact ⟨i, hNi, hi⟩
    exact ⟨σ, hσ, Or.inl ⟨w, hwσ⟩⟩
  · let p (i : ℕ) := (v i).p
    have hf (q : ℕ) : (p ⁻¹' {q}).Finite := by
      let S := p ⁻¹' {q}
      by_cases hS : S.Nonempty
      · obtain ⟨j, hj⟩ := hS
        have hjq : (v j).p = q := Set.mem_singleton_iff.mp hj
        have hq : (q : 𝓞 H) ≠ 0 := Nat.cast_ne_zero.mpr (hjq ▸ (v j).prime.ne_zero)
        apply Set.Finite.of_finite_fibers centre
        · exact (TauCeti.finite_setOf_mem_asIdeal hq).subset (by
            rintro _ ⟨i, hi, rfl⟩
            exact (Set.mem_singleton_iff.mp hi : (v i).p = q) ▸ (v i).above)
        · intro w _
          have hw : {i | centre i = w}.Finite := by
            by_contra hn
            exact h ⟨w, hn⟩
          exact hw.subset fun i hi ↦ hi.2
      · exact Set.finite_empty.subset fun i hi ↦ (hS ⟨i, hi⟩).elim
    have hp : Tendsto p cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton hf
    rw [Nat.cofinite_eq_atTop] at hp
    obtain ⟨σ, hσ, hpσ⟩ := strictMono_subseq_of_tendsto_atTop hp
    exact ⟨σ, hσ, Or.inr hpσ.injective⟩

section HorizontalFamily

variable {ρ : ℝ}

private theorem large_memberNorm_nonneg (A : AdmissibleFamily M ρ) (k : ℕ)
    (a : (A.member k).test.carrier) : 0 ≤ A.memberNorm k a :=
  Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm a

private theorem large_memberNorm_le_productNorm (A : AdmissibleFamily M ρ) (f : BoundedProduct A) (k : ℕ) :
    A.memberNorm k (BoundedProduct.eval A k f) ≤ BoundedProduct.norm A f := by
  obtain ⟨r, hr⟩ := f.property
  exact le_ciSup ⟨r, Set.forall_mem_range.mpr hr⟩ k

private theorem large_productNorm_nonneg (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    0 ≤ BoundedProduct.norm A f :=
  (large_memberNorm_nonneg A 0 _).trans (large_memberNorm_le_productNorm A f 0)

private theorem large_productNorm_mul_le (A : AdmissibleFamily M ρ) (f g : BoundedProduct A) :
    BoundedProduct.norm A (f * g) ≤ BoundedProduct.norm A f * BoundedProduct.norm A g := by
  refine ciSup_le fun k ↦ ?_
  have hm := (normalizedSpectralNorm_spec _ _ (A.isUnit_h k)
    ((A.member k).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).2.2.2.1
  have he := map_mul (BoundedProduct.eval A k) f g
  exact (congrArg (A.memberNorm k) he).trans_le ((hm _ _).trans
    (mul_le_mul (large_memberNorm_le_productNorm A f k) (large_memberNorm_le_productNorm A g k)
      (large_memberNorm_nonneg A k _) (large_productNorm_nonneg A f)))

private theorem large_quotientNorm_le_rep (B : AdmissibleFamily M ρ)
    (a : BoundedProduct B) : quotientNorm B (Ideal.Quotient.mk (vanishingIdeal B) a) ≤
      BoundedProduct.norm B a :=
  csInf_le ⟨0, by rintro _ ⟨b, _, rfl⟩; exact large_productNorm_nonneg B b⟩ ⟨a, rfl, rfl⟩

private theorem large_horizontalNorm_mul_inv (A : AdmissibleFamily M ρ) {s : HorizontalField H}
    (hs : s ≠ 0) : horizontalNorm H ρ s * horizontalNorm H ρ s⁻¹ = 1 := by
  let L := HorizontalField.toLaurentSeries H
  have hL := (map_ne_zero_iff L L.injective).mpr hs
  have hLi := (map_ne_zero_iff L L.injective).mpr (inv_ne_zero hs)
  have h := HahnSeries.order_mul hL hLi
  rw [← map_mul L, mul_inv_cancel₀ hs, map_one, HahnSeries.order_one] at h
  rw [horizontalNorm, horizontalNorm, ite_eq_right hs, ite_eq_right (inv_ne_zero hs),
    ← zpow_add₀ A.hρ₀.ne', ← h, zpow_zero]

private theorem large_quotient_isometry_of_le (B : AdmissibleFamily M ρ)
    (φ : HorizontalField H →+* (BoundedProduct B ⧸ vanishingIdeal B))
    (hupper : ∀ s, quotientNorm B (φ s) ≤ horizontalNorm H ρ s) (s : HorizontalField H) :
    quotientNorm B (φ s) = horizontalNorm H ρ s := by
  let qB := Ideal.Quotient.mk (vanishingIdeal B)
  have h₁ : quotientNorm B (1 : BoundedProduct B ⧸ vanishingIdeal B) = 1 := by
    simpa only [map_one, horizontalNorm, ite_eq_right one_ne_zero, HahnSeries.order_one, zpow_zero]
      using (familyBoundaryMap_spec B).2.2.1 (1 : HorizontalField H)
  by_cases hs : s = 0
  · simpa only [hs, map_zero] using (familyBoundaryMap_spec B).2.2.1 (0 : HorizontalField H)
  refine (hupper s).antisymm ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (φ s)
  refine le_csInf ⟨_, ⟨a, ha, rfl⟩⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  have hab (b : BoundedProduct B) (hb : qB b = φ s⁻¹) :
      1 ≤ BoundedProduct.norm B a * BoundedProduct.norm B b := by
    have h : qB (a * b) = 1 := by rw [map_mul, ha, hb, ← map_mul, mul_inv_cancel₀ hs, map_one]
    exact (h₁.symm.trans_le (h ▸ large_quotientNorm_le_rep B (a * b))).trans (large_productNorm_mul_le B a b)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (φ s⁻¹)
  have ha₀ : 0 < BoundedProduct.norm B a :=
    pos_of_mul_pos_left (zero_lt_one.trans_le (hab b hb)) (large_productNorm_nonneg B b)
  have hlo : 1 / BoundedProduct.norm B a ≤ quotientNorm B (φ s⁻¹) :=
    le_csInf ⟨_, ⟨b, hb, rfl⟩⟩ (by
      rintro _ ⟨w, hw, rfl⟩
      exact (div_le_iff₀ ha₀).mpr ((hab w hw).trans_eq (mul_comm _ _)))
  have hh := large_horizontalNorm_mul_inv B hs
  have hpos : 0 < horizontalNorm H ρ s⁻¹ := (div_pos zero_lt_one ha₀).trans_le
    (hlo.trans (hupper s⁻¹))
  exact le_of_mul_le_mul_right (hh.trans_le
    (((div_le_iff₀ ha₀).mp (hlo.trans (hupper s⁻¹))).trans_eq (mul_comm _ _))) hpos

private theorem large_horizontal_coord_one_unit :
    IsUnit ((horizontalTestObj M).pt.coord 1) := by
  have h : (horizontalTestObj M).pt.coord 1 = HorizontalField.ofPowerSeries H PowerSeries.X :=
    (horizontalPoint_coord M 1).trans (congrArg _ (horizontalCoordSeries_one c))
  have hz : IsUnit (HorizontalField.ofPowerSeries H PowerSeries.X) := isUnit_iff_ne_zero.mpr (by
    intro hzero
    have he := congrArg (HorizontalField.toLaurentSeries H) hzero
    rw [HorizontalField.toLaurentSeries_ofPowerSeries, map_zero, HahnSeries.ofPowerSeries_X] at he
    exact HahnSeries.single_ne_zero one_ne_zero he)
  exact h.symm ▸ hz

private theorem large_unit_plus_seminorm {B : Type u} [CommRing B] {S : UniformTateTest B}
    {h : S.carrier} (x : RankOneSpectrum S h ρ) (a : S.carrierˣ)
    (ha : (a : S.carrier) ∈ S.plus) (hai : (↑a⁻¹ : S.carrier) ∈ S.plus) :
    x.seminorm (a : S.carrier) = 1 := by
  refine (x.le_one_on_plus _ ha).antisymm ?_
  calc
    1 = x.seminorm (a : S.carrier) * x.seminorm (↑a⁻¹ : S.carrier) := by
      rw [← map_mul, Units.mul_inv, map_one]
    _ ≤ _ := mul_le_of_le_one_right (apply_nonneg _ _) (x.le_one_on_plus _ hai)

private theorem large_horizontal_coord_one :
    (horizontalTestObj M).pt.coord 1 = HorizontalField.ofPowerSeries H PowerSeries.X :=
  (horizontalPoint_coord M 1).trans (congrArg _ (horizontalCoordSeries_one c))

private theorem large_horizontal_seminorm (x : RankOneSpectrum (horizontalTest H)
    ((horizontalTestObj M).pt.coord 1) ρ) (hρ : 0 < ρ) (s : HorizontalField H) :
    x.seminorm s = horizontalNorm H ρ s := by
  by_cases hs : s = 0
  · subst s
    exact (map_zero x.seminorm).trans (by rw [horizontalNorm, ite_eq_left rfl])
  let L := HorizontalField.toLaurentSeries H
  let k := (L s).order
  let h := HorizontalField.ofPowerSeries H PowerSeries.X
  have hu : IsUnit h := by
    have he : ((horizontalTestObj M).pt.coord 1 : HorizontalField H) = h :=
      large_horizontal_coord_one (M := M)
    exact he ▸ (show IsUnit ((horizontalTestObj M).pt.coord 1 : HorizontalField H) from
      large_horizontal_coord_one_unit)
  have hh : h ≠ 0 := hu.ne_zero
  let d : HorizontalField H := s / h ^ k
  let w := (Valued.v (R := LaurentSeries H)).comap L.toRingHom
  have hwh : w h = WithZero.exp (-1 : ℤ) := by
    rw [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      HorizontalField.toLaurentSeries_ofPowerSeries]
    simpa only [pow_one, Int.natCast_one] using (LaurentSeries.valuation_X_pow (K := H) 1)
  have hw : w d = 1 := by
    have hk : w s = WithZero.exp (-k) :=
      TauCeti.LaurentSeries.valuation_eq_exp_neg_order ((map_ne_zero_iff L L.injective).mpr hs)
    have he : (w h) ^ k = WithZero.exp (-k) := by
      rw [hwh, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one]
    rw [Valuation.map_div, map_zpow₀, hk, he, div_self WithZero.exp_ne_zero]
  have hmem (a : HorizontalField H) : w a ≤ 1 → a ∈ (horizontalTest H).plus := fun ha ↦
    (HorizontalField.mem_powerSeriesSubring_iff H a).mpr (by
      obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe H (L a)).mp ha
      exact ⟨p, L.injective ((HorizontalField.toLaurentSeries_ofPowerSeries H p).trans hp)⟩)
  have hd : d ≠ 0 := div_ne_zero hs (zpow_ne_zero _ hh)
  let a := Units.mk0 d hd
  have hdn : x.seminorm d = 1 := large_unit_plus_seminorm x a (hmem d hw.le)
    (hmem d⁻¹ (by rw [map_inv₀, hw, inv_one]))
  have hxh : x.seminorm h = ρ :=
    (congrArg x.seminorm (large_horizontal_coord_one (M := M))).symm.trans x.normalized
  have he : x.seminorm d = x.seminorm s / ρ ^ k := by
    exact (map_div₀ x.seminorm s (h ^ k)).trans
      (congrArg ((x.seminorm s) / ·) ((map_zpow₀ x.seminorm h k).trans (congrArg (· ^ k) hxh)))
  rw [horizontalNorm, ite_eq_right hs]
  exact (div_eq_iff (zpow_ne_zero _ hρ.ne')).mp (he.symm.trans hdn) |>.trans
    (one_mul _)

end HorizontalFamily

/-- Paper: Complete IV.1.5.1, p. 389. For a family of horizontal field tests,
the coordinate maps from the horizontal test give a map to the family ring,
reducing to the identity on the boundary. -/
theorem large_family_horizontal_factor {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (h : ∀ i, Nonempty (horizontalTestObj M ⟶ A.member i)) :
    ∃ θ : horizontalTestObj M ⟶ familyTestObj A,
      θ ≫ familyTestToHorizontalHom A = 𝟙 _ := by
  let τ (i : ℕ) := (h i).some
  let X := horizontalTestObj M
  have hnonneg (s : HorizontalField H) : 0 ≤ horizontalNorm H ρ s := by
    rw [horizontalNorm]
    split
    · exact le_rfl
    · exact (zpow_pos A.hρ₀ _).le
  have hn (i : ℕ) (s : HorizontalField H) :
      A.memberNorm i ((τ i).hom.toRingHom s) ≤ horizontalNorm H ρ s := by
    apply Real.iSup_le _ (hnonneg s)
    intro x
    let φ := τ i
    let q : MulRingSeminorm X.test.carrier :=
      { toFun := fun a ↦ x.seminorm (φ.hom.toRingHom a)
        map_zero' := by rw [map_zero, map_zero]
        map_one' := by rw [map_one, map_one]
        map_mul' _ _ := by rw [map_mul, map_mul]
        neg' _ := by rw [map_neg, map_neg_eq_map]
        add_le' _ _ := by rw [map_add]; exact map_add_le_add x.seminorm _ _ }
    let y : RankOneSpectrum X.test (X.pt.coord 1) ρ :=
      ⟨q, x.continuous_seminorm.comp φ.hom.continuous_toRingHom,
        fun a ha ↦ x.le_one_on_plus _ (φ.hom.map_mem_plus _ ha),
        (congrArg x.seminorm (congrArg (fun p ↦ p.coord 1) φ.map_pt)).trans x.normalized⟩
    exact (large_horizontal_seminorm y A.hρ₀ s).le
  let f : HorizontalField H →+* BoundedProduct A :=
    { toFun := fun s ↦ ⟨fun i ↦ (τ i).hom.toRingHom s, ⟨horizontalNorm H ρ s, fun i ↦ hn i s⟩⟩
      map_zero' := Subtype.ext (funext fun i ↦ map_zero (τ i).hom.toRingHom)
      map_one' := Subtype.ext (funext fun i ↦ map_one (τ i).hom.toRingHom)
      map_add' s t := Subtype.ext (funext fun i ↦ map_add (τ i).hom.toRingHom s t)
      map_mul' s t := Subtype.ext (funext fun i ↦ map_mul (τ i).hom.toRingHom s t) }
  have hb (s : HorizontalField H) : BoundedProduct.norm A (f s) ≤ horizontalNorm H ρ s :=
    ciSup_le fun i ↦ hn i s
  let q := Ideal.Quotient.mk (vanishingIdeal A)
  have hc (b : 𝓞 H) : f (algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H b)) =
      BoundedProduct.algebraMapB A b :=
    Subtype.ext (funext fun i ↦ RingHom.congr_fun (τ i).hom.commutes b)
  have hpt (n : ℕ+) (i : ℕ) : (τ i).hom.toRingHom (X.pt.coord n) = (A.member i).pt.coord n :=
    congrArg (fun p ↦ p.coord n) (τ i).map_pt
  have hq : q.comp f = familyBoundaryMap A := by
    refine (existsUnique_familyBoundaryMap A).unique ⟨?_, fun b ↦ congrArg q (hc b), ?_⟩
      ⟨(familyBoundaryMap_spec A).1, (familyBoundaryMap_spec A).2.1, (familyBoundaryMap_spec A).2.2.1⟩
    · rw [← large_horizontal_coord_one (M := M)]
      exact congrArg q (Subtype.ext (funext (hpt 1)))
    · exact large_quotient_isometry_of_le A _ fun s ↦ (large_quotientNorm_le_rep A (f s)).trans (hb s)
  have hm (s : HorizontalField H) : f s ∈ familyTestSubring A :=
    ⟨s, (RingHom.congr_fun hq s).symm⟩
  let δ := f.codRestrict (familyTestSubring A) hm
  have hcont : Continuous f := by
    have hx : Nonempty (RankOneSpectrum X.test (X.pt.coord 1) ρ) := by
      by_contra! h
      have hz := (normalizedSpectralNorm_spec X.test (X.pt.coord 1) (large_horizontal_coord_one_unit (M := M))
        (X.pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).2.2.2.2.2.2.1 1
      exact (show (1 : HorizontalField H) ≠ 0 from one_ne_zero)
        (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
    obtain ⟨x⟩ := hx
    apply continuous_of_continuousAt_zero f.toAddMonoidHom
    rw [ContinuousAt, map_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hxcont := x.continuous_seminorm.tendsto 0
    rw [map_zero] at hxcont
    filter_upwards [hxcont.eventually (Iio_mem_nhds hε)] with s hs
    show BoundedProduct.norm A (f s - 0) < ε
    rw [sub_zero]
    exact ((hb s).trans_eq (large_horizontal_seminorm x A.hρ₀ s).symm).trans_lt hs
  have hp (s : HorizontalField H) (hs : s ∈ X.test.plus) : δ s ∈ compatiblePlus A := by
    refine (mem_compatiblePlus_iff A _).mpr ⟨?_, fun i ↦ (τ i).hom.map_mem_plus _ hs⟩
    refine ciSup_le fun i ↦ Real.iSup_le (fun x ↦ ?_) zero_le_one
    exact x.le_one_on_plus _ ((τ i).hom.map_mem_plus _ hs)
  let φ : X.test ⟶ (familyTestObj A).test :=
    ⟨δ, hcont.subtype_mk hm, hp, RingHom.ext fun b ↦ Subtype.ext (hc b)⟩
  have ht : X.pt.map φ = (familyTestObj A).pt := by
    apply PuncturedTowerPoint.ext
    funext n
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact (hpt n i).trans (congrArg (fun p ↦ p.coord n) ((familyTestObj_spec A).1 i)).symm
  refine ⟨⟨φ, ht⟩, ?_⟩
  apply TestOverX.Hom.ext
  apply UniformTateTest.Hom.ext
  exact RingHom.ext fun s ↦ (familyBoundaryMap_spec A).2.2.2
    (((familyTestToHorizontal_spec A).1 (δ s)).trans (RingHom.congr_fun hq s))

end Masullo.PartIV.Chapter1
