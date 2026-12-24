module

public import Masullo.PartIV.Chapter1.ParameterSpecialization
import Masullo.PartIV.Chapter1.LargeGenericLocus_Maps_Imports

/-! Changes of admissible families in Complete IV.1.3.2 and IV.1.5.1. -/

public section
noncomputable section

namespace Masullo.PartIV.Chapter1.LargeComparison

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped nonZeroDivisors TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

variable {ρ σ : ℝ}

-- The norm estimates for changing radii are those of ParameterSpecialization.
-- Here we need the map itself, before the choice of either cover.
open scoped LaurentSeries

private theorem familyRing_ext (A : AdmissibleFamily M ρ) {f g : FamilyTestRing A}
    (h : ∀ i, (familyTestProj A i).toRingHom f = (familyTestProj A i).toRingHom g) :
    f = g :=
  Subtype.ext (Subtype.ext (funext h))

private theorem familyRing_nhds_basis (Fam : AdmissibleFamily M ρ) :
    (𝓝 (0 : FamilyTestRing Fam)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {f | BoundedProduct.norm Fam f.val < ε}) := by
  let : MetricSpace (FamilyTestRing Fam) := inferInstanceAs (MetricSpace (familyTestSubring Fam))
  have h (ε : ℝ) : Metric.ball (0 : FamilyTestRing Fam) ε =
      {f | BoundedProduct.norm Fam f.val < ε} := by
    ext f
    change BoundedProduct.norm Fam (f.val - 0) < ε ↔ BoundedProduct.norm Fam f.val < ε
    rw [sub_zero]
  exact funext h ▸ Metric.nhds_basis_ball (x := (0 : FamilyTestRing Fam))

open Filter Topology Pointwise

private theorem continuous_of_plus {R : Type u} [CommRing R] {S T : UniformTateTest R}
    (f : S.carrier →+* T.carrier) (hp : ∀ x ∈ S.plus, f x ∈ T.plus)
    (hu : ∃ x : S.carrierˣ, IsTopologicallyNilpotent (f x)) : Continuous f := by
  obtain ⟨x, hx⟩ := hu
  apply continuous_of_continuousAt_zero f.toAddMonoidHom
  change Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [map_zero]
  intro s hs
  obtain ⟨n, hn⟩ := (Huber.IsUniform.isBounded_setOf_isPowerBounded (A := T.carrier)).exists_pow_mul_subset hx hs
  have ho := S.isOpen_plus.smul (x ^ n)
  have hz : (0 : S.carrier) ∈ (x ^ n) • (S.plus : Set S.carrier) :=
    ⟨0, S.plus.zero_mem, smul_zero _⟩
  apply mem_of_superset (ho.mem_nhds hz)
  rintro _ ⟨y, hy, rfl⟩
  change f ((x : S.carrier) ^ n * y) ∈ s
  rw [map_mul, map_pow]
  exact hn (Set.mul_mem_mul (Set.mem_singleton _) (Huber.mem_powerBoundedSubring.mp (T.le_powerBounded (hp _ hy))))

private theorem liftPlus {σ : ℝ} {A : AdmissibleFamily M ρ} {B : AdmissibleFamily M σ}
    (f : FamilyTestRing A →+* FamilyTestRing B)
    (h : ∀ i, ∃ φ : (A.member i).test ⟶ (B.member i).test, ∀ x,
      (familyTestProj B i).toRingHom (f x) = φ.toRingHom ((familyTestProj A i).toRingHom x))
    (x : FamilyTestRing A) (hx : x ∈ compatiblePlus A) : f x ∈ compatiblePlus B := by
  have hi (i : ℕ) : BoundedProduct.eval B i (f x).val ∈ (B.member i).test.plus := by
    obtain ⟨φ, hφ⟩ := h i
    exact (hφ x).symm ▸ φ.map_mem_plus _ (((mem_compatiblePlus_iff A _).mp hx).2 i)
  refine (mem_compatiblePlus_iff B _).mpr ⟨(large_familyNorm_le_iff B _ _).mpr ?_, hi⟩
  exact fun i ↦ Real.iSup_le (fun v ↦ v.le_one_on_plus _ (hi i)) zero_le_one

private theorem familyMember_norm_nonneg (Fam : AdmissibleFamily M ρ) (i : ℕ)
    (a : (Fam.member i).test.carrier) : 0 ≤ Fam.memberNorm i a :=
  Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm a

private theorem familyProduct_norm_nonneg (Fam : AdmissibleFamily M ρ) (f : BoundedProduct Fam) :
    0 ≤ BoundedProduct.norm Fam f :=
  (familyMember_norm_nonneg Fam 0 (f.val 0)).trans
    ((large_familyNorm_le_iff Fam f _).mp le_rfl 0)

private theorem familyQuotient_norm_le (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam) :
    quotientNorm Fam (Ideal.Quotient.mk (vanishingIdeal Fam) f) ≤ BoundedProduct.norm Fam f :=
  csInf_le ⟨0, fun _ ⟨g, _, hr⟩ ↦ hr.symm ▸ familyProduct_norm_nonneg Fam g⟩ ⟨f, rfl, rfl⟩

private theorem familyQuotient_exists_rep_lt (Fam : AdmissibleFamily M ρ)
    (x : BoundedProduct Fam ⧸ vanishingIdeal Fam) (ε : ℝ) (hx : quotientNorm Fam x < ε) :
    ∃ f : BoundedProduct Fam, Ideal.Quotient.mk (vanishingIdeal Fam) f = x ∧
      BoundedProduct.norm Fam f < ε := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, ⟨f, hf, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
    (show {r : ℝ | ∃ f : BoundedProduct Fam, Ideal.Quotient.mk (vanishingIdeal Fam) f = x ∧
      r = BoundedProduct.norm Fam f}.Nonempty from ⟨_, g, hg, rfl⟩) hx
  exact ⟨f, hf, hr⟩

private theorem familyProduct_norm_mul (Fam : AdmissibleFamily M ρ) (f g : BoundedProduct Fam) :
    BoundedProduct.norm Fam (f * g) ≤ BoundedProduct.norm Fam f * BoundedProduct.norm Fam g := by
  refine (large_familyNorm_le_iff Fam _ _).mpr fun i ↦ ?_
  have h := normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
    ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁
  exact (h.2.2.2.1 _ _).trans (mul_le_mul
    ((large_familyNorm_le_iff Fam f _).mp le_rfl i)
    ((large_familyNorm_le_iff Fam g _).mp le_rfl i) (familyMember_norm_nonneg Fam i _)
    (familyProduct_norm_nonneg Fam f))

-- When changing the normalizing radius, pull seminorms back with the reciprocal exponent.
private theorem memberMap_le (A : AdmissibleFamily M ρ) (B : AdmissibleFamily M σ)
    (i : ℕ) (φ : A.member i ⟶ B.member i) {t : ℝ} (ht : 0 < t) (h : ρ ^ t = σ)
    (x : (A.member i).test.carrier) :
    B.memberNorm i (φ.hom.toRingHom x) ≤ A.memberNorm i x ^ t := by
  have ht' := inv_pos.mpr ht
  have hn := familyMember_norm_nonneg A i x
  refine Real.iSup_le (fun v ↦ ?_) (Real.rpow_nonneg hn _)
  let q := φ.hom.toRingHom
  let p : MulRingSeminorm (A.member i).test.carrier :=
    { toFun := fun y ↦ v.seminorm (q y) ^ t⁻¹
      map_zero' := by rw [map_zero, map_zero, Real.zero_rpow ht'.ne']
      map_one' := by rw [map_one, map_one, Real.one_rpow]
      map_mul' := fun y z ↦ by
        rw [map_mul, map_mul, Real.mul_rpow (apply_nonneg _ _) (apply_nonneg _ _)]
      neg' := fun y ↦ by rw [map_neg, map_neg_eq_map]
      add_le' := fun y z ↦ by
        rw [map_add]
        refine (Real.rpow_le_rpow (apply_nonneg _ _) (v.isNonarchimedean (q y) (q z)) ht'.le).trans ?_
        rcases le_total (v.seminorm (q y)) (v.seminorm (q z)) with he | he
        · rw [max_eq_right he]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (apply_nonneg _ _) _)
        · rw [max_eq_left he]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (apply_nonneg _ _) _) }
  have hpt : q ((A.member i).pt.coord 1) = (B.member i).pt.coord 1 :=
    congrArg (fun z ↦ z.coord 1) φ.map_pt
  let u : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ :=
    { seminorm := p
      continuous_seminorm := (v.continuous_seminorm.comp φ.hom.continuous_toRingHom).rpow_const
        (fun _ ↦ Or.inr ht'.le)
      le_one_on_plus := fun y hy ↦ Real.rpow_le_one (apply_nonneg _ _)
        (v.le_one_on_plus _ (φ.hom.map_mem_plus _ hy)) ht'.le
      normalized := by
        change v.seminorm (q _) ^ t⁻¹ = ρ
        rw [hpt, v.normalized, ← h, Real.rpow_rpow_inv A.hρ₀.le ht.ne'] }
  apply (Real.rpow_inv_le_iff_of_pos (apply_nonneg _ _) hn ht).mp
  exact le_csSup ((normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).1 x) (Set.mem_range_self u)

-- The bound on the quotient is sharp on nonzero horizontal elements by applying it to inverses.
private theorem boundaryIsometry (B : AdmissibleFamily M σ)
    (φ : HorizontalField H →+* (BoundedProduct B ⧸ vanishingIdeal B))
    (h : ∀ x, quotientNorm B (φ x) ≤ horizontalNorm H σ x) (x : HorizontalField H) :
    quotientNorm B (φ x) = horizontalNorm H σ x := by
  have h1 : quotientNorm B 1 = 1 := by
    simpa only [map_one, horizontalNorm, one_ne_zero, ite_false, HahnSeries.order_one, zpow_zero]
      using (familyBoundaryMap_spec B).2.2.1 1
  refine le_antisymm (h x) ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ x)
  refine le_csInf ⟨_, y, hy, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  by_cases hx : x = 0
  · rw [horizontalNorm, ite_eq_left hx]
    exact familyProduct_norm_nonneg B g
  have hmul (f : BoundedProduct B) (hf : Ideal.Quotient.mk (vanishingIdeal B) f = φ x⁻¹) :
      1 ≤ BoundedProduct.norm B g * BoundedProduct.norm B f := by
    have hu := familyQuotient_norm_le B (g * f)
    rw [map_mul, hg, hf, ← map_mul, mul_inv_cancel₀ hx, map_one, h1] at hu
    exact hu.trans (familyProduct_norm_mul B g f)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ x⁻¹)
  have hg₀ : 0 < BoundedProduct.norm B g :=
    lt_of_le_of_ne (familyProduct_norm_nonneg B g) (fun he ↦ by
      have hu := hmul z hz
      rw [← he, zero_mul] at hu
      exact one_pos.not_ge hu)
  have hq : (BoundedProduct.norm B g)⁻¹ ≤ quotientNorm B (φ x⁻¹) := by
    refine le_csInf ⟨_, z, hz, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (inv_le_iff_one_le_mul₀ hg₀).mpr (by rw [mul_comm]; exact hmul f hf)
  have hnorm : horizontalNorm H σ x⁻¹ = (horizontalNorm H σ x)⁻¹ := by
    have hne : HorizontalField.toLaurentSeries H x ≠ 0 := (map_ne_zero _).mpr hx
    have horder := HahnSeries.order_mul (inv_ne_zero hne) hne
    rw [inv_mul_cancel₀ hne, HahnSeries.order_one] at horder
    rw [horizontalNorm, horizontalNorm, ite_eq_right (inv_ne_zero hx), ite_eq_right hx, map_inv₀,
      eq_neg_of_add_eq_zero_left horder.symm, zpow_neg]
  have h' := hq.trans (h x⁻¹)
  rw [hnorm] at h'
  exact (inv_le_inv₀ hg₀ (by rw [horizontalNorm, ite_eq_right hx]; exact zpow_pos B.hρ₀ _)).mp h'

private theorem memberMap_boundary (A : AdmissibleFamily M ρ) (B : AdmissibleFamily M σ)
    (φ : ∀ i, A.member i ⟶ B.member i) {t : ℝ} (ht : 0 < t) (h : ρ ^ t = σ)
    (q : BoundedProduct A →+* BoundedProduct B)
    (hq : ∀ x i, (q x).val i = (φ i).hom.toRingHom (x.val i))
    (hqn : ∀ x, BoundedProduct.norm B (q x) ≤ BoundedProduct.norm A x ^ t)
    (x : FamilyTestRing A) :
    familyBoundaryMap B ((familyTestToHorizontal A).toRingHom x) =
      Ideal.Quotient.mk (vanishingIdeal B) (q x.val) := by
  have hi (y : BoundedProduct A) (hy : y ∈ vanishingIdeal A) : q y ∈ vanishingIdeal B := by
    have hl : Tendsto (fun i ↦ A.memberNorm i (y.val i)) cofinite (𝓝 0) := hy
    have hs := hl.rpow_const (p := t) (Or.inr ht.le)
    rw [Real.zero_rpow ht.ne'] at hs
    exact squeeze_zero' (Eventually.of_forall fun i ↦ familyMember_norm_nonneg B i ((q y).val i))
      (Eventually.of_forall fun i ↦ by rw [hq]; exact memberMap_le A B i (φ i) ht h _) hs
  let Q := Ideal.Quotient.lift (vanishingIdeal A) ((Ideal.Quotient.mk (vanishingIdeal B)).comp q)
    (fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hi y hy))
  have hm (y : BoundedProduct A) : Q (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (q y) :=
    Ideal.Quotient.lift_mk _ _ _
  let ψ := Q.comp (familyBoundaryMap A)
  have hle (y : HorizontalField H) : quotientNorm B (ψ y) ≤ horizontalNorm H σ y := by
    have he : horizontalNorm H σ y = horizontalNorm H ρ y ^ t := by
      by_cases hy : y = 0
      · rw [horizontalNorm, horizontalNorm, ite_eq_left hy, ite_eq_left hy, Real.zero_rpow ht.ne']
      rw [horizontalNorm, horizontalNorm, ite_eq_right hy, ite_eq_right hy, ← h,
        Real.rpow_zpow_comm A.hρ₀.le]
    rw [he]
    apply le_of_forall_gt
    intro b hb
    have h₀ : 0 ≤ horizontalNorm H ρ y := by
      unfold horizontalNorm
      split
      · exact le_rfl
      · exact (zpow_pos A.hρ₀ _).le
    have hb' := (Real.rpow_nonneg h₀ t).trans_lt hb
    have hlt := (Real.lt_rpow_inv_iff_of_pos h₀ hb'.le ht).mpr hb
    obtain ⟨f, hf, hf'⟩ := familyQuotient_exists_rep_lt A (familyBoundaryMap A y) _
      (((familyBoundaryMap_spec A).2.2.1 y).trans_lt hlt)
    change quotientNorm B (Q (familyBoundaryMap A y)) < b
    rw [← hf, hm]
    exact ((familyQuotient_norm_le B _).trans (hqn f)).trans_lt
      ((Real.lt_rpow_inv_iff_of_pos (familyProduct_norm_nonneg A _) hb'.le ht).mp hf')
  have he : ψ = familyBoundaryMap B := by
    refine (existsUnique_familyBoundaryMap B).unique ⟨?_, ?_, boundaryIsometry B ψ hle⟩
      ⟨(familyBoundaryMap_spec B).1, (familyBoundaryMap_spec B).2.1, (familyBoundaryMap_spec B).2.2.1⟩
    · dsimp only [ψ]
      rw [RingHom.comp_apply, (familyBoundaryMap_spec A).1, hm]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (funext fun i ↦
        (hq _ i).trans (congrArg (fun z ↦ z.coord 1) (φ i).map_pt)))
    · intro b
      dsimp only [ψ]
      rw [RingHom.comp_apply, (familyBoundaryMap_spec A).2.1, hm]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (funext fun i ↦
        (hq _ i).trans (RingHom.congr_fun (φ i).hom.commutes b)))
  rw [← he]
  exact (congrArg Q ((familyTestToHorizontal_spec A).1 x)).trans (hm _)

/-- Map between family tests induced by maps of their members, allowing a change of radius. -/
theorem memberMap (A : AdmissibleFamily M ρ) (B : AdmissibleFamily M σ)
    (φ : ∀ i, A.member i ⟶ B.member i) :
    ∃ ψ : familyTestObj A ⟶ familyTestObj B,
      ψ ≫ familyTestToHorizontalHom B = familyTestToHorizontalHom A ∧
      ∀ i, ψ ≫ familyTestProjHom B i = familyTestProjHom A i ≫ φ i := by
  let t := Real.log σ / Real.log ρ
  have hr := Real.log_neg A.hρ₀ A.hρ₁
  have ht : 0 < t := div_pos_of_neg_of_neg (Real.log_neg B.hρ₀ B.hρ₁) hr
  have h : ρ ^ t = σ := by
    rw [Real.rpow_def_of_pos A.hρ₀, mul_div_cancel₀ _ hr.ne, Real.exp_log B.hρ₀]
  have hn (x : BoundedProduct A) (i : ℕ) :
      B.memberNorm i ((φ i).hom.toRingHom (x.val i)) ≤ BoundedProduct.norm A x ^ t :=
    (memberMap_le A B i (φ i) ht h _).trans (Real.rpow_le_rpow (familyMember_norm_nonneg A i _)
      ((large_familyNorm_le_iff A x _).mp le_rfl i) ht.le)
  let q : BoundedProduct A →+* BoundedProduct B :=
    { toFun := fun x ↦ ⟨fun i ↦ (φ i).hom.toRingHom (x.val i), _, hn x⟩
      map_zero' := Subtype.ext (funext fun i ↦ map_zero (φ i).hom.toRingHom)
      map_one' := Subtype.ext (funext fun i ↦ map_one (φ i).hom.toRingHom)
      map_mul' := fun x y ↦ Subtype.ext (funext fun i ↦ map_mul (φ i).hom.toRingHom (x.val i) (y.val i))
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ map_add (φ i).hom.toRingHom (x.val i) (y.val i)) }
  have hq (x) : BoundedProduct.norm B (q x) ≤ BoundedProduct.norm A x ^ t :=
    (large_familyNorm_le_iff B _ _).mpr (hn x)
  have he := memberMap_boundary A B φ ht h q (fun _ _ ↦ rfl) hq
  let f : FamilyTestRing A →+* FamilyTestRing B :=
    (q.comp (familyTestSubring A).subtype).codRestrict (familyTestSubring B)
      (fun x ↦ ⟨_, he x⟩)
  let ψ : familyTest A ⟶ familyTest B :=
    { toRingHom := f
      map_mem_plus := liftPlus f (fun i ↦ ⟨(φ i).hom, fun _ ↦ rfl⟩)
      commutes := RingHom.ext fun b ↦ Subtype.ext (Subtype.ext (funext fun i ↦
        RingHom.congr_fun (φ i).hom.commutes b))
      continuous_toRingHom := by
        apply continuous_of_continuousAt_zero f.toAddMonoidHom
        change Tendsto f (𝓝 0) (𝓝 (f 0))
        rw [map_zero, (familyRing_nhds_basis B).tendsto_right_iff]
        intro ε hε
        filter_upwards [(familyRing_nhds_basis A).mem_of_mem (Real.rpow_pos_of_pos hε t⁻¹)] with x hx
        exact (hq x.val).trans_lt ((Real.lt_rpow_inv_iff_of_pos
          (familyProduct_norm_nonneg A _) hε.le ht).mp hx) }
  have hpt : (familyTestObj A).pt.map ψ = (familyTestObj B).pt := by
    refine PuncturedTowerPoint.ext (funext fun n ↦ familyRing_ext _ fun i ↦ ?_)
    exact (congrArg (φ i).hom.toRingHom (congrArg (fun z ↦ z.coord n) ((familyTestObj_spec A).1 i))).trans
      ((congrArg (fun z ↦ z.coord n) (φ i).map_pt).trans
        (congrArg (fun z ↦ z.coord n) ((familyTestObj_spec B).1 i)).symm)
  refine ⟨⟨ψ, hpt⟩, TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun x ↦ ?_)),
    fun _ ↦ TestOverX.Hom.ext (UniformTateTest.Hom.ext rfl)⟩
  exact (familyBoundaryMap_spec B).2.2.2 (((familyTestToHorizontal_spec B).1 (f x)).trans (he x).symm)

-- The tail projection is a quotient, as in FamilyTest.tail_section_map_compat.
-- We use this on the test itself to allow both covers to vary.
private theorem tail_tendsto (N : ℕ) :
    Filter.Tendsto (fun i : ℕ ↦ i + N) Filter.cofinite Filter.cofinite :=
  Nat.cofinite_eq_atTop ▸ Filter.tendsto_add_atTop_nat N

private theorem tail_proj (A : AdmissibleFamily M ρ) (N : ℕ) (f : FamilyTestRing A) (i : ℕ) :
    (familyTestProj (A.tail N) i).toRingHom (tailRingHom A N f) =
      (familyTestProj A (i + N)).toRingHom f :=
  (subfamilyRingHom_spec A (fun i ↦ i + N) (tail_tendsto N)).1 f i

private theorem tail_boundary (A : AdmissibleFamily M ρ) (N : ℕ) (f : FamilyTestRing A) :
    (familyTestToHorizontal (A.tail N)).toRingHom (tailRingHom A N f) =
      (familyTestToHorizontal A).toRingHom f :=
  RingHom.congr_fun (subfamilyRingHom_spec A (fun i ↦ i + N) (tail_tendsto N)).2 f

private theorem tail_surjective (A : AdmissibleFamily M ρ) (N : ℕ) :
    Function.Surjective (tailRingHom A N) := by
  intro y
  have hsurj : Function.Surjective
      ((familyTestToHorizontal A).toRingHom : FamilyTestRing A →+* HorizontalField H) :=
    (familyTestToHorizontal_spec A).2.1
  obtain ⟨x, hx⟩ := hsurj ((familyTestToHorizontal (A.tail N)).toRingHom y)
  let v (i : ℕ) : (A.member i).test.carrier :=
    if hi : N ≤ i then
      cast (congrArg (fun n ↦ (A.member n).test.carrier) (Nat.sub_add_cancel hi)) (y.val.val (i - N))
    else x.val.val i
  have hv (i : ℕ) (hi : N ≤ i) : HEq (v i) (y.val.val (i - N)) := by
    dsimp only [v]
    rw [dite_eq_left hi]
    exact cast_heq ..
  have hv' (i : ℕ) : v (i + N) = y.val.val i := by
    apply eq_of_heq
    exact (hv (i + N) (by omega)).trans (congr_arg_heq y.val.val (Nat.add_sub_cancel i N))
  have hbounded : ∃ C : ℝ, ∀ i : ℕ, A.memberNorm i (v i) ≤ C := by
    obtain ⟨Cx, hx⟩ := x.val.property
    obtain ⟨Cy, hy⟩ := y.val.property
    refine ⟨max Cx Cy, fun i ↦ ?_⟩
    by_cases hi : N ≤ i
    · have hn := (hy (i - N)).trans (le_max_right Cx Cy)
      have he := Nat.sub_add_cancel hi
      rw [← he] at ⊢
      -- Use the tail indexing identity to compare the same member norm.
      rw [hv']
      exact hn
    · exact (by simpa only [v, dite_eq_right hi] using hx i : A.memberNorm i (v i) ≤ Cx).trans
        (le_max_left _ _)
  let p : BoundedProduct A := ⟨v, hbounded⟩
  have hyzero : (y - tailRingHom A N x).val ∈ vanishingIdeal (A.tail N) := by
    apply ((familyTestToHorizontal_spec (A.tail N)).2.2 _).mp
    let π : FamilyTestRing (A.tail N) →+* HorizontalField H := (familyTestToHorizontal (A.tail N)).toRingHom
    exact (π.map_sub y (tailRingHom A N x)).trans
      (sub_eq_zero.mpr ((tail_boundary A N x).trans hx).symm)
  have hz : p - x.val ∈ vanishingIdeal A := by
    change Filter.Tendsto (fun i ↦ A.memberNorm i (v i - x.val.val i)) Filter.cofinite (nhds 0)
    have hlim : Filter.Tendsto (fun i ↦ (A.tail N).memberNorm i
        ((y - tailRingHom A N x).val.val i)) Filter.cofinite (nhds 0) := hyzero
    rw [Nat.cofinite_eq_atTop, ← Filter.tendsto_add_atTop_iff_nat N]
    rw [Nat.cofinite_eq_atTop] at hlim
    refine hlim.congr (fun i ↦ ?_)
    have hxi : (tailRingHom A N x).val.val i = x.val.val (i + N) := tail_proj A N x i
    change A.memberNorm (i + N) (y.val.val i - (tailRingHom A N x).val.val i) = _
    rw [hxi, hv']; rfl
  have hp : p ∈ familyTestSubring A := by
    refine ⟨(familyTestToHorizontal A).toRingHom x, (familyTestToHorizontal_spec A).1 x |>.trans ?_⟩
    exact Ideal.Quotient.eq.mpr (by simpa only [neg_sub] using (vanishingIdeal A).neg_mem hz)
  refine ⟨⟨p, hp⟩, familyRing_ext (A.tail N) fun i ↦ ?_⟩
  exact (tail_proj A N ⟨p, hp⟩ i).trans (hv' i)

private theorem tailHom {A B : AdmissibleFamily M ρ} (Φ : FamilyHom A B)
    (hs : Function.Bijective Φ.toRingHom) (hi : ∀ i, Function.Injective (Φ.memberHom i).toRingHom) (N : ℕ) :
    ∃ Ψ : FamilyHom (A.tail N) (B.tail N), Function.Bijective Ψ.toRingHom ∧
      Ψ.boundaryMap = Φ.boundaryMap ∧ ∀ i, Ψ.memberHom i = Φ.memberHom (i + N) := by
  let m := (tailRingHom B N).comp Φ.toRingHom
  have hk : RingHom.ker (tailRingHom A N) ≤ RingHom.ker m := by
    intro x hx
    have hx' : tailRingHom A N x = 0 := hx
    apply familyRing_ext (B.tail N)
    intro i
    change (familyTestProj (B.tail N) i).toRingHom (tailRingHom B N (Φ.toRingHom x)) = _
    erw [tail_proj, Φ.proj_comm, ← tail_proj A N x i, hx', map_zero, map_zero]
    rfl
  let r := (tailRingHom A N).liftOfSurjective (tail_surjective A N) ⟨m, hk⟩
  have hr (x) : r (tailRingHom A N x) = tailRingHom B N (Φ.toRingHom x) :=
    RingHom.liftOfSurjective_comp_apply ..
  have h : Function.Surjective r := by
    intro y
    obtain ⟨z, rfl⟩ := tail_surjective B N y
    obtain ⟨x, rfl⟩ := hs.2 z
    exact ⟨_, hr x⟩
  refine ⟨⟨r, fun i ↦ Φ.memberHom (i + N), Φ.boundaryMap, Φ.continuous_boundaryMap, ?_, ?_⟩,
    ⟨?_, h⟩, rfl, fun i ↦ rfl⟩
  · intro i y
    obtain ⟨x, rfl⟩ := tail_surjective A N y
    rw [hr, tail_proj, tail_proj, Φ.proj_comm]
    rfl
  · apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := tail_surjective A N y
    change (familyTestToHorizontal (B.tail N)).toRingHom (r (tailRingHom A N x)) =
      Φ.boundaryMap ((familyTestToHorizontal (A.tail N)).toRingHom (tailRingHom A N x))
    rw [hr, tail_boundary, tail_boundary]
    exact RingHom.congr_fun Φ.boundary_comm x
  · intro y z hyz
    obtain ⟨x, rfl⟩ := tail_surjective A N y
    obtain ⟨w, rfl⟩ := tail_surjective A N z
    change r _ = r _ at hyz
    rw [hr, hr] at hyz
    apply familyRing_ext (A.tail N)
    intro i
    rw [tail_proj, tail_proj]
    have he := congrArg (familyTestProj (B.tail N) i).toRingHom hyz
    rw [tail_proj, tail_proj, Φ.proj_comm, Φ.proj_comm] at he
    exact hi _ he

private theorem scalar_family_test_map {A B : AdmissibleFamily M ρ} (a : Fˣ)
    (Φ : FamilyHom B A) (hc : Continuous Φ.toRingHom)
    (hact : (horizontalActionTestHom M a).hom.toRingHom = Φ.boundaryMap)
    (f : ∀ r, B.member r ⟶ (scalarEndo M a).obj (A.member r)) (hf : ∀ r, (f r).hom = Φ.memberHom r) :
    ∃ φ : familyTestObj B ⟶ (scalarEndo M a).obj (familyTestObj A),
      φ.hom.toRingHom = Φ.toRingHom ∧
      φ ≫ scalarEndoMap M a (familyTestToHorizontalHom A) =
        familyTestToHorizontalHom B ≫ horizontalActionTestHom M a ∧
      ∀ r, φ ≫ scalarEndoMap M a (familyTestProjHom A r) = familyTestProjHom B r ≫ f r := by
  have hproj (r : ℕ) (x : FamilyTestRing B) :
      (familyTestProj A r).toRingHom (Φ.toRingHom x) =
        (f r).hom.toRingHom ((familyTestProj B r).toRingHom x) :=
    (Φ.proj_comm r x).trans
      (congrArg (fun h ↦ h.toRingHom ((familyTestProj B r).toRingHom x)) (hf r).symm)
  have hplus (x : FamilyTestRing B) (hx : x ∈ compatiblePlus B) : Φ.toRingHom x ∈ compatiblePlus A := by
    have hp (i : ℕ) : BoundedProduct.eval A i (Φ.toRingHom x).val ∈ (A.member i).test.plus :=
      (hproj i x).symm ▸ (f i).hom.map_mem_plus _ (((mem_compatiblePlus_iff B _).mp hx).2 i)
    refine (mem_compatiblePlus_iff A _).mpr ⟨csSup_le (Set.range_nonempty _) ?_, hp⟩
    rintro _ ⟨i, rfl⟩
    apply Real.sSup_le _ zero_le_one
    rintro _ ⟨y, rfl⟩
    exact y.le_one_on_plus _ (hp i)
  let ψ : familyTest B ⟶ familyTest A :=
    { toRingHom := Φ.toRingHom
      continuous_toRingHom := hc
      map_mem_plus := hplus
      commutes := RingHom.ext fun b ↦ Subtype.ext (Subtype.ext (funext fun i ↦
        (hproj i ((familyTest B).algebraMapB b)).trans (RingHom.congr_fun (f i).hom.commutes b))) }
  have hpoint : (familyTestObj B).pt.map ψ = a • (familyTestObj A).pt := by
    refine PuncturedTowerPoint.ext (funext fun n ↦ Subtype.ext (Subtype.ext (funext fun i ↦ ?_)))
    have h₁ : ((familyTestObj B).pt.map ψ).map (familyTestProj A i) =
        ((familyTestObj B).pt.map (familyTestProj B i)).map (f i).hom := by
      have h : ψ ≫ familyTestProj A i = familyTestProj B i ≫ (f i).hom :=
        UniformTateTest.Hom.ext (RingHom.ext (hproj i))
      exact congrArg (fun q ↦ (familyTestObj B).pt.map q) h
    have h₂ := (congrArg (fun x ↦ x.map (f i).hom) ((familyTestObj_spec B).1 i)).trans (f i).map_pt
    have h₃ := (scalarAct_map M (familyTestProj A i) a (familyTestObj A).pt).trans
      (congrArg (a • ·) ((familyTestObj_spec A).1 i))
    exact congrArg (fun x ↦ x.coord n) (h₁.trans (h₂.trans h₃.symm))
  refine ⟨⟨ψ, hpoint⟩, rfl, TestOverX.Hom.ext (UniformTateTest.Hom.ext ?_), fun r ↦
    TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext (hproj r)))⟩
  exact Φ.boundary_comm.trans
    (congrArg (fun q ↦ q.comp (familyTestToHorizontal B).toRingHom) hact.symm)

/-- A scalar change of families still gives a map of tests after the same finite
omission on both sides. The boundary map remains the prescribed substitution. -/
theorem scalarTail {A B : AdmissibleFamily M ρ} (a : Fˣ)
    (Φ : FamilyHom A B) (hs : Function.Bijective Φ.toRingHom)
    (hb : Φ.boundaryMap = (horizontalActionEquiv c a).toRingHom)
    (f : ∀ i, A.member i ⟶ (scalarEndo M a).obj (B.member i))
    (hf : ∀ i, (f i).hom = Φ.memberHom i)
    (hi : ∀ i, Function.Injective (f i).hom.toRingHom) (N : ℕ) :
    ∃ φ : familyTestObj (A.tail N) ⟶ (scalarEndo M a).obj (familyTestObj (B.tail N)),
      φ ≫ scalarEndoMap M a (familyTestToHorizontalHom (B.tail N)) =
        familyTestToHorizontalHom (A.tail N) ≫ horizontalActionTestHom M a ∧
      ∀ i, φ ≫ scalarEndoMap M a (familyTestProjHom (B.tail N) i) =
        familyTestProjHom (A.tail N) i ≫ f (i + N) := by
  obtain ⟨Ψ, hu, he, hm⟩ := tailHom Φ hs (fun i ↦ hf i ▸ hi i) N
  have hp := liftPlus Ψ.toRingHom (fun i ↦ ⟨Ψ.memberHom i, Ψ.proj_comm i⟩)
  have hc : Continuous Ψ.toRingHom := by
    apply continuous_of_plus (S := familyTest (A.tail N)) (T := familyTest (B.tail N)) _ hp
    obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := FamilyTestRing (B.tail N))
    let e := RingEquiv.ofBijective Ψ.toRingHom hu
    refine ⟨(ht.isUnit.map e.symm).unit, ?_⟩
    change IsTopologicallyNilpotent (e (e.symm t))
    rw [e.apply_symm_apply]
    exact ht.isTopologicallyNilpotent
  have hact : (horizontalActionTestHom M a).hom.toRingHom = Ψ.boundaryMap :=
    (congrArg UniformTateTest.Hom.toRingHom (horizontalActionTestHom_hom M a)).trans
      ((horizontalActionHom_toRingHom c a).trans (he.trans hb).symm)
  obtain ⟨φ, _, hφ, hπ⟩ := scalar_family_test_map a Ψ hc hact (fun i ↦ f (i + N))
    (fun i ↦ (hf _).trans (hm i).symm)
  exact ⟨φ, hφ, hπ⟩

end Masullo.PartIV.Chapter1.LargeComparison
