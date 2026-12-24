module

public import Masullo.PartIV.Chapter1.GluingHorizontal
import Masullo.PartIV.Chapter1.LargeGenericLocus_SpectrumTools_Imports

/-! Base change and residue field realization of rank-one points for Complete IV.1.5.1. -/

public section
noncomputable section

namespace Masullo.PartIV.Chapter1
open CategoryTheory Masullo.ADIII NumberField IsDedekindDomain TauCeti Filter
open scoped TensorProduct

universe u
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

/-- Realize a multiplicative seminorm in a complete normed field. -/
theorem large_complete_realization {E : Type u} [CommRing E] (q : MulRingSeminorm E) :
    ∃ (K : Type u) (_ : NormedField K) (_ : CompleteSpace K) (f : E →+* K),
      ∀ a, ‖f a‖ = q a := by
  obtain ⟨K, _, f, hf⟩ := Torsion.realize q
  refine ⟨UniformSpace.Completion K, inferInstance, inferInstance,
    UniformSpace.Completion.coeRingHom.comp f, fun a ↦ ?_⟩
  exact (UniformSpace.Completion.norm_coe (f a)).trans (hf a)

/-- Restrict a normalized rank-one point on a base-changed algebra to the original algebra. -/
@[expose] def large_spectrumPull {U V : TestOverX M} (p : U ⟶ V)
    (E : Type u) [CommRing E] [Algebra U.test.carrier E] {ρ : ℝ} :
    letI := p.hom.toRingHom.toAlgebra
    RankOneSpectrumOver V.test (V.pt.coord 1) ρ (V.test.carrier ⊗[U.test.carrier] E) →
      RankOneSpectrumOver U.test (U.pt.coord 1) ρ E := by
  let _ := p.hom.toRingHom.toAlgebra
  intro y
  let j : E →ₐ[U.test.carrier] V.test.carrier ⊗[U.test.carrier] E := Algebra.TensorProduct.includeRight
  let q : MulRingSeminorm E :=
    { toFun := fun a ↦ y.seminorm (j a)
      map_zero' := by rw [map_zero, map_zero]
      map_one' := by rw [map_one, map_one]
      map_mul' _ _ := by rw [map_mul, map_mul]
      neg' _ := by rw [map_neg, map_neg_eq_map]
      add_le' _ _ := by rw [map_add]; exact map_add_le_add y.seminorm _ _ }
  have h (a : U.test.carrier) : j (algebraMap U.test.carrier E a) =
      algebraMap V.test.carrier (V.test.carrier ⊗[U.test.carrier] E) (p.hom.toRingHom a) := by
    rw [j.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
    rfl
  have hr : (fun a ↦ q (algebraMap U.test.carrier E a)) = fun a ↦
      y.seminorm (algebraMap V.test.carrier (V.test.carrier ⊗[U.test.carrier] E) (p.hom.toRingHom a)) :=
    funext fun a ↦ congrArg y.seminorm (h a)
  refine ⟨q, hr.symm ▸ y.continuous_comap.comp p.hom.continuous_toRingHom, ?_, ?_⟩
  · intro a ha
    exact (congrFun hr a).trans_le (y.le_one_on_plus _ (p.hom.map_mem_plus _ ha))
  · exact (congrFun hr (U.pt.coord 1)).trans
      ((congrArg (fun a ↦ y.seminorm (algebraMap V.test.carrier _ a))
        (congrArg (fun x ↦ x.coord 1) p.map_pt)).trans y.normalized)

/-- Restriction of rank-one points is continuous in the evaluation topology. -/
theorem large_spectrumPull_continuous {U V : TestOverX M} (p : U ⟶ V)
    (E : Type u) [CommRing E] [Algebra U.test.carrier E] {ρ : ℝ} :
    Continuous (large_spectrumPull p E (ρ := ρ)) := by
  let _ := p.hom.toRingHom.toAlgebra
  apply continuous_induced_rng.mpr
  exact continuous_pi fun a ↦ (continuous_apply (1 ⊗ₜ[U.test.carrier] a)).comp continuous_induced_dom

/-- A point of the original algebra lifts over a test mapping to its base completed residue field. -/
theorem large_spectrumLift {U V : TestOverX M} (p : U ⟶ V)
    (E : Type u) [CommRing E] [Algebra U.test.carrier E] {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (z : RankOneSpectrumOver U.test (U.pt.coord 1) ρ E)
    (φ : V ⟶ U.atRankOne z.basePoint hρ hρ')
    (hφ : p ≫ φ = U.toRankOne z.basePoint hρ hρ') :
    letI := p.hom.toRingHom.toAlgebra
    ∃ y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ (V.test.carrier ⊗[U.test.carrier] E),
      large_spectrumPull p E y = z ∧
      ∀ a, y.basePoint.seminorm a = @Norm.norm z.basePoint.CompletedResidueField _ (φ.hom.toRingHom a) := by
  let _ := p.hom.toRingHom.toAlgebra
  let x := z.basePoint
  obtain ⟨K, _, _, f, hf⟩ := large_complete_realization z.seminorm
  obtain ⟨j, hj, hjbase⟩ := Torsion.extendResidue x (f.comp (algebraMap U.test.carrier E))
    (fun a ↦ hf (algebraMap U.test.carrier E a))
  let b := j.comp φ.hom.toRingHom
  have hb (a : U.test.carrier) : b (p.hom.toRingHom a) = f (algebraMap U.test.carrier E a) := by
    have he := RingHom.congr_fun (congrArg (fun ψ ↦ ψ.hom.toRingHom) hφ) a
    change φ.hom.toRingHom (p.hom.toRingHom a) = (x.residueFieldTestHom hρ hρ').toRingHom a at he
    rw [x.residueFieldTestHom_toRingHom] at he
    exact (congrArg j he).trans (hjbase a)
  let _ : Algebra U.test.carrier K := (f.comp (algebraMap U.test.carrier E)).toAlgebra
  let _ : Algebra V.test.carrier K := b.toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier K := IsScalarTower.of_algebraMap_eq fun a ↦ (hb a).symm
  let l : E →ₐ[U.test.carrier] K := { f with commutes' := fun _ ↦ rfl }
  let w : V.test.carrier ⊗[U.test.carrier] E →ₐ[V.test.carrier] K :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) l (fun _ _ ↦ Commute.all _ _)
  have hw (r : E) : w (1 ⊗ₜ[U.test.carrier] r) = f r := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  let q : MulRingSeminorm (V.test.carrier ⊗[U.test.carrier] E) :=
    { toFun := fun a ↦ ‖w a‖
      map_zero' := by rw [map_zero, norm_zero]
      map_one' := by rw [map_one, norm_one]
      map_mul' _ _ := by rw [map_mul, norm_mul]
      neg' _ := by rw [map_neg, norm_neg]
      add_le' _ _ := by rw [map_add]; exact norm_add_le _ _ }
  have hq (a : V.test.carrier) : q (algebraMap V.test.carrier _ a) = @Norm.norm x.CompletedResidueField _ (φ.hom.toRingHom a) :=
    (congrArg norm (w.commutes a)).trans (hj.norm_map_of_map_zero (map_zero j) _)
  have hn : q (algebraMap V.test.carrier _ (V.pt.coord 1)) = ρ := by
    have he : φ.hom.toRingHom (V.pt.coord 1) = x.residueMap (U.pt.coord 1) :=
      (congrArg (fun pt ↦ pt.coord 1) φ.map_pt).trans
        (RingHom.congr_fun (x.residueFieldTestHom_toRingHom hρ hρ') _)
    exact (hq _).trans ((congrArg (@Norm.norm x.CompletedResidueField _) he).trans
      ((x.norm_residueMap _).trans x.normalized))
  have hcont : Continuous (fun a : V.test.carrier ↦ @Norm.norm x.CompletedResidueField _ (φ.hom.toRingHom a)) := by
    let f' : V.test.carrier →+* x.CompletedResidueField := φ.hom.toRingHom
    have hcf : Continuous f' := φ.hom.continuous_toRingHom
    exact hcf.norm
  let y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ (V.test.carrier ⊗[U.test.carrier] E) :=
    ⟨q, (funext hq).symm ▸ hcont,
      fun a ha ↦ (hq a).trans_le (φ.hom.map_mem_plus _ ha), hn⟩
  refine ⟨y, RankOneSpectrumOver.ext (MulRingSeminorm.ext fun a ↦ ?_), hq⟩
  exact (congrArg norm (hw a)).trans (hf a)

/-- An isometric factorization of completed residue fields gives a map of the corresponding tests. -/
theorem large_residue_test_map {U V : TestOverX M} (p : U ⟶ V)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (q : RankOneSpectrum V.test (V.pt.coord 1) ρ)
    (j : x.CompletedResidueField →+* q.CompletedResidueField) (hj : Isometry j)
    (hbase : ∀ a, j (x.residueMap a) = q.residueMap (p.hom.toRingHom a)) :
    ∃ ψ : U.atRankOne x hρ hρ' ⟶ V.atRankOne q hρ hρ',
      ψ.hom.toRingHom = j ∧ U.toRankOne x hρ hρ' ≫ ψ = p ≫ V.toRankOne q hρ hρ' := by
  let ψ : (U.atRankOne x hρ hρ').test ⟶ (V.atRankOne q hρ hρ').test :=
    { toRingHom := j
      continuous_toRingHom := hj.continuous
      map_mem_plus := fun a ha ↦ (hj.norm_map_of_map_zero (map_zero j) a).trans_le ha
      commutes := RingHom.ext fun b ↦ (hbase (U.test.algebraMapB b)).trans
        (congrArg q.residueMap (RingHom.congr_fun p.hom.commutes b)) }
  have hψ : (U.toRankOne x hρ hρ').hom ≫ ψ = p.hom ≫ (V.toRankOne q hρ hρ').hom := by
    apply UniformTateTest.Hom.ext
    show j.comp (x.residueFieldTestHom hρ hρ').toRingHom =
      (q.residueFieldTestHom hρ hρ').toRingHom.comp p.hom.toRingHom
    rw [x.residueFieldTestHom_toRingHom, q.residueFieldTestHom_toRingHom]
    exact RingHom.ext hbase
  refine ⟨⟨ψ, ?_⟩, rfl, TestOverX.Hom.ext hψ⟩
  calc
    _ = U.pt.map ((U.toRankOne x hρ hρ').hom ≫ ψ) := (PuncturedTowerPoint.map_comp _ _ _).symm
    _ = U.pt.map (p.hom ≫ (V.toRankOne q hρ hρ').hom) := congrArg (U.pt.map ·) hψ
    _ = _ := by rw [PuncturedTowerPoint.map_comp, p.map_pt]; rfl

section ProductLimits

universe v
variable {ι : Type v}

/-- Lift the points of a finite algebra along the bounded product of their base fields,
and take a limit in the compact normalized spectrum of the base-changed algebra. -/
theorem large_product_lift_limit {U : TestOverX M} (E : Type u) [CommRing E]
    [Algebra U.test.carrier E] [Module.Finite U.test.carrier E] {ρ : ℝ}
    (z : ι → RankOneSpectrumOver U.test (U.pt.coord 1) ρ E)
    (Q : PointProduct U (fun i ↦ (z i).basePoint)) (l : Ultrafilter ι) :
    letI := Q.eval.hom.toRingHom.toAlgebra
    ∃ (w : ι → RankOneSpectrumOver Q.obj.test (Q.obj.pt.coord 1) ρ
          (Q.obj.test.carrier ⊗[U.test.carrier] E))
      (y : RankOneSpectrumOver Q.obj.test (Q.obj.pt.coord 1) ρ (Q.obj.test.carrier ⊗[U.test.carrier] E)),
      (∀ i, large_spectrumPull Q.eval E (w i) = z i) ∧
      (∀ i, (w i).basePoint = Q.point (pure i)) ∧
      Tendsto w l.toFilter (nhds y) ∧ y.basePoint = Q.point l := by
  let _ := Q.eval.hom.toRingHom.toAlgebra
  choose w hw hnorm using fun i ↦
    large_spectrumLift Q.eval E Q.pos Q.lt (z i) (Q.proj i) (Q.eval_proj i)
  have hq (i : ι) : (w i).basePoint = Q.point (pure i) := by
    apply RankOneSpectrum.ext
    refine MulRingSeminorm.ext fun a ↦ (hnorm i a).trans ?_
    exact tendsto_nhds_unique (tendsto_pure_nhds _ _) (Q.point_spec (pure i) a)
  have hu : IsUnit (Q.obj.pt.coord 1) :=
    congrArg (fun p ↦ p.coord 1) Q.eval.map_pt ▸ Q.unit.map Q.eval.hom.toRingHom
  have : CompactSpace (RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ) :=
    RankOneSpectrum.compactSpace_rankOneSpectrum
      (Huber.isPseudoUniformizer_iff.mpr ⟨hu, Q.obj.pt.isTopologicallyNilpotent 1⟩) Q.pos Q.lt
  let I := Q.obj.test.carrier ⊗[U.test.carrier] E
  have : CompactSpace (RankOneSpectrumOver Q.obj.test (Q.obj.pt.coord 1) ρ I) :=
    Torsion.compactSpace_spectrumOver
  let y := (l.map w).lim
  have hy : Tendsto w l.toFilter (nhds y) := (l.map w).le_nhds_lim
  refine ⟨w, y, hw, hq, hy, RankOneSpectrum.ext (MulRingSeminorm.ext fun a ↦ ?_)⟩
  have hc : Continuous (fun t : RankOneSpectrumOver Q.obj.test (Q.obj.pt.coord 1) ρ I ↦
      t.basePoint.seminorm a) := (continuous_apply (algebraMap Q.obj.test.carrier I a)).comp continuous_induced_dom
  exact tendsto_nhds_unique ((hc.tendsto y).comp hy) ((Q.point_spec l a).congr fun i ↦
    ((tendsto_nhds_unique (tendsto_pure_nhds _ _) (Q.point_spec (pure i) a)).trans
      (congrArg (fun x ↦ x.seminorm a) (hq i)).symm))

/-- At a principal ultrafilter the coordinate map factors through the completed residue field. -/
theorem large_product_coordinate_factor {U : TestOverX M} {ρ : ℝ}
    {x : ι → RankOneSpectrum U.test (U.pt.coord 1) ρ} (Q : PointProduct U x) (i : ι) :
    ∃ φ : Q.obj.atRankOne (Q.point (pure i)) Q.pos Q.lt ⟶ U.atRankOne (x i) Q.pos Q.lt,
      Q.obj.toRankOne (Q.point (pure i)) Q.pos Q.lt ≫ φ = Q.proj i ∧
      Function.Injective φ.hom.toRingHom := by
  let q := Q.point (pure i)
  let f := Q.coord i
  have hf (a : Q.obj.test.carrier) : ‖f a‖ = q.seminorm a :=
    tendsto_nhds_unique (tendsto_pure_nhds _ _) (Q.point_spec (pure i) a)
  obtain ⟨j, hj, hjbase⟩ := Torsion.extendResidue q f hf
  let ψ : (Q.obj.atRankOne q Q.pos Q.lt).test ⟶ (U.atRankOne (x i) Q.pos Q.lt).test :=
    { toRingHom := j
      continuous_toRingHom := hj.continuous
      map_mem_plus := fun a ha ↦ (hj.norm_map_of_map_zero (map_zero j) a).trans_le ha
      commutes := RingHom.ext fun b ↦ (hjbase (Q.obj.test.algebraMapB b)).trans
        (RingHom.congr_fun (Q.proj i).hom.commutes b) }
  have hψ : (Q.obj.toRankOne q Q.pos Q.lt).hom ≫ ψ = (Q.proj i).hom := by
    apply UniformTateTest.Hom.ext
    show j.comp (q.residueFieldTestHom Q.pos Q.lt).toRingHom = f
    rw [q.residueFieldTestHom_toRingHom]
    exact RingHom.ext hjbase
  refine ⟨⟨ψ, ?_⟩, TestOverX.Hom.ext hψ, hj.injective⟩
  exact (PuncturedTowerPoint.map_comp _ _ _).symm.trans
    ((congrArg (Q.obj.pt.map ·) hψ).trans (Q.proj i).map_pt)

end ProductLimits

section FamilyProduct

open scoped Topology

variable {ρ : ℝ} {S : TestOverX M} {w : ℕ → RankOneSpectrum S.test (S.pt.coord 1) ρ}

private theorem large_norm_comp_le_memberNorm (A : AdmissibleFamily M ρ) (i : ℕ)
    {S : TestOverX M} (x : RankOneSpectrum S.test (S.pt.coord 1) ρ)
    (f : A.member i ⟶ S.atRankOne x A.hρ₀ A.hρ₁) (a : (A.member i).test.carrier) :
    ‖(show x.CompletedResidueField from f.hom.toRingHom a)‖ ≤ A.memberNorm i a := by
  let r : (A.member i).test.carrier →+* x.CompletedResidueField := f.hom.toRingHom
  let p : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ :=
    { seminorm :=
        { toFun := fun a ↦ ‖r a‖
          map_zero' := by rw [map_zero, norm_zero]
          map_one' := by rw [map_one, norm_one]
          map_mul' := fun a b ↦ by rw [map_mul, norm_mul]
          add_le' := fun a b ↦ by rw [map_add]; exact norm_add_le _ _
          neg' := fun a ↦ by rw [map_neg, norm_neg] }
      continuous_seminorm := by
        have hc : Continuous (r : (A.member i).test.carrier → x.CompletedResidueField) :=
          f.hom.continuous_toRingHom
        exact continuous_norm.comp hc
      le_one_on_plus := fun a ha ↦ f.hom.map_mem_plus a ha
      normalized := by
        have h := congrArg (fun p ↦ p.coord 1) f.map_pt
        have hr : r ((A.member i).pt.coord 1) = x.residueMap (S.pt.coord 1) := by
          exact h.trans (congrFun
            (congrArg DFunLike.coe (x.residueFieldTestHom_toRingHom A.hρ₀ A.hρ₁))
            (S.pt.coord 1))
        exact (congrArg norm hr).trans ((x.norm_residueMap _).trans x.normalized) }
  have hb := (normalizedSpectralNorm_spec (A.member i).test _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).1 a
  exact le_csSup hb ⟨p, rfl⟩

private theorem large_horizontalNorm_le_one (A : AdmissibleFamily M ρ)
    (f : HorizontalField H) (hf : f ∈ (horizontalTest H).plus) :
    horizontalNorm H ρ f ≤ 1 := by
  classical
  by_cases hz : f = 0
  · simp only [horizontalNorm, hz, ite_true, zero_le_one]
  have hp := (HorizontalField.mem_powerSeriesSubring_iff H f).mp hf
  obtain ⟨p, hp⟩ := hp
  have hval : Valued.v (HorizontalField.toLaurentSeries H f) ≤ 1 :=
    (LaurentSeries.val_le_one_iff_eq_coe H _).mpr
      ⟨p, (HorizontalField.toLaurentSeries_ofPowerSeries H p).symm.trans
        (congrArg (HorizontalField.toLaurentSeries H) hp)⟩
  have hn : 0 ≤ (HorizontalField.toLaurentSeries H f).order := by
    by_contra! h
    have hc := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero H (D := 0)).mp
      (by simpa only [neg_zero, WithZero.exp_zero] using hval) _ h
    exact hz ((HorizontalField.toLaurentSeries H).injective (by
      rw [map_zero]
      exact HahnSeries.coeff_order_eq_zero.mp hc))
  rw [horizontalNorm, ite_eq_right hz]
  exact zpow_le_one₀ A.hρ₀ A.hρ₁.le hn

open scoped Pointwise in
private theorem large_continuous_of_norm_unitBall {B K : Type*} [CommRing B] [NormedField K]
    {S : UniformTateTest B} (f : S.carrier →+* K)
    (hplus : ∀ a ∈ S.plus, ‖f a‖ ≤ 1) (u : S.carrierˣ) (hu : ‖f u‖ < 1) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f
  show Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [map_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hu
  have hN : (u ^ n) • (S.plus : Set S.carrier) ∈ 𝓝 (0 : S.carrier) :=
    (S.isOpen_plus.smul (u ^ n)).mem_nhds ⟨0, S.plus.zero_mem, smul_zero _⟩
  refine mem_of_superset hN ?_
  rintro _ ⟨a, ha, rfl⟩
  show dist (f ((u ^ n) • a)) 0 < ε
  have he : (u ^ n) • a = (u : S.carrier) ^ n * a := by
    exact congrArg (fun v : S.carrier ↦ v * a) (map_pow (Units.coeHom S.carrier) u n)
  rw [he, dist_zero_right, map_mul, map_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hplus a ha)).trans_lt hn

private theorem large_lift_bounded_family_map {K : Type u} [NormedField K]
    (A : AdmissibleFamily M ρ) (r : FamilyTestRing A →+* K)
    (hker : RingHom.ker (familyTestToHorizontal A).toRingHom ≤ RingHom.ker r)
    (hbound : ∀ a, ‖r a‖ ≤ BoundedProduct.norm A a.val) :
    ∃ f : HorizontalField H →+* K,
      (∀ a, f ((familyTestToHorizontal A).toRingHom a) = r a) ∧
      ∀ y, ‖f y‖ ≤ horizontalNorm H ρ y := by
  let π := (familyTestToHorizontal A).toRingHom
  let f : HorizontalField H →+* K :=
    π.liftOfSurjective (familyTestToHorizontal_spec A).2.1 ⟨r, hker⟩
  have hf (a : FamilyTestRing A) : f (π a) = r a := RingHom.liftOfSurjective_comp_apply ..
  refine ⟨f, hf, fun y ↦ ?_⟩
  rw [← (familyBoundaryMap_spec A).2.2.1 y, quotientNorm]
  apply le_csInf
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (familyBoundaryMap A y)
    exact ⟨_, b, hb, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    let a : FamilyTestRing A := ⟨b, y, hb.symm⟩
    have ha : π a = y := (familyBoundaryMap_spec A).2.2.2
      (((familyTestToHorizontal_spec A).1 a).trans hb)
    exact (congrArg (fun y ↦ ‖f y‖) ha.symm).trans_le
      ((congrArg norm (hf a)).trans_le (hbound a))

private theorem large_prod_ext (B : PointProduct S w) {a b : B.obj.test.carrier}
    (h : ∀ i, B.coord i a = B.coord i b) : a = b :=
  ((B.bijection (fun i ↦ B.coord i b)).mp (B.bounded b)).unique h (fun _ ↦ rfl)

private theorem large_prod_ringHom (B : PointProduct S w) {R : Type u} [CommRing R]
    (π : ∀ i, R →+* (w i).CompletedResidueField)
    (hb : ∀ a, ∃ r : ℝ, ∀ i, ‖π i a‖ ≤ r) :
    ∃ f : R →+* B.obj.test.carrier, ∀ a i, B.coord i (f a) = π i a := by
  choose f hf using fun a ↦ ((B.bijection (fun i ↦ π i a)).mp (hb a)).exists
  have h (a : R) (i : ℕ) : B.coord i (f a) = π i a := hf a i
  exact ⟨{ toFun := f
           map_zero' := large_prod_ext B fun i ↦ by rw [h, map_zero, map_zero]
           map_one' := large_prod_ext B fun i ↦ by rw [h, map_one, map_one]
           map_add' := fun a b ↦ large_prod_ext B fun i ↦ by rw [h, map_add, map_add, h, h]
           map_mul' := fun a b ↦ large_prod_ext B fun i ↦ by rw [h, map_mul, map_mul, h, h] }, h⟩

/-- The bounded product receives any family test whose members map to its factors. -/
theorem large_prod_lift (A : AdmissibleFamily M ρ) (B : PointProduct S w)
    (φ : ∀ i, A.member i ⟶ S.atRankOne (w i) B.pos B.lt) :
    ∃ f : familyTestObj A ⟶ B.obj, ∀ i, familyTestProjHom A i ≫ φ i = f ≫ B.proj i := by
  let p (i : ℕ) := familyTestProjHom A i ≫ φ i
  let π (i : ℕ) : FamilyTestRing A →+* (w i).CompletedResidueField := (p i).hom.toRingHom
  have hn (a : FamilyTestRing A) (i : ℕ) : ‖π i a‖ ≤ BoundedProduct.norm A a.val :=
    (large_norm_comp_le_memberNorm A i (w i) (φ i) (a.val.val i)).trans
      ((large_familyNorm_le_iff A _ _).mp le_rfl i)
  obtain ⟨f, hf⟩ := large_prod_ringHom B π fun a ↦ ⟨_, hn a⟩
  have hc : Continuous f := by
    let : MetricSpace (FamilyTestRing A) := inferInstanceAs (MetricSpace (familyTestSubring A))
    apply continuous_of_continuousAt_zero f
    intro N hN
    rw [map_zero] at hN
    obtain ⟨ε, hε, hsub⟩ := (B.topology N).mp hN
    refine Filter.mem_map.mpr (mem_of_superset (Metric.ball_mem_nhds _ hε) fun a ha ↦
      hsub (fun i ↦ ?_))
    have he : dist a 0 = BoundedProduct.norm A a.val :=
      congrArg (BoundedProduct.norm A) (sub_zero a.val)
    exact ((congrArg norm (hf a i)).trans_le (hn a i)).trans_lt (he ▸ Metric.mem_ball.mp ha)
  let ψ : familyTest A ⟶ B.obj.test :=
    { toRingHom := f
      continuous_toRingHom := hc
      map_mem_plus := fun a ha ↦ (B.plus _).mpr fun i ↦
        (congrArg norm (hf a i)).trans_le ((hn a i).trans ((mem_compatiblePlus_iff A a).mp ha).1)
      commutes := RingHom.ext fun b ↦ large_prod_ext B fun i ↦
        (hf ((familyTest A).algebraMapB b) i).trans
          ((RingHom.congr_fun (p i).hom.commutes b).trans
            (RingHom.congr_fun (B.proj i).hom.commutes b).symm) }
  refine ⟨⟨ψ, PuncturedTowerPoint.ext (funext fun n ↦ large_prod_ext B fun i ↦ ?_)⟩, fun i ↦
    TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun a ↦ (hf a i).symm))⟩
  exact (hf ((familyTestObj A).pt.coord n) i).trans
    ((congrArg (fun q ↦ q.coord n) (p i).map_pt).trans
      (congrArg (fun q ↦ q.coord n) (B.proj i).map_pt).symm)

/-- Paper: Complete IV.1.5.1, p. 389. At a free ultrafilter the map
from R kills the null ideal, inducing the horizontal tower. -/
theorem large_free_boundary (A : AdmissibleFamily M ρ) (Q : PointProduct S w)
    (incl : familyTestObj A ⟶ Q.obj)
    (φ : ∀ i, A.member i ⟶ S.atRankOne (w i) Q.pos Q.lt)
    (hφ : ∀ i, familyTestProjHom A i ≫ φ i = incl ≫ Q.proj i)
    (l : Ultrafilter ℕ) (hl : l.toFilter ≤ cofinite) :
    ∃ θ : horizontalTestObj M ⟶ Q.obj.atRankOne (Q.point l) Q.pos Q.lt,
      incl ≫ Q.obj.toRankOne (Q.point l) Q.pos Q.lt = familyTestToHorizontalHom A ≫ θ := by
  let q := Q.point l
  let π := (familyTestToHorizontal A).toRingHom
  let r : FamilyTestRing A →+* q.CompletedResidueField := q.residueMap.comp incl.hom.toRingHom
  have hcoord (i : ℕ) (a : FamilyTestRing A) :
      ‖Q.coord i (incl.hom.toRingHom a)‖ ≤ A.memberNorm i (a.val.val i) := by
    have h := RingHom.congr_fun
      (congrArg (fun φ ↦ φ.hom.toRingHom) (hφ i)) a
    exact (congrArg (fun x : (w i).CompletedResidueField ↦ ‖x‖)
      h.symm).trans_le (large_norm_comp_le_memberNorm A i _ (φ i) (a.val.val i))
  have hker : RingHom.ker π ≤ RingHom.ker r := by
    intro a ha
    have hn : Tendsto (fun i ↦ A.memberNorm i (a.val.val i)) cofinite (𝓝 0) :=
      ((familyTestToHorizontal_spec A).2.2 a).mp ha
    have hz := le_of_tendsto_of_tendsto' (Q.point_spec l (incl.hom.toRingHom a))
      (hn.mono_left hl) (fun i ↦ hcoord i a)
    exact norm_eq_zero.mp (le_antisymm ((q.norm_residueMap _).trans_le hz) (norm_nonneg _))
  have hbound (a : FamilyTestRing A) : ‖r a‖ ≤ BoundedProduct.norm A a.val := by
    show ‖q.residueMap (incl.hom.toRingHom a)‖ ≤ _
    rw [q.norm_residueMap]
    apply le_of_tendsto (Q.point_spec l (incl.hom.toRingHom a))
    obtain ⟨b, hb⟩ := a.val.property
    exact Eventually.of_forall fun i ↦ (hcoord i a).trans
      (le_csSup ⟨b, Set.forall_mem_range.mpr hb⟩ ⟨i, rfl⟩)
  obtain ⟨f₀, hf₀, hn⟩ := large_lift_bounded_family_map A r hker hbound
  let f : (horizontalTest H).carrier →+* q.CompletedResidueField := f₀
  have hf (a : FamilyTestRing A) : f (π a) = r a := hf₀ a
  have hφplus (a : HorizontalField H) (ha : a ∈ (horizontalTest H).plus) : ‖f a‖ ≤ 1 :=
    (hn a).trans (large_horizontalNorm_le_one A a ha)
  have hπ (n : ℕ+) : π ((familyTestObj A).pt.coord n) = (horizontalPoint M).coord n :=
    congrArg (fun p ↦ p.coord n) (familyTestObj_spec A).2
  have hr (n : ℕ+) : r ((familyTestObj A).pt.coord n) = q.residueMap (Q.obj.pt.coord n) :=
    congrArg q.residueMap (congrArg (fun p ↦ p.coord n) incl.map_pt)
  have hh (n : ℕ+) : f ((horizontalPoint M).coord n) = q.residueMap (Q.obj.pt.coord n) :=
    (congrArg f (hπ n).symm).trans ((hf _).trans (hr n))
  have hunit : IsUnit ((horizontalPoint M).coord 1) := by
    have hne : (horizontalPoint M).coord 1 ≠ 0 := by
      intro h
      have h' := congrArg (fun a : q.CompletedResidueField ↦ ‖a‖) (hh 1)
      rw [h, map_zero, norm_zero, q.norm_residueMap, q.normalized] at h'
      exact Q.pos.ne' h'.symm
    exact (@isUnit_iff_ne_zero (HorizontalField H) _ _).mpr hne
  let ψ : (horizontalTestObj M).test ⟶ (Q.obj.atRankOne q Q.pos Q.lt).test :=
    { toRingHom := f
      continuous_toRingHom :=
        large_continuous_of_norm_unitBall f hφplus hunit.unit (by
          rw [hunit.unit_spec, hh, q.norm_residueMap, q.normalized]
          exact Q.lt)
      map_mem_plus := hφplus
      commutes := RingHom.ext fun b ↦
        (congrArg f (RingHom.congr_fun (familyTestToHorizontal A).commutes b).symm).trans
          ((hf _).trans (congrArg q.residueMap (RingHom.congr_fun incl.hom.commutes b))) }
  refine ⟨⟨ψ, PuncturedTowerPoint.ext (funext fun n ↦ ?_)⟩, ?_⟩
  · exact (hh n).trans (congrArg (fun k ↦ k (Q.obj.pt.coord n))
      (q.residueFieldTestHom_toRingHom Q.pos Q.lt)).symm
  · apply TestOverX.Hom.ext
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro a
    exact (congrArg (fun k ↦ k (incl.hom.toRingHom a))
      (q.residueFieldTestHom_toRingHom Q.pos Q.lt)).trans (hf a).symm

end FamilyProduct

section MixedNeighbourhood

open scoped Topology

variable {ρ : ℝ} {U : TestOverX M} {ϖ : U.test.carrier}

private def large_chartBallIdeal (x : RankOneSpectrum U.test ϖ ρ) (ε : ℝ) (hε : 0 < ε) :
    Ideal (𝓞 H) where
  carrier := {a | x.seminorm (U.test.algebraMapB a) < ε}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using hε
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (x.isNonarchimedean _ _).trans_lt (max_lt ha hb)
  smul_mem' a b hb := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg x.seminorm _)
      (x.le_one_on_plus _ (U.test.map_mem_plus a))).trans_lt hb

private theorem large_chartBallIdeal_prime (x : RankOneSpectrum U.test ϖ ρ) :
    (large_chartBallIdeal x 1 zero_lt_one).IsPrime := by
  have he (a) : a ∈ large_chartBallIdeal x 1 zero_lt_one ↔ x.seminorm (U.test.algebraMapB a) < 1 :=
    Iff.rfl
  refine ⟨fun h ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 := (he 1).mp (h ▸ Submodule.mem_top)
    rw [map_one, map_one] at h1
    exact lt_irrefl _ h1
  · rw [he, he]
    rw [he, map_mul, map_mul] at hab
    by_contra! h
    exact hab.not_ge (one_le_mul_of_one_le_of_one_le h.1 h.2)

private theorem large_centre_exists (x : RankOneSpectrum U.test ϖ ρ) (hh : ¬ IsHorizontal x) :
    ∃ v : ChartPlace H, v.w.asIdeal = large_chartBallIdeal x 1 zero_lt_one := by
  let I := large_chartBallIdeal x 1 zero_lt_one
  have hI : I ≠ ⊥ := by
    intro he
    apply hh
    intro b hb
    refine (x.le_one_on_plus _ (U.test.map_mem_plus b)).eq_of_not_lt fun h ↦ ?_
    exact hb (Ideal.mem_bot.mp (he ▸ (show b ∈ I from h)))
  let w : HeightOneSpectrum (𝓞 H) := ⟨I, large_chartBallIdeal_prime x, hI⟩
  obtain ⟨v, hv, _⟩ := chartPlace_exists w
  exact ⟨v, congrArg HeightOneSpectrum.asIdeal hv⟩

-- A single strict bound on generators cuts out a neighbourhood on which
-- the whole centre ideal is uniformly small.
private theorem large_centre_neighbourhood {E : Type u} [CommRing E] [Algebra U.test.carrier E]
    (z : RankOneSpectrumOver U.test (U.pt.coord 1) ρ E)
    (v : ChartPlace H) (hv : v.w.asIdeal = large_chartBallIdeal z.basePoint 1 zero_lt_one) :
    ∃ (δ : ℝ) (O : Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ E)),
      0 < δ ∧ δ < 1 ∧ IsOpen O ∧ z ∈ O ∧
        ∀ y ∈ O, ∀ b ∈ v.w.asIdeal, y.basePoint.seminorm (U.test.algebraMapB b) < δ := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian v.w.asIdeal
  have hspan : Ideal.span (s : Set (𝓞 H)) = v.w.asIdeal := hs
  have hg : ∀ᶠ δ in 𝓝 (1 : ℝ), ∀ b : s, z.basePoint.seminorm (U.test.algebraMapB b) < δ := by
    refine eventually_all.mpr fun b ↦ eventually_gt_nhds ?_
    have hb : b.val ∈ large_chartBallIdeal z.basePoint 1 zero_lt_one := by
      rw [← hv, ← hspan]
      exact Ideal.subset_span b.property
    exact hb
  have hlt : ∀ᶠ δ in 𝓝[<] (1 : ℝ), δ < 1 := self_mem_nhdsWithin
  obtain ⟨δ, hδ', hδ, hz⟩ := (hlt.and
    (((eventually_gt_nhds zero_lt_one).and hg).filter_mono nhdsWithin_le_nhds)).exists
  let O := {y : RankOneSpectrumOver U.test (U.pt.coord 1) ρ E |
    ∀ b : s, y.basePoint.seminorm (U.test.algebraMapB b) < δ}
  refine ⟨δ, O, hδ, hδ', ?_, hz, ?_⟩
  · simp only [O, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun b ↦ isOpen_lt ?_ continuous_const
    exact (continuous_apply (algebraMap U.test.carrier E
      (U.test.algebraMapB b))).comp continuous_induced_dom
  · intro y hy
    have hi : v.w.asIdeal ≤ large_chartBallIdeal y.basePoint δ hδ := by
      rw [← hspan]
      exact Ideal.span_le.mpr fun b hb ↦ hy ⟨b, hb⟩
    exact fun _ hb ↦ hi hb

/-- A nonhorizontal point has an open neighbourhood on which all elements of one place
ideal are uniformly small. -/
theorem large_centre_neighbourhood_of_nonhorizontal {E : Type u} [CommRing E] [Algebra U.test.carrier E]
    (z : RankOneSpectrumOver U.test (U.pt.coord 1) ρ E) (hz : ¬ IsHorizontal z.basePoint) :
    ∃ (v : ChartPlace H) (δ : ℝ) (O : Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ E)),
      0 < δ ∧ δ < 1 ∧ IsOpen O ∧ z ∈ O ∧
        ∀ y ∈ O, ∀ b ∈ v.w.asIdeal, y.basePoint.seminorm (U.test.algebraMapB b) < δ := by
  obtain ⟨v, hv⟩ := large_centre_exists z.basePoint hz
  obtain ⟨δ, O, hδ, hδ', hO, hzO, ho⟩ := large_centre_neighbourhood z v hv
  exact ⟨v, δ, O, hδ, hδ', hO, hzO, ho⟩

/-- Uniform smallness of the place ideal gives an integral local test on the product. -/
theorem large_product_integralLocal {S : TestOverX M} {ι : Type u}
    {x : ι → RankOneSpectrum S.test (S.pt.coord 1) ρ} (Q : PointProduct S x)
    (v : ChartPlace H) {δ : ℝ} (hδ : δ < 1)
    (h : ∀ i, ∀ b ∈ v.w.asIdeal, (x i).seminorm (S.test.algebraMapB b) < δ) :
    ∃ W : IntegralLocalTest M v.w, W.toTestOverX = Q.obj := by
  let i := algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)
  let : UniformSpace (𝓞 H) := UniformSpace.comap i inferInstance
  have hi : IsUniformInducing i := ⟨rfl⟩
  have : IsUniformAddGroup (𝓞 H) := IsUniformInducing.isUniformAddGroup i hi
  have hc : UniformContinuous Q.obj.test.algebraMapB := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero]
    intro N hN
    obtain ⟨ε, hε, hsub⟩ := (Q.topology N).mp hN
    let J := ⨅ j, large_chartBallIdeal (x j) ε hε
    have hrad : v.w.asIdeal ≤ J.radical := by
      intro a ha
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hδ
      refine Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_iInf.mpr fun j ↦ ?_⟩
      have hpow := pow_le_pow_left₀ (apply_nonneg _ _) (h j a ha).le n
      show (x j).seminorm (S.test.algebraMapB (a ^ n)) < ε
      rw [map_pow, map_pow]
      exact hpow.trans_lt hn
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
      (IsNoetherian.noetherian v.w.asIdeal)
    have hm := (v.w.isOpen_maximalIdeal_pow_adicCompletionIntegers (K := H) n).mem_nhds
      (zero_mem (IsLocalRing.maximalIdeal (v.w.adicCompletionIntegers H) ^ n))
    have ht := hi.isInducing.continuous.tendsto (0 : 𝓞 H)
    rw [map_zero] at ht
    refine Filter.mem_map.mpr (mem_of_superset (ht hm) fun a ha ↦ hsub fun j ↦ ?_)
    have ha' : a ∈ v.w.asIdeal ^ n := by
      rw [← v.w.under_maximalIdeal_pow_adicCompletionIntegers (K := H)]
      exact ha
    show ‖Q.coord j (Q.obj.test.algebraMapB a)‖ < ε
    have he : Q.eval.hom.toRingHom (S.test.algebraMapB a) = Q.obj.test.algebraMapB a :=
      RingHom.congr_fun Q.eval.hom.commutes a
    rw [← he, Q.coord_eval, (x j).norm_residueMap]
    exact Ideal.mem_iInf.mp (hn ha') j
  have hd : DenseRange i := v.w.denseRange_algebraMap_adicCompletionIntegers (K := H)
  have hE := IsDenseInducing.continuous_extendRingHom hi hd hc
  have hplus : ∀ a, IsDenseInducing.extendRingHom hi hd hc a ∈ Q.obj.test.plus := by
    intro a
    refine hd.induction_on a ?_ fun b ↦ ?_
    · exact (Q.obj.test.plus.toAddSubgroup.isClosed_of_isOpen Q.obj.test.isOpen_plus).preimage hE
    · rw [IsDenseInducing.extendRingHom_eq hi hd hc]
      exact Q.obj.test.map_mem_plus b
  exact ⟨⟨Q.obj, IsDenseInducing.extendRingHom hi hd hc, hE, hplus,
    RingHom.ext (IsDenseInducing.extendRingHom_eq hi hd hc)⟩, rfl⟩

/-- A compact source with a clopen inverse image separates the two sides on its covered open set. -/
theorem large_open_on_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} {O D : Set Y} (hf : Continuous f)
    (hO : IsOpen O) (hcov : O ⊆ Set.range f) (h : IsClopen (f ⁻¹' D)) :
    IsOpen (O ∩ D) ∧ IsOpen (O \ D) := by
  have he (A : Set Y) : O \ A = O \ f '' (f ⁻¹' A) := by
    ext y
    refine ⟨fun ⟨hy, ha⟩ ↦ ⟨hy, fun ⟨x, hx, he⟩ ↦ ha (he ▸ (hx : f x ∈ A))⟩, ?_⟩
    rintro ⟨hy, ha⟩
    obtain ⟨x, rfl⟩ := hcov hy
    exact ⟨hy, fun h ↦ ha ⟨x, h, rfl⟩⟩
  have ho (A : Set Y) (ha : IsClosed (f ⁻¹' A)) : IsOpen (O \ A) := by
    rw [he A]
    exact hO.sdiff (ha.isCompact.image hf).isClosed
  exact ⟨by simpa only [Set.sdiff_eq, compl_compl] using ho Dᶜ h.compl.isClosed, ho D h.isClosed⟩

end MixedNeighbourhood

end Masullo.PartIV.Chapter1
