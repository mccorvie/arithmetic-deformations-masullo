module

public import Masullo.PartI.Chapter2.Crystals.Coefficients
import Masullo.PartI.Chapter2.Crystals.Series_Imports

/-! The modules `M^{(a)} = lim_r (B^a_{U,V,r} ⊗_{A_r,p_0} M_r)` and the series on the completed
diagonal (Complete Lemma I.2.2.2.2, p. 59). -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Site Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Scholze.RelativeNerve Hab
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
  (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R)

/-- Paper: Complete §I.2.2.2, equation (I.2.2.2.4), p. 59. The module
`B^a_{U,V,r} ⊗_{A_r,p_i} M_r` of the system at the chart `(U, V, r)`. -/
@[expose] def powModule (a : ℕ) (r : ℕ+) : ModuleCat.{0} ((cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌) :=
  pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (0 : Fin (a + 1)) (M.obj (Opposite.op ⟨ℓ, r⟩))

/-- Paper: Complete §I.2.2.2, p. 59. The element `1 ⊗ v` of `B^a_{U,V,r} ⊗_{A_r,p_0} M_r`. -/
@[expose] def powUnit (a : ℕ) (r : ℕ+) (v : systemModule M ℓ r) : powModule M ℓ a r :=
  (((ModuleCat.extendRestrictScalarsAdj
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom).unit.app
      (M.obj (Opposite.op ⟨ℓ, r⟩))).hom v : _)

variable {M}

/-- Paper: Complete §I.2.2.2, p. 59. The base change map
`B^a_{U,V,s} ⊗_{A_s,p_0} M_s → B^a_{U,V,r} ⊗_{A_r,p_0} M_r` for `r ≤ s`, as a function: the
extension of scalars along the reduction of precision, followed by the base change
isomorphism of the Cartesian module. -/
@[expose] def powTrans (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (y : powModule M ℓ a s) : powModule M ℓ a r :=
  ((pullSwap (cosimpMap R (precisionHom ℓ h)) (M' := M.obj (Opposite.op ⟨ℓ, s⟩))
      (0 : Fin (a + 1)) ≪≫
    pullMapIso (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (0 : Fin (a + 1))
      (@asIso _ _ _ _ _ (hM.bc h))).hom).hom
    (((ModuleCat.extendRestrictScalarsAdj ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom).unit.app
      (powModule M ℓ a s)).hom y)

/-- Paper: Complete §I.2.2.2, equation (I.2.2.2.4), p. 59. The families
`(y_r)_r` compatible with the base change maps: the elements of
`M^{(a)} = lim_r (B^a_{U,V,r} ⊗_{A_r,p_0} M_r)`. -/
@[expose] def powCompat (hM : TowerAt M ℓ) (a : ℕ)
    (y : ∀ r : ℕ+, powModule M ℓ a r) : Prop :=
  ∀ {r s : ℕ+} (h : r ≤ s), y r = powTrans ℓ hM a h (y s)

theorem powCompat_def (hM : TowerAt M ℓ) (a : ℕ)
    (y : ∀ r : ℕ+, powModule M ℓ a r) :
    powCompat ℓ hM a y ↔ ∀ {r s : ℕ+} (h : r ≤ s), y r = powTrans ℓ hM a h (y s) := Iff.rfl

/-- The scalar `s ∈ S` acting on `B^a_{U,V,r} ⊗_{A_r,p_0} M_r` through `S → B^a_{U,V,r}`. -/
@[expose] def powScalar (a : ℕ) (r : ℕ+) (s : S) (y : powModule M ℓ a r) : powModule M ℓ a r :=
  (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ from
    Index.res (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) (scalarB (labelPresentation ℓ) a s)) • y

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. The product `N_ν(X, Y) · (1 ⊗ v)`, in
`B^1_{U,V,r} ⊗_{A_r,p_0} M_r`, of the residue of the divided difference `N_ν` in `B^1_{U,V,r}`
and the element `1 ⊗ v`. -/
@[expose] def newtonTerm (ν : Exps ℓ.generators.val.card) (r : ℕ+) (v : systemModule M ℓ r) :
    powModule M ℓ 1 r :=
  (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌ from
    Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonB (labelPresentation ℓ) ν)) • powUnit M ℓ 1 r v

/-- Paper: Complete Lemma I.2.2.2.2, equation (I.2.2.2.5), p. 59. The series
`∑_ν N_ν(X, Y) v_ν` at the level `r`; it is meaningful when only finitely many terms are
nonzero (the condition of `SeriesCondition`), and is defined by `finsum` (zero for an infinite
support). -/
@[expose] def seriesAt (v : Exps ℓ.generators.val.card → Mlim M ℓ) (r : ℕ+) : powModule M ℓ 1 r :=
  ∑ᶠ ν, newtonTerm ℓ ν r ((v ν).1 r)

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. The condition on the coefficients: for each `r ≥ 1`
the images of `v_ν` in `M_r / d_r M_r` vanish for all sufficiently large `|ν|`. -/
@[expose] def SeriesCondition (v : Exps ℓ.generators.val.card → Mlim M ℓ) : Prop :=
  ∀ r : ℕ+, ∃ N : ℕ, ∀ ν : Exps ℓ.generators.val.card, N ≤ ν.deg →
    ∃ y : systemModule M ℓ r,
      (v ν).1 r = coeffProj ℓ r (coeffScalar ℓ (dScalar r.val)) • y

theorem SeriesCondition_def (v : Exps ℓ.generators.val.card → Mlim M ℓ) :
    SeriesCondition ℓ v ↔ ∀ r : ℕ+, ∃ N : ℕ, ∀ ν : Exps ℓ.generators.val.card, N ≤ ν.deg →
      ∃ y : systemModule M ℓ r,
        (v ν).1 r = coeffProj ℓ r (coeffScalar ℓ (dScalar r.val)) • y := Iff.rfl

section

private theorem sw340_r39_coeffProj_scalar (r : ℕ+) (s : S) :
    coeffProj ℓ r (coeffScalar ℓ s) =
      Index.res (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) (scalarB (labelPresentation ℓ) 0 s) := by
  let U := (labelPresentation ℓ).blocks 0
  let X := U.fractional
  let b := scalarB (labelPresentation ℓ) 0 s
  have hs : coeffScalar ℓ s = U.toHabiroEnvelope b :=
    (ToricPresentation.toHabiroEnvelope_algebraMap U s).symm
  rw [hs]
  have he : X.GHEquiv.symm (X.HSystem.of b) = X.GSystem.of b := by
    exact X.HSystem.map_of X.GSystem (RingHom.id _) (fun n => 3 * n)
      (fun _ _ hle => Nat.mul_le_mul_left 3 hle) X.H_three_le_G b
  exact congrArg (fun z : X.GSystem.limit => z.val r.val) he

private theorem sw340_r39_ringMap_scalar {X Y : Index R} (f : X ⟶ Y) (s : S) :
    (Index.ringMap f).hom (Y.res (algebraMap P[(Y.a.len + 1) * Y.chart.label.generators.val.card] _
      (algebraMap S P[(Y.a.len + 1) * Y.chart.label.generators.val.card] s))) =
      X.res (algebraMap P[(X.a.len + 1) * X.chart.label.generators.val.card] _
        (algebraMap S P[(X.a.len + 1) * X.chart.label.generators.val.card] s)) := by
  obtain ⟨g, _, hg⟩ := Index.ringMap_spec f
  rw [hg, Masullo.Complete.Globalisation.fractionalMap_eq_tensorMap,
    g.tensorMap_algebraMap, g.over]

end

section

private theorem sw340_r39_precision_labels (a : ℕ) {r s : ℕ+} (h : r ≤ s) :
    Index.Hom.labels (Index.chartMap R (precisionHom ℓ h) ⦋a⦌) = id := by
  funext t
  let V := ℓ.generators
  let i := (finProdFinEquiv.symm t).2
  have hi : labelMap (R.map (𝟙 ℓ.chart)) V V
      (𝟙 ℓ : ℓ ⟶ ℓ).labels i = i := by
    have hx : (⟨(R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm i).val,
        (𝟙 ℓ : ℓ ⟶ ℓ).labels _ (V.val.equivFin.symm i).2⟩ : V.val) =
        V.val.equivFin.symm i := by
      apply Subtype.ext
      change (R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm i).val = _
      rw [R.map_id]
      rfl
    exact (congrArg V.val.equivFin hx).trans (V.val.equivFin.apply_symm_apply i)
  change finProdFinEquiv ((finProdFinEquiv.symm t).1, _) = t
  have hp : ((finProdFinEquiv.symm t).1,
      labelMap (R.map (𝟙 ℓ.chart)) V V (𝟙 ℓ : ℓ ⟶ ℓ).labels i) =
      finProdFinEquiv.symm t := Prod.ext rfl hi
  exact (congrArg finProdFinEquiv hp).trans (finProdFinEquiv.apply_symm_apply t)

private theorem sw340_r39_fractionalMap_id {e : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation e T) (g : PresentationMap U.toAmbient U.J U.toAmbient U.J)
    (hg : g.toRingHom = RingHom.id _) (x : U.toAmbient.Bf U.J) :
    ToricPresentation.fractionalMap g x = x := by
  have he : g.adamsMap = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (adamsDenoms P[e])
    apply RingHom.ext
    intro y
    simp only [RingHom.comp_apply, g.adamsMap_algebraMap, hg, RingHom.id_apply]
  apply U.toAmbient.multiplication_injective U.J
  rw [Masullo.Complete.Globalisation.fractionalMap_eq_tensorMap, g.multiplication_natural, he]
  rfl

private theorem sw340_r39_precision_res (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (x : BV (labelPresentation ℓ) a) :
    ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom
      (Index.res (⟨⟨ℓ, s⟩, ⦋a⦌⟩ : Index R) x) =
      Index.res (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) x := by
  let X : Index R := ⟨⟨ℓ, r⟩, ⦋a⦌⟩
  let Y : Index R := ⟨⟨ℓ, s⟩, ⦋a⦌⟩
  let f : X ⟶ Y := Index.chartMap R (precisionHom ℓ h) ⦋a⦌
  obtain ⟨g, hg, hx⟩ := Index.ringMap_spec f
  have hid : g.toRingHom = RingHom.id _ := by
    rw [hg, sw340_r39_precision_labels ℓ a h, MvPolynomial.rename_id]
    rfl
  exact (hx x).trans (congrArg X.res (sw340_r39_fractionalMap_id X.presentation g hid x))

private theorem sw340_r39_tm_dvd_factorial (r m : ℕ) (hm : 1 < m) :
    tm m * d r ∣ d (r + m) := by
  let k := m * (r / m + 1)
  have hdiv := Nat.mod_add_div r m
  have hmod := Nat.mod_lt r (by omega : 0 < m)
  have hk : r < k ∧ k ≤ r + m := by
    dsimp only [k]
    rw [Nat.mul_add, mul_one]
    omega
  have hd : tm m ∣ qInt k := by
    rw [tm, qInt_eq_sum]
    exact Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ (dvd_mul_right m (r / m + 1)) hm.ne'
  rw [d_eq_prod (r + m), ← Finset.prod_range_mul_prod_Ico (fun i => qInt (i + 1))
    (Nat.le_add_right r m), ← d_eq_prod, mul_comm (tm m)]
  apply mul_dvd_mul_left
  have hi : k - 1 ∈ Finset.Ico r (r + m) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  exact hd.trans (by
    have h := Finset.dvd_prod_of_mem (fun i => qInt (i + 1)) hi
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h)

private theorem sw340_r39_fractional_F_antitone {e : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation e T) : Antitone U.fractional.F := by
  let poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P[e]) := ⟨e, ⟨AlgEquiv.refl⟩⟩
  let X := OrderRing.localD U.toPresentation poly
  let j := (toCompletion (U.toAmbient.Bf U.J)).toRingHom
  have hF (n : ℕ) : U.fractional.F n = (X.F n).comap j := by
    cases n with
    | zero => exact Ideal.comap_top.symm
    | succ n => rfl
  intro i k hik
  rw [hF, hF]
  apply Ideal.comap_mono
  change (OrderRing.localD U.toPresentation poly).F k ≤
    (OrderRing.localD U.toPresentation poly).F i
  rw [local_rationalOrder, local_rationalOrder]
  exact Ideal.comap_mono (Ideal.pow_le_pow_right hik)

open scoped Pointwise in
private theorem sw340_r39_tm_cancel_fractional {e : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation e T) (r m : ℕ) (hr : 0 < r) (hm : 1 < m)
    (x : U.toAmbient.Bf U.J)
    (hx : algebraMap P[e] (U.toAmbient.Bf U.J) (algebraMap S P[e] (tm m)) * x ∈
      U.fractional.G (r + m)) : x ∈ U.fractional.G r := by
  let B := U.toAmbient.Bf U.J
  let b : S →+* B := (algebraMap P[e] B).comp (algebraMap S P[e])
  have hG (n : ℕ) (hn : 0 < n) : U.fractional.G n = b (d n) • U.fractional.F n := by
    cases n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ n => rfl
  rw [hG _ (by omega), Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y, hy, he⟩ := hx
  obtain ⟨c, hc⟩ := sw340_r39_tm_dvd_factorial r m hm
  have he' : b (tm m) * (b (d r) * (b c * y)) = b (tm m) * x := by
    change b (d (r + m)) * y = b (tm m) * x at he
    simpa only [hc, map_mul, mul_assoc] using he
  let g := U.toAmbient.multiplication U.J
  have hg : IsUnit (g (b (tm m))) := by
    let t : adamsDenoms P[e] := ⟨_, cyclotomic_mem_adamsDenoms P[e] hm⟩
    exact (g.commutes (algebraMap S P[e] (tm m))).symm ▸ IsLocalization.map_units _ t
  have hx' : b (d r) * (b c * y) = x := by
    apply U.toAmbient.multiplication_injective U.J
    apply hg.mul_left_cancel
    simpa only [map_mul] using congrArg g he'
  rw [hG r hr, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨b c * y, Ideal.mul_mem_left _ _ (sw340_r39_fractional_F_antitone U
    (Nat.le_add_right r m) hy), hx'⟩

private theorem sw340_r39_precision_cancel (a : ℕ) {r s : ℕ+} (hrs : r ≤ s)
    (m : ℕ) (hm : 1 < m) (hs : s.val = r.val + m)
    (x : (cosimp R (⟨ℓ, s⟩ : Chart R)).obj ⦋a⦌)
    (hx : (show (cosimp R (⟨ℓ, s⟩ : Chart R)).obj ⦋a⦌ from
      Index.res (⟨⟨ℓ, s⟩, ⦋a⦌⟩ : Index R) (scalarB (labelPresentation ℓ) a (tm m))) * x = 0) :
    ((cosimpMap R (precisionHom ℓ hrs)).app ⦋a⦌).hom x = 0 := by
  let U := labelPresentation ℓ
  let X : Index R := ⟨⟨ℓ, s⟩, ⦋a⦌⟩
  let Y : Index R := ⟨⟨ℓ, r⟩, ⦋a⦌⟩
  obtain ⟨b, hb⟩ := X.res_surjective x
  let t : X.presentation.toAmbient.Bf X.presentation.J := scalarB U a (tm m)
  have hcb : X.res (t * b) = 0 :=
    ((Ideal.Quotient.mk (X.presentation.fractional.G s.val)).map_mul t b).trans
      ((congrArg (fun y : X.ring => X.res t * y) hb).trans hx)
  have hmem : t * b ∈ X.presentation.fractional.G s.val :=
    Ideal.Quotient.eq_zero_iff_mem.mp hcb
  have hmemb : t * b ∈ (U.blocks a).fractional.G s.val := hmem
  rw [hs] at hmemb
  have hbzero : Y.res b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (sw340_r39_tm_cancel_fractional (U.blocks a) r.val m r.pos hm b hmemb)
  exact (congrArg ((cosimpMap R (precisionHom ℓ hrs)).app ⦋a⦌).hom hb.symm).trans
    ((sw340_r39_precision_res ℓ a hrs b).trans hbzero)

private theorem sw340_r39_projective_transition {A B P Q : Type*} [CommRing A] [CommRing B]
    [AddCommGroup P] [AddCommGroup Q] [Module A P] [Module B Q] (hP : Module.Projective A P)
    (f : A →+* B) (g : P →+ Q) (hg : ∀ a x, g (a • x) = f a • g x)
    (c : A) (hc : ∀ a, c * a = 0 → f a = 0) (x y : P)
    (h : c • x = c • y) : g x = g y := by
  classical
  apply sub_eq_zero.mp
  rw [← map_sub]
  let z := x - y
  have hz : c • z = 0 := by rw [smul_sub, h, sub_self]
  obtain ⟨i, hi⟩ := (Module.projective_def.mp hP)
  have hzi : c • i z = 0 := by rw [← map_smul, hz, map_zero]
  change g z = 0
  rw [← hi z, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [hg, hc _ (congrArg (fun w : P →₀ A => w p) hzi), zero_smul]

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. "Division on the image of multiplication by `t_m` is
continuous" on `M`: `x` modulo `r` is determined by `t_m x` modulo some `s`. -/
theorem tm_division_continuous_Mlim (hM : TowerAt M ℓ) (m : ℕ) (hm : 1 < m) (r : ℕ+) :
    ∃ s : ℕ+, ∀ x x' : Mlim M ℓ,
      (coeffScalar ℓ (tm m) • x).1 s = (coeffScalar ℓ (tm m) • x').1 s → x.1 r = x'.1 r := by
  let s : ℕ+ := ⟨r.val + m, by have := r.pos; omega⟩
  have hrs : r ≤ s := Nat.le_add_right r.val m
  refine ⟨s, fun x y h => ?_⟩
  let f := ((chartRings0 R).map (precisionHom ℓ hrs).op).hom
  let g := (M.map (precisionHom ℓ hrs).op).hom.toAddMonoidHom
  let c := coeffProj ℓ s (coeffScalar ℓ (tm m))
  have hg (a : (chartRings0 R).obj (Opposite.op ⟨ℓ, s⟩)) (v : systemModule M ℓ s) :
      g (a • v) = f a • g v := by
    exact (M.map (precisionHom ℓ hrs).op).hom.map_smul a v
  have hc (a : (chartRings0 R).obj (Opposite.op ⟨ℓ, s⟩)) (ha : c * a = 0) : f a = 0 := by
    let A := (chartRings0 R).obj (Opposite.op ⟨ℓ, s⟩)
    have he := (congrArg (fun t : A => t * a) (sw340_r39_coeffProj_scalar ℓ s (tm m)).symm).trans ha
    exact sw340_r39_precision_cancel ℓ 0 hrs m hm rfl a he
  have hxy := sw340_r39_projective_transition (hM.fp s).2 f g hg c hc (x.1 s) (y.1 s) h
  exact (x.2 hrs).trans (hxy.trans (y.2 hrs).symm)

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. For `m > 1`, `t_m` acts injectively on `M`. -/
theorem tm_injective_Mlim (hM : TowerAt M ℓ) (m : ℕ) (hm : 1 < m) :
    Function.Injective fun x : Mlim M ℓ => coeffScalar ℓ (tm m) • x := by
  intro x y h
  apply Subtype.ext
  funext r
  obtain ⟨s, hs⟩ := tm_division_continuous_Mlim ℓ hM m hm r
  exact hs x y (congrArg (fun z : Mlim M ℓ => z.1 s) h)

section

private def sw340_r39_powTransAdd (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s) :
    powModule M ℓ a s →+ powModule M ℓ a r := by
  let f := ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom
  exact (((pullSwap (cosimpMap R (precisionHom ℓ h)) (M' := systemModule M ℓ s)
    (0 : Fin (a + 1)) ≪≫ pullMapIso (B := cosimp R (⟨ℓ, r⟩ : Chart R))
      (0 : Fin (a + 1)) (@asIso _ _ _ _ _ (hM.bc h))).hom).hom.toAddMonoidHom).comp
    (((ModuleCat.extendRestrictScalarsAdj f).unit.app (powModule M ℓ a s)).hom.toAddMonoidHom)

private theorem sw340_r39_powTrans_smul (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (b : (cosimp R (⟨ℓ, s⟩ : Chart R)).obj ⦋a⦌) (v : powModule M ℓ a s) :
    powTrans ℓ hM a h (b • v) =
      (((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom b) • powTrans ℓ hM a h v := by
  let f := ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom
  let u := ((ModuleCat.extendRestrictScalarsAdj f).unit.app (powModule M ℓ a s)).hom
  let g := ((pullSwap (cosimpMap R (precisionHom ℓ h)) (M' := systemModule M ℓ s)
    (0 : Fin (a + 1)) ≪≫ pullMapIso (B := cosimp R (⟨ℓ, r⟩ : Chart R))
      (0 : Fin (a + 1)) (@asIso _ _ _ _ _ (hM.bc h))).hom).hom
  exact (congrArg g (u.map_smul b v)).trans (g.map_smul (f b) (u v))

open scoped TensorProduct in
private theorem sw340_r39_extend_projective {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (P : ModuleCat.{0} A) (hP : Module.Projective A P) :
    Module.Projective B ((ModuleCat.extendScalars f).obj P) := by
  let : Algebra A B := f.toAlgebra
  exact (inferInstance : Module.Projective B (B ⊗[A] P))

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. The same on `M^{(a)}`. -/
theorem tm_division_continuous_pow (hM : TowerAt M ℓ) (a : ℕ) (m : ℕ)
    (hm : 1 < m) (r : ℕ+) :
    ∃ s : ℕ+, ∀ y z : ∀ r : ℕ+, powModule M ℓ a r, powCompat ℓ hM a y → powCompat ℓ hM a z →
      powScalar ℓ a s (tm m) (y s) = powScalar ℓ a s (tm m) (z s) → y r = z r := by
  let s : ℕ+ := ⟨r.val + m, by have := r.pos; omega⟩
  have hrs : r ≤ s := Nat.le_add_right r.val m
  refine ⟨s, fun y z hy hz h => ?_⟩
  let B := cosimp R (⟨ℓ, s⟩ : Chart R)
  let f := ((cosimpMap R (precisionHom ℓ hrs)).app ⦋a⦌).hom
  let g := sw340_r39_powTransAdd ℓ hM a hrs
  let c : B.obj ⦋a⦌ :=
    Index.res (⟨⟨ℓ, s⟩, ⦋a⦌⟩ : Index R) (scalarB (labelPresentation ℓ) a (tm m))
  have hp : Module.Projective (B.obj ⦋a⦌) (powModule M ℓ a s) :=
    sw340_r39_extend_projective (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom
      (systemModule M ℓ s) (hM.fp s).2
  have he := sw340_r39_projective_transition hp f g (sw340_r39_powTrans_smul ℓ hM a hrs) c
    (fun x hx => sw340_r39_precision_cancel ℓ a hrs m hm rfl x hx) (y s) (z s) h
  exact (hy hrs).trans (he.trans (hz hrs).symm)

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. For `m > 1`, `t_m` acts injectively on `M^{(a)}`. -/
theorem tm_injective_pow (hM : TowerAt M ℓ) (a : ℕ) (m : ℕ) (hm : 1 < m)
    (y z : ∀ r : ℕ+, powModule M ℓ a r) (hy : powCompat ℓ hM a y) (hz : powCompat ℓ hM a z)
    (h : ∀ r, powScalar ℓ a r (tm m) (y r) = powScalar ℓ a r (tm m) (z r)) : y = z := by
  funext r
  obtain ⟨s, hs⟩ := tm_division_continuous_pow ℓ hM a m hm r
  exact hs y z hy hz (h s)

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. Non-vacuity: the zero family of coefficients
satisfies the condition (that its series is zero is `seriesAt_zero`). -/
theorem seriesCondition_zero : SeriesCondition ℓ (fun _ : Exps ℓ.generators.val.card =>
    (0 : Mlim M ℓ)) := by
  intro r
  exact ⟨0, fun ν _ => ⟨0, by rw [smul_zero]; rfl⟩⟩

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. Non-vacuity: the series of the zero family of
coefficients is zero at every level, so the zero family is an expansion of the zero section. -/
theorem seriesAt_zero (r : ℕ+) : seriesAt ℓ (fun _ : Exps ℓ.generators.val.card =>
    (0 : Mlim M ℓ)) r = 0 := by
  have h : ∀ ν : Exps ℓ.generators.val.card, newtonTerm ℓ ν r (((0 : Mlim M ℓ)).1 r) = 0 :=
    fun ν => by
      unfold newtonTerm
      have hz : powUnit M ℓ 1 r (((0 : Mlim M ℓ)).1 r) = 0 := by
        unfold powUnit
        exact map_zero _
      exact smul_eq_zero_of_right _ hz
  exact (finsum_congr h).trans finsum_zero

section

private theorem sw340_r39_bounded_degree {n : ℕ} (N : ℕ) :
    Set.Finite {ν : Exps n | ν.deg < N} := by
  classical
  let e : Exps n → (Fin n → ℕ) := fun ν i => ν i
  have hinj : Function.Injective e := fun _ _ h => Finsupp.ext (congrFun h)
  apply ((Set.toFinite (Set.range (fun f : Fin n → Fin N => fun i => (f i).val))).preimage
    hinj.injOn).subset
  intro ν hν
  refine ⟨fun i => ⟨ν i, (Finset.single_le_sum (f := fun i => ν i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans_lt hν⟩, rfl⟩

private theorem sw340_r39_last_newton_mem_F {e : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation e T) (a : ℕ) (c : Fin (a + 1)) (ν : Exps e) (r : ℕ) (hν : r ≤ ν.deg) :
    newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν ∈ (U.blocks (a + 1)).fractional.F r := by
  classical
  let N := newtonAt U (a + 1) c.castSucc (Fin.last (a + 1))
  let f := Finsupp.single ν (1 : BV U a)
  have he : (f.sum fun μ b => initMap U a b * N μ) = N ν := by
    exact (Finsupp.sum_single_index (by rw [map_zero, zero_mul])).trans (by rw [map_one, one_mul])
  have hf : ∀ μ, f μ ∈ (U.blocks a).fractional.F (r - μ.deg) := by
    intro μ
    by_cases h : μ = ν
    · subst μ
      rw [Nat.sub_eq_zero_of_le hν, OrderRing.F]
      trivial
    · have hz : f μ = 0 := Finsupp.single_eq_of_ne h
      exact hz.symm ▸ Ideal.zero_mem _
  let V := U.blocks (a + 1)
  exact (congrArg (fun b : V.toAmbient.Bf V.J => b ∈ V.fractional.F r) he).mp
    ((newton_filtration_last U a c r f).mpr hf)

open scoped Pointwise in
private theorem sw340_r39_d_mul_mem_G {e : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation e T) (r : ℕ+) (b : U.toAmbient.Bf U.J)
    (hb : b ∈ U.fractional.F r.val) :
    b * algebraMap P[e] (U.toAmbient.Bf U.J) (algebraMap S P[e] (d r.val)) ∈ U.fractional.G r.val := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero r.ne_zero
  have hG : U.fractional.G r.val =
      algebraMap P[e] (U.toAmbient.Bf U.J) (algebraMap S P[e] (d r.val)) • U.fractional.F r.val := by
    rw [hk]
    rfl
  rw [hG, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨b, hb, mul_comm _ _⟩

private theorem sw340_r39_last_newton_d_zero (a : ℕ) (c : Fin (a + 1))
    (ν : Exps ℓ.generators.val.card) (r : ℕ+) (hν : r.val ≤ ν.deg) :
    (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a + 1⦌ from Index.res
      (⟨⟨ℓ, r⟩, ⦋a + 1⦌⟩ : Index R) (newtonAt (labelPresentation ℓ) (a + 1) c.castSucc
        (Fin.last (a + 1)) ν)) *
    (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a + 1⦌ from Index.res
      (⟨⟨ℓ, r⟩, ⦋a + 1⦌⟩ : Index R) (scalarB (labelPresentation ℓ) (a + 1) (dScalar r.val))) = 0 := by
  let X : Index R := ⟨⟨ℓ, r⟩, ⦋a + 1⦌⟩
  let A := X.presentation.toAmbient.Bf X.presentation.J
  let q := Ideal.Quotient.mk (X.presentation.fractional.G r.val)
  let n : A := newtonAt (labelPresentation ℓ) (a + 1) c.castSucc (Fin.last (a + 1)) ν
  let s : A := scalarB (labelPresentation ℓ) (a + 1) (dScalar r.val)
  have hn := sw340_r39_last_newton_mem_F (labelPresentation ℓ) a c ν r.val hν
  have hd : n * s ∈ X.presentation.fractional.G r.val :=
    sw340_r39_d_mul_mem_G X.presentation r n hn
  exact (q.map_mul n s).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hd)

private theorem sw340_r39_powUnit_smul (a : ℕ) (r : ℕ+) (s : S) (v : systemModule M ℓ r) :
    powUnit M ℓ a r (coeffProj ℓ r (coeffScalar ℓ s) • v) =
      powScalar ℓ a r s (powUnit M ℓ a r v) := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let f := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom
  let u := ((ModuleCat.extendRestrictScalarsAdj f).unit.app (systemModule M ℓ r)).hom
  let t : B.obj ⦋0⦌ := coeffProj ℓ r (coeffScalar ℓ s)
  have hf := sw340_r39_ringMap_scalar
    (Index.degMap R (⟨ℓ, r⟩ : Chart R) (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)) s
  have he : f t = Index.res (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) (scalarB (labelPresentation ℓ) a s) :=
    (congrArg f (sw340_r39_coeffProj_scalar ℓ r s)).trans hf
  exact (u.map_smul t v).trans (congrArg (fun z : B.obj ⦋a⦌ => z • powUnit M ℓ a r v) he)

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. A family of coefficients satisfying the condition of
the lemma has, at every level `r`, only finitely many nonzero terms `N_ν(X, Y) v_ν`: the guard
under which the `finsum` defining `seriesAt` is the printed sum. -/
theorem seriesAt_finite (v : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hv : SeriesCondition ℓ v) (r : ℕ+) :
    (Function.support (fun ν => newtonTerm ℓ ν r ((v ν).1 r))).Finite := by
  obtain ⟨N, hN⟩ := (SeriesCondition_def ℓ v).mp hv r
  apply (sw340_r39_bounded_degree (n := ℓ.generators.val.card) (max N r.val)).subset
  intro ν hν
  by_contra hdeg
  have hd : max N r.val ≤ ν.deg := Nat.le_of_not_gt hdeg
  obtain ⟨y, hy⟩ := hN ν ((le_max_left _ _).trans hd)
  apply hν
  change newtonTerm ℓ ν r ((v ν).1 r) = 0
  rw [hy]
  unfold newtonTerm
  rw [sw340_r39_powUnit_smul]
  unfold powScalar
  rw [smul_smul]
  have hz := sw340_r39_last_newton_d_zero ℓ 0 0 ν r ((le_max_right _ _).trans hd)
  exact (congrArg (fun t : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌ =>
    t • powUnit M ℓ 1 r y) hz).trans (zero_smul _ _)

section

private def sw340_r39_tensor_unit {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) {P : ModuleCat.{0} A} (v : P) : (ModuleCat.extendScalars f).obj P :=
  ((ModuleCat.extendRestrictScalarsAdj f).unit.app P).hom v

private theorem sw340_r39_pullComp_unit {A B D : CommRingCat.{0}}
    (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (P : ModuleCat.{0} A) (v : P) :
    (pullComp f g k h P).hom.hom (sw340_r39_tensor_unit g.hom (sw340_r39_tensor_unit f.hom v)) =
      sw340_r39_tensor_unit k.hom v := by
  subst k
  let e := (ModuleCat.extendScalarsComp f.hom g.hom).app P
  have he := ModuleCat.extendScalarsComp_hom_app_one_tmul f.hom g.hom P v
  exact (congrArg e.inv.hom he.symm).trans (e.hom_inv_id_apply _)

private theorem sw340_r39_cast_unit {A D : CommRingCat.{0}} (f g : A ⟶ D) (h : f = g)
    (P : ModuleCat.{0} A) (v : P) :
    (eqToIso (congrArg (fun k : A ⟶ D => (ModuleCat.extendScalars k.hom).obj P) h)).hom.hom
      (sw340_r39_tensor_unit f.hom v) = sw340_r39_tensor_unit g.hom v := by
  subst g
  rfl

private theorem sw340_r39_pullSwap_unit {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)
    {n : ℕ} (i : Fin (n + 1)) (P : ModuleCat.{0} (B'.obj ⦋0⦌)) (v : P) :
    (pullSwap α i).hom.hom (sw340_r39_tensor_unit (α.app ⦋n⦌).hom
      (sw340_r39_tensor_unit (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom v)) =
      sw340_r39_tensor_unit (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom
        (sw340_r39_tensor_unit (α.app ⦋0⦌).hom v) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  let f := B'.map θ
  let g := α.app ⦋n⦌
  let f' := α.app ⦋0⦌
  let g' := B.map θ
  let e := pullComp f g (f ≫ g) rfl P
  let e' := pullComp f' g' (f' ≫ g') rfl P
  let E := eqToIso (congrArg
    (fun k : B'.obj ⦋0⦌ ⟶ B.obj ⦋n⦌ => (ModuleCat.extendScalars k.hom).obj P)
    (α.naturality θ))
  let w := sw340_r39_tensor_unit g.hom (sw340_r39_tensor_unit f.hom v)
  let w' := sw340_r39_tensor_unit g'.hom (sw340_r39_tensor_unit f'.hom v)
  change e'.inv.hom (E.hom.hom (e.hom.hom w)) = w'
  have he : E.hom.hom (e.hom.hom w) = e'.hom.hom w' :=
    (congrArg E.hom.hom (sw340_r39_pullComp_unit f g (f ≫ g) rfl P v)).trans
      ((sw340_r39_cast_unit (f ≫ g) (f' ≫ g') (α.naturality θ) P v).trans
        (sw340_r39_pullComp_unit f' g' (f' ≫ g') rfl P v).symm)
  exact (congrArg e'.inv.hom he).trans (e'.hom_inv_id_apply w')

private theorem sw340_r39_powTrans_unit (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (v : systemModule M ℓ s) :
    powTrans ℓ hM a h (powUnit M ℓ a s v) = powUnit M ℓ a r (systemTrans M ℓ h v) := by
  let α := cosimpMap R (precisionHom ℓ h)
  let θ := SimplexCategory.const ⦋0⦌ ⦋a⦌ 0
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let P := systemModule M ℓ s
  let Q := systemModule M ℓ r
  let adj := ModuleCat.extendRestrictScalarsAdj (α.app ⦋0⦌).hom
  let bc := (adj.homEquiv P Q).symm (M.map (precisionHom ℓ h).op)
  have hbc : bc.hom (sw340_r39_tensor_unit (α.app ⦋0⦌).hom v) = systemTrans M ℓ h v :=
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply bc v).symm.trans
      (congrArg (fun k => k.hom v) ((adj.homEquiv P Q).apply_symm_apply _))
  let b := (ModuleCat.extendScalars (B.map θ).hom).map bc
  have he := congrArg b.hom (sw340_r39_pullSwap_unit α 0 P v)
  exact he.trans (congrArg (fun w : Q => powUnit M ℓ a r w) hbc)

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. Every family of coefficients subject to the condition
defines a section of `M^{(1)}`. -/
theorem seriesAt_compat (hM : TowerAt M ℓ)
    (v : Exps ℓ.generators.val.card → Mlim M ℓ) (hv : SeriesCondition ℓ v) :
    powCompat ℓ hM 1 (seriesAt ℓ v) := by
  intro r s h
  let g := sw340_r39_powTransAdd ℓ hM 1 h
  change (∑ᶠ ν, newtonTerm ℓ ν r ((v ν).1 r)) = g (∑ᶠ ν, newtonTerm ℓ ν s ((v ν).1 s))
  rw [map_finsum g (seriesAt_finite ℓ v hv s)]
  apply finsum_congr
  intro ν
  unfold newtonTerm
  refine Eq.trans ?_ (sw340_r39_powTrans_smul ℓ hM 1 h _ _).symm
  exact congrArg₂ (fun (b : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌)
      (w : powModule M ℓ 1 r) => b • w)
    (sw340_r39_precision_res ℓ 1 h (newtonB (labelPresentation ℓ) ν)).symm
    ((congrArg (powUnit M ℓ 1 r) ((v ν).2 h)).trans
      (sw340_r39_powTrans_unit ℓ hM 1 h ((v ν).1 s)).symm)

section

private def sw340_r39_powScalarMap (a : ℕ) (r : ℕ+) :
    S →+* (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ :=
  (Ideal.Quotient.mk (((labelPresentation ℓ).blocks a).fractional.G r.val)).comp
    (scalarB (labelPresentation ℓ) a)

private theorem sw340_r39_powScalar_mul (a : ℕ) (r : ℕ+) (s t : S) (v : powModule M ℓ a r) :
    powScalar ℓ a r (s * t) v = powScalar ℓ a r s (powScalar ℓ a r t v) :=
  (congrArg (fun z : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ => z • v)
    ((sw340_r39_powScalarMap ℓ a r).map_mul s t)).trans (mul_smul _ _ _)

private theorem sw340_r39_powCompat_scalar (hM : TowerAt M ℓ) (a : ℕ) (s : S)
    (y : ∀ r, powModule M ℓ a r) (hy : powCompat ℓ hM a y) :
    powCompat ℓ hM a (fun r => powScalar ℓ a r s (y r)) := by
  intro r r' h
  unfold powScalar
  rw [sw340_r39_powTrans_smul, sw340_r39_precision_res]
  exact congrArg ((sw340_r39_powScalarMap ℓ a r s) • ·) (hy h)

private theorem sw340_r39_b_division (hM : TowerAt M ℓ) (a : ℕ)
    (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ y z : ∀ r, powModule M ℓ a r, powCompat ℓ hM a y → powCompat ℓ hM a z →
      powScalar ℓ a s ν.b (y s) = powScalar ℓ a s ν.b (z s) → y r = z r := by
  classical
  let good (t : S) := ∀ r : ℕ+, ∃ s : ℕ+, ∀ y z : ∀ r, powModule M ℓ a r,
    powCompat ℓ hM a y → powCompat ℓ hM a z →
      powScalar ℓ a s t (y s) = powScalar ℓ a s t (z s) → y r = z r
  have h1 : good 1 := by
    intro r
    refine ⟨r, fun y z _ _ h => ?_⟩
    change sw340_r39_powScalarMap ℓ a r 1 • y r = sw340_r39_powScalarMap ℓ a r 1 • z r at h
    simpa only [map_one, one_smul] using h
  have hmul (t u : S) (ht : good t) (hu : good u) : good (t * u) := by
    intro r
    obtain ⟨s, hs⟩ := hu r
    obtain ⟨s', hs'⟩ := ht s
    refine ⟨s', fun y z hy hz h => hs y z hy hz ?_⟩
    rw [sw340_r39_powScalar_mul, sw340_r39_powScalar_mul] at h
    exact hs' _ _ (sw340_r39_powCompat_scalar ℓ hM a u y hy)
      (sw340_r39_powCompat_scalar ℓ hM a u z hz) h
  have hpow (t : S) (ht : good t) (j : ℕ) : good (t ^ j) := by
    induction j with
    | zero => simpa only [pow_zero] using h1
    | succ j ih => simpa only [pow_succ] using hmul _ _ ih ht
  have hb (j : ℕ) : good (bScalar j) := by
    unfold bScalar
    apply Finset.prod_induction _ good hmul h1
    intro m hm
    have hm' : 1 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    exact hpow _ (tm_division_continuous_pow ℓ hM a m hm') _
  rw [Exps.b_def]
  exact (Finset.prod_induction _ good hmul h1 (fun i _ => hb (ν i))) r

end

/-! ### Higher diagonals and Jackson extraction (equations (I.2.2.2.5)–(I.2.2.2.7))

Lemma I.2.2.2.2 holds "also on adding a last position to any simplex" (p. 59). For a module
section the Jackson derivatives in the last position, followed by restriction to equal positions,
recover `b_ν v_ν`. -/

section HigherDiagonals

local notation "Uₗ" => labelPresentation ℓ
local notation "Iₗ" => Fin ℓ.generators.val.card
local notation "Nₗ" => Exps ℓ.generators.val.card

variable (M) in
/-- Paper: Complete Lemma I.2.2.2.2, p. 59. The pure element `b · (1 ⊗ v)` of
`B^a_{U,V,r} ⊗_{A_r,p_0} M_r`, for `b ∈ B^a_V` and `v ∈ M_r`. -/
@[expose] def pureB (a : ℕ) (r : ℕ+) (b : BV Uₗ a) (v : systemModule M ℓ r) : powModule M ℓ a r :=
  (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ from Index.res (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) b) •
    powUnit M ℓ a r v

theorem pureB_def (a : ℕ) (r : ℕ+) (b : BV Uₗ a) (v : systemModule M ℓ r) :
    pureB M ℓ a r b v =
      (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ from Index.res (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) b) •
        powUnit M ℓ a r v := by rfl

variable (M) in
/-- Paper: Complete Lemma I.2.2.2.2, p. 59 (the sentence "This holds also on adding a last
position to any simplex"). The additive operations on `B^a ⊗ M_r` used to differentiate in the
last position of `B^{a+1} ⊗ M_r` and to restrict to equal positions, pinned on the spanning
elements `b · (1 ⊗ v)`:

* `inc`: the inclusion of the first `a + 1` positions;
* `ev`: restriction of the last position to the position `c` (the evaluation of `N_0 = 1` at
  equal positions: every positive term has the zeroth linear factor `Y − X_c`, which vanishes);
* `diff i`: the Jackson derivative `∂_{q,Y_i}` in the `i`-th variable of the last position, from
  precision `r + 1` to precision `r` (Lemma I.1.5.1.1: it carries `G_{r+1}` into `G_r`). -/
structure LastOps (a : ℕ) (c : Fin (a + 1)) where
  inc : ∀ r, powModule M ℓ a r →+ powModule M ℓ (a + 1) r
  ev : ∀ r, powModule M ℓ (a + 1) r →+ powModule M ℓ a r
  diff : ∀ i : Iₗ, ∀ r : ℕ+, powModule M ℓ (a + 1) (r + 1) →+ powModule M ℓ (a + 1) r
  inc_spec : ∀ r b v, inc r (pureB M ℓ a r b v) = pureB M ℓ (a + 1) r (initMap Uₗ a b) v
  ev_spec : ∀ r (ν : Nₗ) b v,
    ev r (pureB M ℓ (a + 1) r (initMap Uₗ a b *
      newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) ν) v) =
      if ν.deg = 0 then pureB M ℓ a r b v else 0
  diff_spec : ∀ i r b v, diff i r (pureB M ℓ (a + 1) (r + 1) b v) =
    pureB M ℓ (a + 1) r (fractionPartial ((Uₗ).blocks (a + 1))
      (finProdFinEquiv (Fin.last (a + 1), i)) b)
      (systemTrans M ℓ (show r ≤ r + 1 from Nat.le_succ r.val) v)

variable {ℓ} {a : ℕ} {c : Fin (a + 1)}

/-- Paper: Complete equation (I.2.2.2.6), p. 59. The value `∂_{q,Y}^ν y |_{Y = X_c}` at level `r`:
`ν` Jackson differentiations in the last position (each lowering the precision by one) followed
by restriction to equal positions. -/
@[expose] def lastJet (L : LastOps M ℓ a c) (ν : Nₗ)
    (y : ∀ r, powModule M ℓ (a + 1) r) (r : ℕ+) : powModule M ℓ a r :=
  let d : Iₗ → Function.End (∀ s, powModule M ℓ (a + 1) s) :=
    fun i z s => L.diff i s (z (s + 1))
  L.ev r (((List.ofFn fun i => d i ^ ν i).prod y) r)

open scoped Classical in
/-- Paper: Complete equation (I.2.2.2.5), p. 59. The term `N_ν(X_c, X_{a+1}) · v` of the
expansion on the diagonal with a last position `a + 1`, for `v ∈ B^a ⊗ M_r`. -/
@[expose] def lastTerm (L : LastOps M ℓ a c) (r : ℕ+) (ν : Nₗ) (v : powModule M ℓ a r) :
    powModule M ℓ (a + 1) r :=
  (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a + 1⦌ from Index.res (⟨⟨ℓ, r⟩, ⦋a + 1⦌⟩ : Index R)
    (newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) ν)) • L.inc r v

section

private def ser356_res (ℓ : Label R) (a : ℕ) (r : ℕ+) :
    BV (labelPresentation ℓ) a →+* (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ :=
  Ideal.Quotient.mk (((labelPresentation ℓ).blocks a).fractional.G r.val)

private theorem ser356_init_scalar {e : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation e T) (a : ℕ) (s : S) :
    initMap U a (scalarB U a s) = scalarB U (a + 1) s := by
  let g := (exists_initMap U a).choose
  have he := g.tensorMap_algebraMap (algebraMap S P[(a + 1) * e] s)
  rw [g.over, ← Masullo.Complete.Globalisation.fractionalMap_eq_tensorMap] at he
  exact he

end

section

open Masullo.Complete.Globalisation
open scoped TensorProduct

-- Lift an additive map on the first factor and a semilinear map on the second.
private theorem ser356_tensor_lift {A B D E : Type} [CommRing A] [CommRing B]
    [CommRing D] [CommRing E] (f : A →+* B) (g : D →+* E)
    (V : ModuleCat.{0} A) (W : ModuleCat.{0} D)
    (p : A →+* D) (u : B →+ E) (t : V →+ W)
    (hu : ∀ x b, u (f x * b) = g (p x) * u b)
    (ht : ∀ x v, t (x • v) = p x • t v) :
    ∃ F : (ModuleCat.extendScalars f).obj V →+ (ModuleCat.extendScalars g).obj W,
      ∀ (b : B) (v : V), F (b • sw340_r39_tensor_unit f v) =
        u b • sw340_r39_tensor_unit g (t v) := by
  let : Algebra A B := f.toAlgebra
  let : Algebra D E := g.toAlgebra
  let k : B →+ V →+ (E ⊗[D] W) := {
    toFun b := {
      toFun v := u b ⊗ₜ[D] t v
      map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
      map_add' := by intros; rw [map_add, TensorProduct.tmul_add] }
    map_zero' := by ext v; exact (congrArg (· ⊗ₜ[D] t v) u.map_zero).trans (TensorProduct.zero_tmul _ _)
    map_add' := by
      intro x y
      apply AddMonoidHom.ext
      intro v
      exact (congrArg (· ⊗ₜ[D] t v) (u.map_add x y)).trans (TensorProduct.add_tmul _ _ _) }
  have hk (x : A) (b : B) (v : V) : k (x • b) v = k b (x • v) := by
    change u (f x * b) ⊗ₜ[D] t v = u b ⊗ₜ[D] t (x • v)
    rw [hu, ht]
    exact TensorProduct.smul_tmul (p x) (u b) (t v)
  refine ⟨TensorProduct.liftAddHom k hk, fun b v => ?_⟩
  have H {R T : Type} [CommRing R] [CommRing T] [Algebra R T] {X : ModuleCat.{0} R}
      (z : T) (w : X) : z • ((1 : T) ⊗ₜ[R] w) = z ⊗ₜ[R] w := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (congrArg (TensorProduct.liftAddHom k hk) (H (R := A) b v)).trans
    (H (R := D) (u b) (t v)).symm

private theorem ser356_map_ext {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] {U : ToricPresentation n T} {V : ToricPresentation m T'}
    {g g' : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private def ser356_first (ℓ : Label R) (a : ℕ) (r : ℕ+) :
    ((chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)) →+* (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ :=
  ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom

private theorem ser356_first_res (a : ℕ) (r : ℕ+) (x : BV Uₗ 0) :
    ser356_first ℓ a r (ser356_res ℓ 0 r x) = ser356_res ℓ a r (posMap Uₗ a 0 x) := by
  let f := Index.degMap R (⟨ℓ, r⟩ : Chart R) (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)
  obtain ⟨g, hg, hx⟩ := Index.ringMap_spec f
  have hl : Index.Hom.labels f = posLabels (e := ℓ.generators.val.card) a 0 := by
    funext i
    let V := ℓ.generators
    let j := (finProdFinEquiv.symm i).2
    have he : (⟨(R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm j).val,
        (𝟙 ℓ : ℓ ⟶ ℓ).labels _ (V.val.equivFin.symm j).2⟩ : V.val) =
        V.val.equivFin.symm j := by
      apply Subtype.ext
      change (R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm j).val = _
      rw [R.map_id]
      rfl
    exact congrArg finProdFinEquiv (Prod.ext rfl
      ((congrArg V.val.equivFin he).trans (V.val.equivFin.apply_symm_apply j)))
  have he : g = (exists_posMap Uₗ a 0).choose :=
    ser356_map_ext (hg.trans ((congrArg (fun l => (MvPolynomial.rename l (R := S)).toRingHom)
      hl).trans (exists_posMap Uₗ a 0).choose_spec.symm))
  subst g
  exact hx x

private theorem ser356_push {r s : ℕ+} {j : ℕ}
    (F : BV Uₗ a →+ BV Uₗ j)
    (hF : ∀ x b, F (posMap Uₗ a 0 x * b) = posMap Uₗ j 0 x * F b)
    (hG : ∀ b, b ∈ ((Uₗ).blocks a).fractional.G s.val →
      F b ∈ ((Uₗ).blocks j).fractional.G r.val)
    (p : ((chartRings0 R).obj (Opposite.op ⟨ℓ, s⟩)) →+*
      ((chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)))
    (hp : ∀ x, p (ser356_res ℓ 0 s x) = ser356_res ℓ 0 r x)
    (t : systemModule M ℓ s →+ systemModule M ℓ r)
    (ht : ∀ x v, t (x • v) = p x • t v) :
    ∃ T : powModule M ℓ a s →+ powModule M ℓ j r,
      ∀ b v, T (pureB M ℓ a s b v) = pureB M ℓ j r (F b) (t v) := by
  let q := (ser356_res ℓ a s).toAddMonoidHom
  let k := (ser356_res ℓ j r).toAddMonoidHom.comp F
  have hk : q.ker ≤ k.ker := fun b hb =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hG b (Ideal.Quotient.eq_zero_iff_mem.mp hb))
  have hs : Function.Surjective q := Index.res_surjective (⟨⟨ℓ, s⟩, ⦋a⦌⟩ : Index R)
  obtain ⟨l, hl⟩ := hs.hasRightInverse
  let u := q.liftOfRightInverseAux l hl k hk
  have hu (b) : u (ser356_res ℓ a s b) = ser356_res ℓ j r (F b) :=
    q.liftOfRightInverseAux_comp_apply l hl k hk b
  have hm (x b) : u (ser356_first ℓ a s x * b) = ser356_first ℓ j r (p x) * u b := by
    have hs0 : Function.Surjective (ser356_res ℓ 0 s) :=
      Index.res_surjective (⟨⟨ℓ, s⟩, ⦋0⦌⟩ : Index R)
    obtain ⟨z, hz⟩ := hs0 x
    obtain ⟨y, hy⟩ := hs b
    subst x b
    change u (ser356_first ℓ a s (ser356_res ℓ 0 s z) * ser356_res ℓ a s y) =
      ser356_first ℓ j r (p (ser356_res ℓ 0 s z)) * u (ser356_res ℓ a s y)
    erw [hp z, ser356_first_res a s z, ser356_first_res j r z]
    rw [← map_mul, hu, hF, map_mul, hu]
  obtain ⟨T, hT⟩ := ser356_tensor_lift (ser356_first ℓ a s) (ser356_first ℓ j r)
    (systemModule M ℓ s) (systemModule M ℓ r) p u t hm ht
  refine ⟨T, fun b v => ?_⟩
  have hh := hT (ser356_res ℓ a s b) v
  rw [hu] at hh
  exact hh

private theorem ser356_reduce {r s : ℕ+} {j : ℕ} (h : r ≤ s)
    (F : BV Uₗ a →+ BV Uₗ j)
    (hF : ∀ x b, F (posMap Uₗ a 0 x * b) = posMap Uₗ j 0 x * F b)
    (hG : ∀ b, b ∈ ((Uₗ).blocks a).fractional.G s.val →
      F b ∈ ((Uₗ).blocks j).fractional.G r.val) :
    ∃ T : powModule M ℓ a s →+ powModule M ℓ j r,
      ∀ b v, T (pureB M ℓ a s b v) = pureB M ℓ j r (F b) (systemTrans M ℓ h v) :=
  ser356_push F hF hG ((chartRings0 R).map (precisionHom ℓ h).op).hom
    (sw340_r39_precision_res ℓ 0 h) (M.map (precisionHom ℓ h).op).hom.toAddMonoidHom
    (M.map_smul (precisionHom ℓ h).op)

variable {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T)

private theorem ser356_regular {n : ℕ} (V : ToricPresentation n T)
    (z : P[n]) (hz : z ∈ adamsDenoms P[n]) :
    IsLeftRegular (algebraMap P[n] (V.toAmbient.Bf V.J) z) := by
  have hu := IsLocalization.map_units (Localization (adamsDenoms P[n])) (⟨z, hz⟩ : adamsDenoms P[n])
  intro x y hxy
  apply V.toAmbient.multiplication_injective V.J
  have he := congrArg (V.toAmbient.multiplication V.J) hxy
  simp only [map_mul, AlgHom.commutes] at he
  exact hu.mul_right_inj.mp he

private theorem ser356_coeff {n m : ℕ} {V : ToricPresentation n T} {W : ToricPresentation m T}
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) (x : P[n]) :
    ToricPresentation.fractionalMap g (algebraMap P[n] (V.toAmbient.Bf V.J) x) =
      algebraMap P[m] (W.toAmbient.Bf W.J) (g.toRingHom x) := by
  rw [fractionalMap_eq_tensorMap, g.tensorMap_algebraMap]

private theorem ser356_init_pos (a : ℕ) (b : BV U 0) :
    initMap U a (posMap U a 0 b) = posMap U (a + 1) 0 b := by
  let f := (exists_posMap U a 0).choose
  let g := (exists_initMap U a).choose
  let k := (exists_posMap U (a + 1) 0).choose
  have he (x : P[(0 + 1) * e]) : g.toRingHom (f.toRingHom x) = k.toRingHom x := by
    rw [show g.toRingHom = _ from (exists_initMap U a).choose_spec,
      show f.toRingHom = _ from (exists_posMap U a 0).choose_spec,
      show k.toRingHom = _ from (exists_posMap U (a + 1) 0).choose_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    refine congrArg (fun l => MvPolynomial.rename l x) (funext fun i => ?_)
    simp only [Function.comp_apply, initLabels, posLabels, Equiv.symm_apply_apply]
    rfl
  obtain ⟨z, hz, x, hx⟩ := exists_clear (U.blocks 0) b
  have h1 := congrArg (ToricPresentation.fractionalMap g)
    (congrArg (ToricPresentation.fractionalMap f) hx)
  have h2 := congrArg (ToricPresentation.fractionalMap k) hx
  erw [map_mul, map_mul, ser356_coeff, ser356_coeff, ser356_coeff, ser356_coeff, he, he] at h1
  erw [map_mul, ser356_coeff, ser356_coeff] at h2
  exact ser356_regular (U.blocks (a + 1)) _ (k.maps_adamsDenoms hz) (h1.trans h2.symm)

private theorem ser356_dinit (a : ℕ) (i : Fin e) (b : BV U a) :
    fractionPartial (U.blocks (a + 1)) (finProdFinEquiv (Fin.last (a + 1), i))
      (initMap U a b) = 0 := by
  let V := U.blocks (a + 1)
  let g := (exists_initMap U a).choose
  let j := finProdFinEquiv (Fin.last (a + 1), i)
  have hd (x : P[(a + 1) * e]) :
      fractionPartial V j (algebraMap P[(a + 1 + 1) * e] (V.toAmbient.Bf V.J) (g.toRingHom x)) = 0 := by
    rw [fractionPartial_coeff, show g.toRingHom = _ from (exists_initMap U a).choose_spec]
    have hs : (jacksonShift j).comp (MvPolynomial.rename (initLabels (e := e) a) (R := S)) =
        MvPolynomial.rename (initLabels a) := by
      apply MvPolynomial.algHom_ext
      intro t
      have hn : initLabels (e := e) a t ≠ j := fun h =>
        Fin.castSucc_ne_last _ (Prod.mk.inj (finProdFinEquiv.injective h)).1
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, jacksonShift,
        MvPolynomial.aeval_X, ite_eq_right hn]
    have H := jacksonPolynomial_difference j (MvPolynomial.rename (initLabels a) x)
    rw [show jacksonShift j (MvPolynomial.rename (initLabels a) x) = _
      from DFunLike.congr_fun hs x, sub_self, mul_eq_zero] at H
    exact (congrArg (algebraMap _ _) (H.resolve_left (mul_ne_zero
      (MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr (by
        simpa only [map_one] using Polynomial.X_ne_C (1 : ℤ)))) (MvPolynomial.X_ne_zero _)))).trans
      (map_zero _)
  obtain ⟨z, hz, x, hx⟩ := exists_clear (U.blocks a) b
  have he := congrArg (ToricPresentation.fractionalMap g) hx
  erw [map_mul, ser356_coeff, ser356_coeff] at he
  have hh := congrArg (fractionPartial V j) he
  erw [fractionPartial_mul, hd, hd, zero_mul, mul_zero, add_zero, zero_add] at hh
  exact ser356_regular V _ (g.maps_adamsDenoms hz) (hh.trans (mul_zero _).symm)

private def ser356_basis (a : ℕ) (c : Fin (a + 1)) : (Exps e →₀ BV U a) ≃+ BV U (a + 1) :=
  let N := newtonAt U (a + 1) c.castSucc (Fin.last (a + 1))
  let f : (Exps e →₀ BV U a) →+ BV U (a + 1) := {
    toFun z := z.sum fun μ x => initMap U a x * N μ
    map_zero' := Finsupp.sum_zero_index
    map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_mul])
      (fun _ _ _ => by rw [map_add, add_mul]) }
  AddEquiv.ofBijective f (newton_basis_last U a c)

private def ser356_coord (c : Fin (a + 1)) (ν : Exps e) : BV U (a + 1) →+ BV U a :=
  (Finsupp.applyAddHom ν).comp (ser356_basis U a c).symm.toAddMonoidHom

private theorem ser356_coord_mul (c : Fin (a + 1)) (ν : Exps e) (x : BV U a) (b : BV U (a + 1)) :
    ser356_coord U c ν (initMap U a x * b) = x * ser356_coord U c ν b := by
  let E := ser356_basis U a c
  obtain ⟨f, rfl⟩ := E.surjective b
  have he : E (x • f) = initMap U a x * E f := by
    let N := newtonAt U (a + 1) c.castSucc (Fin.last (a + 1))
    change ((x • f : Exps e →₀ BV U a).sum fun μ z => initMap U a z * N μ) =
      initMap U a x * f.sum fun μ z => initMap U a z * N μ
    rw [Finsupp.sum_smul_index (fun _ => by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum, Finset.mul_sum, map_mul, mul_assoc]
  rw [← he]
  change E.symm (E (x • f)) ν = x * E.symm (E f) ν
  rw [E.symm_apply_apply, E.symm_apply_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem ser356_coord_term (c : Fin (a + 1)) (ν μ : Exps e) (x : BV U a) :
    ser356_coord U c ν (initMap U a x *
      newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) μ) = Finsupp.single μ x ν := by
  let E := ser356_basis U a c
  have he : E (Finsupp.single μ x) = initMap U a x *
      newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) μ :=
    Finsupp.sum_single_index (a := μ) (b := x) (h := fun j y => initMap U a y *
      newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) j) (by rw [map_zero, zero_mul])
  rw [← he]
  exact DFunLike.congr_fun (E.symm_apply_apply _) ν

open scoped Pointwise in
private theorem ser356_mem_G (a : ℕ) (r : ℕ+) (b : BV U a) :
    b ∈ (U.blocks a).fractional.G r.val ↔
      ∃ z : BV U a, z ∈ (U.blocks a).fractional.F r.val ∧ scalarB U a (d r.val) * z = b := by
  have hG : (U.blocks a).fractional.G r.val = scalarB U a (d r.val) •
      (show Ideal (BV U a) from (U.blocks a).fractional.F r.val) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero r.ne_zero
    rw [hk]
    rfl
  rw [hG]
  exact Submodule.mem_smul_pointwise_iff_exists _ _ _

private theorem ser356_coord_G (c : Fin (a + 1)) (ν : Exps e) {r s : ℕ+}
    (h : r.val + ν.deg ≤ s.val) (b : BV U (a + 1)) (hb : b ∈ (U.blocks (a + 1)).fractional.G s.val) :
    ser356_coord U c ν b ∈ (U.blocks a).fractional.G r.val := by
  obtain ⟨z, hz, he⟩ := (ser356_mem_G U _ s b).mp hb
  have hf : ser356_coord U c ν z ∈ (U.blocks a).fractional.F r.val := by
    let E := ser356_basis U a c
    have hx : E (E.symm z) ∈ (U.blocks (a + 1)).fractional.F s.val := by
      rw [E.apply_symm_apply]
      exact hz
    exact sw340_r39_fractional_F_antitone (U.blocks a) (Nat.le_sub_of_add_le h)
      ((newton_filtration_last U a c s.val (E.symm z)).mp hx ν)
  have hd : d r.val ∣ d s.val := by
    rw [d_eq_prod, d_eq_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono (by omega))
  obtain ⟨w, hw⟩ := hd
  apply (ser356_mem_G U _ r _).mpr
  refine ⟨scalarB U a w * ser356_coord U c ν z, Ideal.mul_mem_left _ _ hf, ?_⟩
  rw [← he, ← ser356_init_scalar, ser356_coord_mul, hw, map_mul, mul_assoc]

private theorem ser356_inc (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (a : ℕ) (r : ℕ+) :
    ∃ T : powModule M ℓ a r →+ powModule M ℓ (a + 1) r,
      ∀ b v, T (pureB M ℓ a r b v) = pureB M ℓ (a + 1) r (initMap Uₗ a b) v := by
  refine ser356_push (initMap Uₗ a).toAddMonoidHom ?_ ?_ (RingHom.id _) (fun _ => rfl)
    (AddMonoidHom.id _) (fun _ _ => rfl)
  · intro x b
    exact (map_mul (initMap Uₗ a) _ _).trans (congrArg (· * initMap Uₗ a b) (ser356_init_pos Uₗ a x))
  · exact fun _ hb => (change_quotients (exists_initMap Uₗ a).choose (le_refl r.val)).choose hb

private theorem ser356_coord_linear (c : Fin (a + 1)) (ν : Exps e) (x : BV U 0) (b : BV U (a + 1)) :
    ser356_coord U c ν (posMap U (a + 1) 0 x * b) = posMap U a 0 x * ser356_coord U c ν b := by
  rw [← ser356_init_pos, ser356_coord_mul]

private theorem ser356_ev (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R))
    (c : Fin (a + 1)) (r : ℕ+) :
    ∃ T : powModule M ℓ (a + 1) r →+ powModule M ℓ a r,
      ∀ (ν : Nₗ) b v, T (pureB M ℓ (a + 1) r (initMap Uₗ a b *
        newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) ν) v) =
        if ν.deg = 0 then pureB M ℓ a r b v else 0 := by
  obtain ⟨T, hT⟩ := ser356_push (M := M) (r := r) (s := r) (ser356_coord Uₗ c 0)
    (ser356_coord_linear Uₗ c 0) (ser356_coord_G Uₗ c 0 (by rw [Exps.deg_zero, Nat.add_zero]))
    (RingHom.id _) (fun _ => rfl) (AddMonoidHom.id _) (fun _ _ => rfl)
  refine ⟨T, fun ν b v => ?_⟩
  rw [hT, ser356_coord_term]
  split
  · next h =>
      rw [Exps.deg_def, Finset.sum_eq_zero_iff] at h
      have he : ν = 0 := DFunLike.ext _ _ fun i => h i (Finset.mem_univ i)
      rw [he, Finsupp.single_eq_same]
      rfl
  · next h =>
      have hn : (0 : Nₗ) ≠ ν := fun he => h (he ▸ Exps.deg_zero _)
      rw [Finsupp.single_eq_of_ne hn]
      exact (congrArg (fun t : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ =>
        t • powUnit M ℓ a r v) (map_zero (ser356_res ℓ a r))).trans (zero_smul _ _)

private theorem ser356_diff (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R))
    (a : ℕ) (i : Iₗ) (r : ℕ+) :
    ∃ T : powModule M ℓ (a + 1) (r + 1) →+ powModule M ℓ (a + 1) r,
      ∀ b v, T (pureB M ℓ (a + 1) (r + 1) b v) =
        pureB M ℓ (a + 1) r (fractionPartial ((Uₗ).blocks (a + 1))
          (finProdFinEquiv (Fin.last (a + 1), i)) b)
          (systemTrans M ℓ (show r ≤ r + 1 from Nat.le_succ r.val) v) := by
  let V := (Uₗ).blocks (a + 1)
  let j := finProdFinEquiv (Fin.last (a + 1), i)
  refine ser356_reduce (a := a + 1) (j := a + 1) (show r ≤ r + 1 from Nat.le_succ r.val)
    (fractionPartial V j).toAddMonoidHom ?_ (fun _ hb => fractionPartial_G V j r.val hb)
  intro x b
  rw [← ser356_init_pos]
  have hm := fractionPartial_mul V j (initMap Uₗ a (posMap Uₗ a 0 x)) b
  erw [ser356_dinit, zero_mul, mul_zero, add_zero, zero_add] at hm
  exact hm

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. The operations of `LastOps` exist: the maps on the
spanning elements are well defined on the tensor products (`B^{a+1}` is free over `B^a` on the
`N_ν`, Lemma I.2.2.2.1, and the derivative is semilinear and carries `G_{r+1}` into `G_r`). -/
theorem lastOps_exists (a : ℕ) (c : Fin (a + 1)) : Nonempty (LastOps M ℓ a c) := by
  choose inc hi using ser356_inc (ℓ := ℓ) M a
  choose ev he using ser356_ev (ℓ := ℓ) M c
  choose diff hd using ser356_diff (ℓ := ℓ) M a
  exact ⟨⟨inc, ev, diff, hi, he, hd⟩⟩

/-- Paper: Complete Lemma I.2.2.2.2, equation (I.2.2.2.5), p. 59. The condition on the
coefficients of a series with a last position `a + 1`: each `v_ν` is a section of `M^{(a)}`
and at every level `r` the coefficients of large degree are multiples of `d_r`. -/
@[expose] def LastAdmissible (hM : TowerAt M ℓ) (a : ℕ) (v : Nₗ → ∀ r, powModule M ℓ a r) : Prop :=
  (∀ ν, powCompat ℓ hM a (v ν)) ∧
  ∀ r : ℕ+, ∃ n, ∀ ν : Nₗ, n ≤ ν.deg →
    ∃ z, v ν r = powScalar ℓ a r (dScalar r.val) z

/-- Paper: Complete Lemma I.2.2.2.2, equation (I.2.2.2.5), p. 59. `y = ∑_ν N_ν(X_c, X_{a+1}) v_ν`
at every level `r`, as a finite sum: the terms vanish outside a finite set `s`. -/
@[expose] def LastExpansion (L : LastOps M ℓ a c)
    (v : Nₗ → ∀ r, powModule M ℓ a r) (y : ∀ r, powModule M ℓ (a + 1) r) : Prop :=
  ∀ r, ∃ s : Finset Nₗ, ∀ t : Finset Nₗ, s ⊆ t →
    y r = ∑ ν ∈ t, lastTerm L r ν (v ν r)

section

open scoped TensorProduct in
private theorem ser356_tensor_induction {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (V : ModuleCat.{0} A) (P : (ModuleCat.extendScalars f).obj V → Prop)
    (hp : ∀ (b : B) (v : V), P (b • sw340_r39_tensor_unit f v))
    (ha : ∀ x y, P x → P y → P (x + y)) (x : (ModuleCat.extendScalars f).obj V) : P x := by
  let : Algebra A B := f.toAlgebra
  refine TensorProduct.inductionOn (motive := fun z : B ⊗[A] V => P z) x ?_ ha
  intro b v
  have h : b • ((1 : B) ⊗ₜ[A] v) = b ⊗ₜ[A] v := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (congrArg P h).mp (hp b v)

private theorem ser356_induction {r : ℕ+} (P : powModule M ℓ a r → Prop)
    (hp : ∀ b v, P (pureB M ℓ a r b v))
    (ha : ∀ x y, P x → P y → P (x + y)) (x : powModule M ℓ a r) : P x := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  refine ser356_tensor_induction (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom
    (systemModule M ℓ r) P ?_ ha x
  intro b v
  obtain ⟨t, ht⟩ := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) b
  subst b
  exact hp t v

private theorem ser356_pure_mul (r : ℕ+) (x b : BV Uₗ a) (v : systemModule M ℓ r) :
    ser356_res ℓ a r x • pureB M ℓ a r b v = pureB M ℓ a r (x * b) v := by
  exact (smul_smul (ser356_res ℓ a r x) (ser356_res ℓ a r b) (powUnit M ℓ a r v)).trans
    (congrArg (fun t : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ =>
      t • powUnit M ℓ a r v) (map_mul (ser356_res ℓ a r) x b).symm)

private theorem ser356_inc_scalar (L : LastOps M ℓ a c) (r : ℕ+) (s : S)
    (x : powModule M ℓ a r) :
    L.inc r (powScalar ℓ a r s x) = powScalar ℓ (a + 1) r s (L.inc r x) := by
  refine ser356_induction (fun z => L.inc r (ser356_res ℓ a r (scalarB Uₗ a s) • z) =
    ser356_res ℓ (a + 1) r (scalarB Uₗ (a + 1) s) • L.inc r z) ?_ ?_ x
  · intro b v
    rw [ser356_pure_mul, L.inc_spec, L.inc_spec, map_mul, ser356_init_scalar, ser356_pure_mul]
  · intro u v hu hv
    rw [smul_add, map_add, map_add, smul_add, hu, hv]

private theorem ser356_pure_trans (hM : TowerAt M ℓ) {r s : ℕ+} (h : r ≤ s)
    (b : BV Uₗ a) (v : systemModule M ℓ s) :
    sw340_r39_powTransAdd ℓ hM a h (pureB M ℓ a s b v) =
      pureB M ℓ a r b (systemTrans M ℓ h v) := by
  exact (sw340_r39_powTrans_smul ℓ hM a h (ser356_res ℓ a s b) (powUnit M ℓ a s v)).trans
    (congrArg₂ (fun (t : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌)
      (w : powModule M ℓ a r) => t • w) (sw340_r39_precision_res ℓ a h b)
      (sw340_r39_powTrans_unit ℓ hM a h v))

private theorem ser356_inc_trans (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    {r s : ℕ+} (h : r ≤ s) (x : powModule M ℓ a s) :
    L.inc r (sw340_r39_powTransAdd ℓ hM a h x) =
      sw340_r39_powTransAdd ℓ hM (a + 1) h (L.inc s x) := by
  induction x using ser356_induction with
  | hp b v => rw [ser356_pure_trans, L.inc_spec, L.inc_spec, ser356_pure_trans]
  | ha x y hx hy => simp only [map_add, hx, hy]

private theorem ser356_finite (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (v : Nₗ → ∀ r, powModule M ℓ a r) (hv : LastAdmissible hM a v) (r : ℕ+) :
    (Function.support (fun ν => lastTerm L r ν (v ν r))).Finite := by
  obtain ⟨N, hN⟩ := hv.2 r
  apply (sw340_r39_bounded_degree (n := ℓ.generators.val.card) (max N r.val)).subset
  intro ν hν
  by_contra hdeg
  have hd : max N r.val ≤ ν.deg := Nat.le_of_not_gt hdeg
  obtain ⟨y, hy⟩ := hN ν ((le_max_left _ _).trans hd)
  apply hν
  change lastTerm L r ν (v ν r) = 0
  rw [hy]
  unfold lastTerm
  rw [ser356_inc_scalar]
  unfold powScalar
  rw [smul_smul, sw340_r39_last_newton_d_zero ℓ a c ν r ((le_max_right _ _).trans hd),
    zero_smul]

end

/-- Paper: Complete Lemma I.2.2.2.2, equation (I.2.2.2.5), p. 59. Every admissible family of
coefficients sums to a section of `M^{(a+1)}`. -/
theorem last_sum (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (v : Nₗ → ∀ r, powModule M ℓ a r) (hv : LastAdmissible hM a v) :
    ∃ y, powCompat ℓ hM (a + 1) y ∧ LastExpansion L v y := by
  classical
  have hf := ser356_finite hM L v hv
  refine ⟨fun r => ∑ᶠ ν, lastTerm L r ν (v ν r), ?_, ?_⟩
  · intro r s h
    let g := sw340_r39_powTransAdd ℓ hM (a + 1) h
    change (∑ᶠ ν, lastTerm L r ν (v ν r)) = g (∑ᶠ ν, lastTerm L s ν (v ν s))
    rw [map_finsum g (hf s)]
    apply finsum_congr
    intro ν
    unfold lastTerm
    refine Eq.trans ?_ (sw340_r39_powTrans_smul ℓ hM (a + 1) h _ _).symm
    exact congrArg₂ (fun (b : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a + 1⦌)
        (w : powModule M ℓ (a + 1) r) => b • w)
      (sw340_r39_precision_res ℓ (a + 1) h
        (newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) ν)).symm
      ((congrArg (L.inc r) (hv.1 ν h)).trans (ser356_inc_trans hM L h (v ν s)))
  · intro r
    exact ⟨(hf r).toFinset, fun t ht => finsum_eq_sum_of_support_subset _
      (fun ν hν => ht ((Set.Finite.mem_toFinset _).mpr hν))⟩

section

open scoped TensorProduct

private def ser356_term (L : LastOps M ℓ a c) (r : ℕ+) (ν : Nₗ) :
    powModule M ℓ a r →+ powModule M ℓ (a + 1) r :=
  (smulAddHom _ (powModule M ℓ (a + 1) r) (ser356_res ℓ (a + 1) r
    (newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) ν))).comp (L.inc r)

private theorem ser356_term_pure (L : LastOps M ℓ a c) (r : ℕ+) (ν : Nₗ) (b : BV Uₗ a)
    (v : systemModule M ℓ r) :
    ser356_term L r ν (pureB M ℓ a r b v) = pureB M ℓ (a + 1) r
      (initMap Uₗ a b * newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) ν) v := by
  change ser356_res ℓ (a + 1) r _ • L.inc r (pureB M ℓ a r b v) = _
  rw [L.inc_spec, ser356_pure_mul, mul_comm]

private def ser356_pure (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (a : ℕ) (r : ℕ+) :
    BV Uₗ a →+ systemModule M ℓ r →+ powModule M ℓ a r :=
  let u := ((ModuleCat.extendRestrictScalarsAdj (ser356_first ℓ a r)).unit.app
    (systemModule M ℓ r)).hom.toAddMonoidHom
  { toFun b := (smulAddHom _ (powModule M ℓ a r) (ser356_res ℓ a r b)).comp u
    map_zero' := by
      apply AddMonoidHom.ext
      intro v
      change ser356_res ℓ a r 0 • powUnit M ℓ a r v = 0
      rw [map_zero, zero_smul]
    map_add' := by
      intro x y
      apply AddMonoidHom.ext
      intro v
      change ser356_res ℓ a r (x + y) • powUnit M ℓ a r v =
        ser356_res ℓ a r x • powUnit M ℓ a r v + ser356_res ℓ a r y • powUnit M ℓ a r v
      rw [map_add, add_smul] }

private theorem ser356_pure_zero (a : ℕ) (r : ℕ+) (v : systemModule M ℓ r) :
    pureB M ℓ a r 0 v = 0 :=
  DFunLike.congr_fun (map_zero (ser356_pure (ℓ := ℓ) M a r)) v

private theorem ser356_balance (r : ℕ+) (x : BV Uₗ 0) (b : BV Uₗ a) (v : systemModule M ℓ r) :
    pureB M ℓ a r (posMap Uₗ a 0 x * b) v =
      pureB M ℓ a r b ((show ((chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)) from ser356_res ℓ 0 r x) • v) := by
  let u := ((ModuleCat.extendRestrictScalarsAdj (ser356_first ℓ a r)).unit.app
    (systemModule M ℓ r)).hom
  have hu : powUnit M ℓ a r ((show ((chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)) from ser356_res ℓ 0 r x) • v) =
      ser356_first ℓ a r (ser356_res ℓ 0 r x) • powUnit M ℓ a r v :=
    u.map_smul (ser356_res ℓ 0 r x) v
  rw [ser356_first_res] at hu
  rw [← ser356_pure_mul]
  change ser356_res ℓ a r _ • (ser356_res ℓ a r b • powUnit M ℓ a r v) =
    ser356_res ℓ a r b • powUnit M ℓ a r _
  rw [hu, smul_comm]

private theorem ser356_balanced_lift {A B Q : Type} [CommRing A] [CommRing B] [AddCommGroup Q]
    (f : A →+* B) (V : ModuleCat.{0} A) (u : B →+ V →+ Q)
    (hu : ∀ x b v, u (f x * b) v = u b (x • v)) :
    ∃ T : (ModuleCat.extendScalars f).obj V →+ Q, ∀ b : B, ∀ v : V,
      T (b • sw340_r39_tensor_unit f v) = u b v := by
  let : Algebra A B := f.toAlgebra
  let T : B ⊗[A] V →+ Q := TensorProduct.liftAddHom u (R := A) hu
  refine ⟨T, fun b v => ?_⟩
  have h : b • ((1 : B) ⊗ₜ[A] v) = b ⊗ₜ[A] v := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact congrArg T h

-- A coefficient can already be read at the same precision after applying
-- any additive map that kills the ambiguity dᵣ F^(r - |ν|).
private theorem ser356_stage (c : Fin (a + 1)) (ν : Nₗ) (r : ℕ+) {Q : Type} [AddCommGroup Q]
    (φ : powModule M ℓ a r →+ Q)
    (hφ : ∀ b, b ∈ ((Uₗ).blocks (a + 1)).fractional.G r.val →
      ∀ v, φ (pureB M ℓ a r (ser356_coord Uₗ c ν b) v) = 0) :
    ∃ T : powModule M ℓ (a + 1) r →+ Q, ∀ b v, T (pureB M ℓ (a + 1) r b v) =
      φ (pureB M ℓ a r (ser356_coord Uₗ c ν b) v) := by
  let q := (ser356_res ℓ (a + 1) r).toAddMonoidHom
  let k : BV Uₗ (a + 1) →+ systemModule M ℓ r →+ Q :=
    (AddMonoidHom.compHom φ).comp
      ((ser356_pure (ℓ := ℓ) M a r).comp (ser356_coord Uₗ c ν))
  have hk : q.ker ≤ k.ker := fun b hb =>
    AddMonoidHom.ext (hφ b (Ideal.Quotient.eq_zero_iff_mem.mp hb))
  have hs : Function.Surjective q := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋a + 1⦌⟩ : Index R)
  obtain ⟨l, hl⟩ := hs.hasRightInverse
  let u := q.liftOfRightInverseAux l hl k hk
  have hu (b) (v) : u (ser356_res ℓ (a + 1) r b) v =
      φ (pureB M ℓ a r (ser356_coord Uₗ c ν b) v) :=
    DFunLike.congr_fun (q.liftOfRightInverseAux_comp_apply l hl k hk b) v
  have hm (x b v) : u (ser356_first ℓ (a + 1) r x * b) v = u b (x • v) := by
    have hs0 : Function.Surjective (ser356_res ℓ 0 r) :=
      Index.res_surjective (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R)
    obtain ⟨z, hz⟩ := hs0 x
    obtain ⟨y, hy⟩ := hs b
    subst x b
    change u (ser356_first ℓ (a + 1) r (ser356_res ℓ 0 r z) * ser356_res ℓ (a + 1) r y) v =
      u (ser356_res ℓ (a + 1) r y) ((show ((chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)) from ser356_res ℓ 0 r z) • v)
    rw [ser356_first_res, ← map_mul, hu, hu, ser356_coord_linear, ser356_balance]
  obtain ⟨T, hT⟩ := ser356_balanced_lift (ser356_first ℓ (a + 1) r) (systemModule M ℓ r) u hm
  exact ⟨T, fun b v => (hT (ser356_res ℓ (a + 1) r b) v).trans (hu b v)⟩

private theorem ser356_system_comp {r s t : ℕ+} (h : r ≤ s) (k : s ≤ t) (v : systemModule M ℓ t) :
    systemTrans M ℓ h (systemTrans M ℓ k v) = systemTrans M ℓ (h.trans k) v := by
  have he : (precisionHom ℓ k).op ≫ (precisionHom ℓ h).op = (precisionHom ℓ (h.trans k)).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (Chart.Hom.ext (Category.id_comp (𝟙 ℓ)))
  exact (PresheafOfModules.map_comp_apply M (precisionHom ℓ k).op
    (precisionHom ℓ h).op v).symm.trans (M.congr_map_apply he v)

private def ser356_level (r : ℕ+) (n : ℕ) : ℕ+ := ⟨r.val + n, by have := r.pos; omega⟩

private theorem ser356_le (r : ℕ+) (n : ℕ) : r ≤ ser356_level r n := Nat.le_add_right r.val n

private theorem ser356_proj_exists (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R))
    (c : Fin (a + 1)) (ν : Nₗ) (r : ℕ+) :
    ∃ T : powModule M ℓ (a + 1) (ser356_level r ν.deg) →+ powModule M ℓ a r,
      ∀ b v, T (pureB M ℓ (a + 1) _ b v) =
        pureB M ℓ a r (ser356_coord Uₗ c ν b) (systemTrans M ℓ (ser356_le r ν.deg) v) :=
  ser356_reduce (ser356_le r ν.deg) (ser356_coord Uₗ c ν) (ser356_coord_linear Uₗ c ν)
    (ser356_coord_G Uₗ c ν le_rfl)

private def ser356_proj (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R))
    (c : Fin (a + 1)) (ν : Nₗ) (r : ℕ+) :=
  (ser356_proj_exists (ℓ := ℓ) M c ν r).choose

private theorem ser356_proj_pure (c : Fin (a + 1)) (ν : Nₗ) (r : ℕ+) (b : BV Uₗ (a + 1))
    (v : systemModule M ℓ (ser356_level r ν.deg)) :
    ser356_proj M c ν r (pureB M ℓ (a + 1) _ b v) =
      pureB M ℓ a r (ser356_coord Uₗ c ν b) (systemTrans M ℓ (ser356_le r ν.deg) v) :=
  (ser356_proj_exists M c ν r).choose_spec b v

private def ser356_family (c : Fin (a + 1)) (y : ∀ r, powModule M ℓ (a + 1) r)
    (ν : Nₗ) (r : ℕ+) := ser356_proj M c ν r (y (ser356_level r ν.deg))

private theorem ser356_compat (hM : TowerAt M ℓ) (c : Fin (a + 1))
    (y : ∀ r, powModule M ℓ (a + 1) r) (hy : powCompat ℓ hM (a + 1) y) (ν : Nₗ) :
    powCompat ℓ hM a (ser356_family c y ν) := by
  intro r s h
  have k : ser356_level r ν.deg ≤ ser356_level s ν.deg := Nat.add_le_add_right h _
  let T := sw340_r39_powTransAdd ℓ hM (a + 1) k
  let U := sw340_r39_powTransAdd ℓ hM a h
  have he (x) : ser356_proj M c ν r (T x) = U (ser356_proj M c ν s x) := by
    induction x using ser356_induction with
    | hp b v =>
      dsimp only [T, U]
      rw [ser356_pure_trans, ser356_proj_pure, ser356_proj_pure, ser356_pure_trans,
        ser356_system_comp, ser356_system_comp]
    | ha x z hx hz => simp only [map_add, hx, hz]
  exact (congrArg (ser356_proj M c ν r) (hy k)).trans (he _)

private theorem ser356_read (hM : TowerAt M ℓ) (c : Fin (a + 1))
    (y : ∀ r, powModule M ℓ (a + 1) r) (hy : powCompat ℓ hM (a + 1) y)
    (ν : Nₗ) (r : ℕ+) {Q : Type} [AddCommGroup Q] (φ : powModule M ℓ a r →+ Q)
    (hφ : ∀ b, b ∈ ((Uₗ).blocks (a + 1)).fractional.G r.val →
      ∀ v, φ (pureB M ℓ a r (ser356_coord Uₗ c ν b) v) = 0) :
    ∃ T : powModule M ℓ (a + 1) r →+ Q, (∀ b v, T (pureB M ℓ (a + 1) r b v) =
      φ (pureB M ℓ a r (ser356_coord Uₗ c ν b) v)) ∧
      φ (ser356_family c y ν r) = T (y r) := by
  obtain ⟨T, hT⟩ := ser356_stage c ν r φ hφ
  refine ⟨T, hT, ?_⟩
  have he (x) : φ (ser356_proj M c ν r x) =
      T (sw340_r39_powTransAdd ℓ hM (a + 1) (ser356_le r ν.deg) x) := by
    induction x using ser356_induction with
    | hp b v => rw [ser356_pure_trans, hT, ser356_proj_pure]
    | ha x z hx hz => simp only [map_add, hx, hz]
  exact (he _).trans (congrArg T (hy (ser356_le r ν.deg)).symm)

private theorem ser356_term_G {e : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation e T) (c : Fin (a + 1)) (ν : Exps e) (r : ℕ+)
    (b : BV U (a + 1)) (hb : b ∈ (U.blocks (a + 1)).fractional.G r.val) :
    initMap U a (ser356_coord U c ν b) * newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν ∈
      (U.blocks (a + 1)).fractional.G r.val := by
  obtain ⟨z, hz, he⟩ := (ser356_mem_G U _ r b).mp hb
  rw [← he, ← ser356_init_scalar, ser356_coord_mul, map_mul, ser356_init_scalar, mul_assoc]
  apply (ser356_mem_G U _ r _).mpr
  refine ⟨_, ?_, rfl⟩
  let E := ser356_basis U a c
  let f := Finsupp.single ν (ser356_coord U c ν z)
  have hs : E f = initMap U a (ser356_coord U c ν z) *
      newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν :=
    Finsupp.sum_single_index (a := ν) (b := ser356_coord U c ν z) (h := fun j x =>
      initMap U a x * newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) j) (by rw [map_zero, zero_mul])
  rw [← hs]
  apply (newton_filtration_last U a c r.val f).mpr
  intro μ
  by_cases hμ : μ = ν
  · subst μ
    have hx : E (E.symm z) ∈ (U.blocks (a + 1)).fractional.F r.val := by
      rw [E.apply_symm_apply]
      exact hz
    rw [show f ν = ser356_coord U c ν z from Finsupp.single_eq_same]
    exact (newton_filtration_last U a c r.val (E.symm z)).mp hx ν
  · rw [show f μ = 0 from Finsupp.single_eq_of_ne hμ]
    exact Ideal.zero_mem _

private theorem ser356_terms (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (y : ∀ r, powModule M ℓ (a + 1) r) (hy : powCompat ℓ hM (a + 1) y)
    (ν : Nₗ) (r : ℕ+) :
    ∃ T : powModule M ℓ (a + 1) r →+ powModule M ℓ (a + 1) r,
      (∀ b v, T (pureB M ℓ (a + 1) r b v) =
        ser356_term L r ν (pureB M ℓ a r (ser356_coord Uₗ c ν b) v)) ∧
      lastTerm L r ν (ser356_family c y ν r) = T (y r) := by
  refine ser356_read hM c y hy ν r (ser356_term L r ν) ?_
  intro b hb v
  rw [ser356_term_pure]
  have hz : ser356_res ℓ (a + 1) r (initMap Uₗ a (ser356_coord Uₗ c ν b) *
      newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) ν) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (I := (show Ideal (BV Uₗ (a + 1)) from
      ((Uₗ).blocks (a + 1)).fractional.G r.val)) (a := initMap Uₗ a (ser356_coord Uₗ c ν b) *
        newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) ν)).mpr (ser356_term_G Uₗ c ν r b hb)
  exact (congrArg (fun t : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a + 1⦌ =>
    t • powUnit M ℓ (a + 1) r v) hz).trans (zero_smul _ _)

private theorem ser356_tail (hM : TowerAt M ℓ) (c : Fin (a + 1))
    (y : ∀ r, powModule M ℓ (a + 1) r) (hy : powCompat ℓ hM (a + 1) y) (r : ℕ+) :
    ∃ n, ∀ ν : Nₗ, n ≤ ν.deg → ∃ z,
      ser356_family c y ν r = powScalar ℓ a r (dScalar r.val) z := by
  let P := powModule M ℓ a r
  let B := (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌
  let d₀ : B := ser356_res ℓ a r (scalarB Uₗ a (d r.val))
  let D := LinearMap.range (d₀ • LinearMap.id : P →ₗ[B] P)
  let φ := D.mkQ.toAddMonoidHom
  have hφ (x : P) : φ x = 0 ↔ ∃ z, x = powScalar ℓ a r (dScalar r.val) z := by
    refine (Submodule.Quotient.mk_eq_zero D (x := x)).trans ?_
    exact exists_congr fun z => eq_comm
  have hg (ν : Nₗ) (b) (hb : b ∈ ((Uₗ).blocks (a + 1)).fractional.G r.val)
      (v : systemModule M ℓ r) : φ (pureB M ℓ a r (ser356_coord Uₗ c ν b) v) = 0 := by
    obtain ⟨z, -, he⟩ := (ser356_mem_G Uₗ _ r b).mp hb
    apply (hφ _).mpr
    rw [← he, ← ser356_init_scalar, ser356_coord_mul]
    exact ⟨pureB M ℓ a r (ser356_coord Uₗ c ν z) v, (ser356_pure_mul r _ _ v).symm⟩
  choose F hF hread using fun ν => ser356_read hM c y hy ν r φ (hg ν)
  have ht (x : powModule M ℓ (a + 1) r) : ∃ n, ∀ ν : Nₗ, n ≤ ν.deg → F ν x = 0 := by
    induction x using ser356_induction with
    | hp b v =>
      let f := (ser356_basis Uₗ a c).symm b
      refine ⟨f.support.sup Exps.deg + 1, fun ν hν => ?_⟩
      have hz : ser356_coord Uₗ c ν b = 0 := Finsupp.notMem_support_iff (f := f) |>.mp
        (fun h => Nat.not_lt_of_ge (Finset.le_sup (f := Exps.deg) h) hν)
      rw [hF, hz, ser356_pure_zero, map_zero]
    | ha x z hx hz =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hz
      refine ⟨max n m, fun ν hν => ?_⟩
      rw [map_add, hn _ ((le_max_left _ _).trans hν), hm _ ((le_max_right _ _).trans hν), add_zero]
  obtain ⟨n, hn⟩ := ht (y r)
  exact ⟨n, fun ν hν => (hφ _).mp ((hread ν).trans (hn ν hν))⟩

private theorem ser356_expand (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (y : ∀ r, powModule M ℓ (a + 1) r) (hy : powCompat ℓ hM (a + 1) y) :
    LastExpansion L (ser356_family c y) y := by
  classical
  intro r
  choose F hF hread using fun ν => ser356_terms hM L y hy ν r
  have he (x : powModule M ℓ (a + 1) r) : ∃ s : Finset Nₗ, ∀ t : Finset Nₗ, s ⊆ t →
      x = ∑ ν ∈ t, F ν x := by
    induction x using ser356_induction with
    | hp b v =>
      let E := ser356_basis Uₗ a c
      let f := E.symm b
      let p := (ser356_pure (ℓ := ℓ) M (a + 1) r).flip v
      let g (ν : Nₗ) := initMap Uₗ a (f ν) *
        newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) ν
      refine ⟨f.support, fun t ht => ?_⟩
      have hb : b = ∑ ν ∈ t, g ν := by
        refine (E.apply_symm_apply b).symm.trans (Finset.sum_subset (f := g) ht ?_)
        intro ν _ hn
        have hz : f ν = 0 := Finsupp.notMem_support_iff.mp hn
        simp only [g, hz, map_zero, zero_mul]
      refine (congrArg p hb).trans ((map_sum p g t).trans ?_)
      apply Finset.sum_congr rfl
      intro ν _
      rw [hF, ser356_term_pure]
      rfl
    | ha x z hx hz =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hz
      refine ⟨s ∪ t, fun u hu => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (hs u (Finset.subset_union_left.trans hu))
        (ht u (Finset.subset_union_right.trans hu))
  obtain ⟨s, hs⟩ := he (y r)
  exact ⟨s, fun t ht => (hs t ht).trans (Finset.sum_congr rfl fun ν _ => (hread ν).symm)⟩

private theorem ser356_unique (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (y : ∀ r, powModule M ℓ (a + 1) r) (v : Nₗ → ∀ r, powModule M ℓ a r)
    (hv : ∀ ν, powCompat ℓ hM a (v ν)) (he : LastExpansion L v y) :
    v = ser356_family c y := by
  classical
  funext ν r
  let s := ser356_level r ν.deg
  let T := ser356_proj (ℓ := ℓ) M c ν r
  let U := sw340_r39_powTransAdd ℓ hM a (ser356_le r ν.deg)
  have ht (μ : Nₗ) (x : powModule M ℓ a s) :
      T (ser356_term L s μ x) = if ν = μ then U x else 0 := by
    induction x using ser356_induction with
    | hp b w =>
      dsimp only [T, U]
      rw [ser356_term_pure, ser356_proj_pure, ser356_coord_term]
      split
      · next h => subst μ; rw [Finsupp.single_eq_same, ser356_pure_trans]
      · next h => rw [Finsupp.single_eq_of_ne h, ser356_pure_zero]
    | ha x z hx hz =>
      rw [map_add, map_add, hx, hz]
      split
      · rw [map_add]
      · rw [add_zero]
  obtain ⟨t, h⟩ := he s
  have hy : y s = ∑ μ ∈ insert ν t, ser356_term L s μ (v μ s) := h _ (Finset.subset_insert _ _)
  change v ν r = T (y s)
  rw [hy, map_sum]
  simp only [ht, Finset.sum_ite_eq, Finset.mem_insert_self, ite_true]
  exact hv ν (ser356_le r ν.deg)

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. A section of `M^{(a+1)}` has a unique expansion
`∑_ν N_ν(X_c, X_{a+1}) v_ν` with admissible coefficients (for `a = 0` this is
equation (I.2.2.2.5) on the first diagonal). -/
theorem last_series (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (y : ∀ r, powModule M ℓ (a + 1) r) (hy : powCompat ℓ hM (a + 1) y) :
    ∃! v : Nₗ → ∀ r, powModule M ℓ a r,
      LastAdmissible hM a v ∧ LastExpansion L v y := by
  exact ⟨ser356_family c y,
    ⟨⟨ser356_compat hM c y hy, ser356_tail hM c y hy⟩, ser356_expand hM L y hy⟩,
    fun v hv => ser356_unique hM L y v hv.1.1 hv.2⟩

section

variable {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T)

private def ser356_one (i : Fin e) : Exps e := Finsupp.single i 1

private def ser356_prev (μ : Exps e) (i : Fin e) : Exps e :=
  Finsupp.update (μ : Fin e →₀ ℕ) i (μ i - 1)

private theorem ser356_prev_apply (μ : Exps e) (i j : Fin e) :
    ser356_prev μ i j = if j = i then μ i - 1 else μ j :=
  Finsupp.update_apply (μ : Fin e →₀ ℕ) i (μ i - 1) j

private theorem ser356_plus_apply (ν : Exps e) (i j : Fin e) :
    (ν + ser356_one i) j = ν j + if i = j then 1 else 0 := by
  exact congrArg (ν j + ·) (Finsupp.single_apply (a := i) (b := (1 : ℕ)) (a' := j))

private theorem ser356_d_step (ν : Exps e) (i : Fin e) :
    (ν + ser356_one i).d = qInt (ν i + 1) * ν.d := by
  have h : dScalar (ν i + 1) = qInt (ν i + 1) * dScalar (ν i) := by
    unfold dScalar
    rw [d_eq_prod, Finset.prod_range_succ, d_eq_prod, mul_comm]
  let f (μ : Exps e) (j : Fin e) := dScalar (μ j)
  rw [Exps.d_def, Exps.d_def, ← Finset.mul_prod_erase _ (f (ν + ser356_one i)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (f ν) (Finset.mem_univ i)]
  dsimp only [f]
  rw [ser356_plus_apply, ite_eq_left rfl, h, mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl ?_))
  intro j hj
  rw [ser356_plus_apply, ite_eq_right (Finset.ne_of_mem_erase hj).symm, add_zero]

private theorem ser356_X_ne {n : ℕ} (i j : Fin n) (hj : j ≠ i) :
    jacksonPolynomial i (MvPolynomial.X j : P[n]) = 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hne : (MvPolynomial.C h * MvPolynomial.X i : P[n]) ≠ 0 :=
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i)
  apply mul_left_cancel₀ hne
  rw [mul_zero, jacksonPolynomial_difference]
  simp only [jacksonShift, MvPolynomial.aeval_X, hj, ite_false, sub_self]

private def ser356_P {n : ℕ} (x y : Fin n) (k : ℕ) : P[n] :=
  ∏ l ∈ Finset.range k, (MvPolynomial.X y - MvPolynomial.C (Polynomial.X ^ l) * MvPolynomial.X x)

private theorem ser356_DP {n : ℕ} (x y : Fin n) (hne : x ≠ y) (k : ℕ) :
    jacksonPolynomial y (ser356_P x y k) = MvPolynomial.C (qInt k) * ser356_P x y (k - 1) := by
  let f (j : ℕ) : P[n] := MvPolynomial.X y - MvPolynomial.C (Polynomial.X ^ j) * MvPolynomial.X x
  have hs (j) : ser356_P x y (j + 1) = f j * ser356_P x y j :=
    (Finset.prod_range_succ f j).trans (mul_comm _ _)
  have hd (j) : jacksonPolynomial y (f j) = 1 := by
    have hy : jacksonPolynomial y (MvPolynomial.X y : P[n]) = 1 := by
      simpa [qInt_eq_sum] using jacksonPolynomial_X_pow y 1
    simp only [f, map_sub, MvPolynomial.C_mul', map_smul, ser356_X_ne y x hne, hy,
      smul_zero, sub_zero]
  have ht (j) : jacksonShift y (f (j + 1)) = MvPolynomial.C Polynomial.X * f j := by
    simp only [f, map_sub, map_mul, jacksonShift, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hne, ite_false, ite_true, pow_succ, mul_sub]
    ring
  have hq (j) : qInt (j + 1) = 1 + Polynomial.X * qInt j := by
    rw [qInt_eq_sum, qInt_eq_sum, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ => pow_succ' _ _)
  induction k with
  | zero =>
    have hz := polynomial_C y (1 : S)
    simp only [map_one] at hz
    simp [ser356_P, qInt_eq_sum, hz]
  | succ k ih =>
    rw [Nat.add_sub_cancel, hs, jacksonPolynomial_mul, hd, one_mul, ih, hq, map_add, map_one,
      map_mul]
    cases k with
    | zero => simp [qInt_eq_sum]
    | succ k =>
      rw [ht, Nat.add_sub_cancel, hs k]
      ring

private theorem ser356_DN_num (c : Fin (a + 1)) (μ : Exps e) (i : Fin e) :
    let N := newtonNumeratorAt U (a + 1) c.castSucc (Fin.last (a + 1))
    fractionPartial (U.blocks (a + 1)) (finProdFinEquiv (Fin.last (a + 1), i)) (N μ) =
      scalarB U (a + 1) (qInt (μ i)) * N (ser356_prev μ i) := by
  intro N
  let x (j : Fin e) := finProdFinEquiv (c.castSucc, j)
  let y (j : Fin e) := finProdFinEquiv (Fin.last (a + 1), j)
  let P (ν : Exps e) (j : Fin e) := ser356_P (x j) (y j) (ν j)
  let Q (ν : Exps e) := ∏ j ∈ Finset.univ.erase i, P ν j
  let A := (U.blocks (a + 1)).toAmbient.Bf (U.blocks (a + 1)).J
  let ι := algebraMap P[(a + 1 + 1) * e] A
  have hn (ν : Exps e) : N ν = ι (P ν i * Q ν) := by
    rw [show P ν i * Q ν = ∏ j, P ν j from Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [P, ser356_P, map_prod, map_sub, map_mul]
    rfl
  have hxy (j) : x j ≠ y i := fun he =>
    Fin.castSucc_ne_last c (Prod.mk.inj (finProdFinEquiv.injective he)).1
  have hq : jacksonPolynomial (y i) (Q μ) = 0 := by
    have hz := polynomial_C (y i) (1 : S)
    simp only [map_one] at hz
    have hm (b d) (hb : jacksonPolynomial (y i) b = 0) (hd : jacksonPolynomial (y i) d = 0) :
        jacksonPolynomial (y i) (b * d) = 0 := by
      rw [jacksonPolynomial_mul, hb, hd, zero_mul, mul_zero, zero_add]
    refine Finset.prod_induction _ (fun z => jacksonPolynomial (y i) z = 0) hm hz ?_
    intro j hj
    refine Finset.prod_induction _ (fun z => jacksonPolynomial (y i) z = 0) hm hz ?_
    intro l _
    have hne : y j ≠ y i := fun he =>
      Finset.ne_of_mem_erase hj (Prod.mk.inj (finProdFinEquiv.injective he)).2
    rw [map_sub, MvPolynomial.C_mul', map_smul, ser356_X_ne _ _ hne,
      ser356_X_ne _ _ (hxy j), smul_zero, sub_zero]
  have he : Q (ser356_prev μ i) = Q μ := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [P, ser356_prev_apply, ite_eq_right (Finset.ne_of_mem_erase hj)]
  have hp : P (ser356_prev μ i) i = ser356_P (x i) (y i) (μ i - 1) := by
    simp only [P, ser356_prev_apply, ite_true]
  rw [hn, hn, he, hp]
  erw [fractionPartial_coeff, jacksonPolynomial_mul, hq, mul_zero, add_zero,
    ser356_DP (x i) (y i) (hxy i), mul_assoc, map_mul]
  rfl

private def ser356_D (a : ℕ) (i : Fin e) : BV U (a + 1) →+ BV U (a + 1) :=
  (fractionPartial (U.blocks (a + 1)) (finProdFinEquiv (Fin.last (a + 1), i))).toAddMonoidHom

private theorem ser356_D_left (i : Fin e) (x : BV U a) (b : BV U (a + 1)) :
    ser356_D U a i (initMap U a x * b) = initMap U a x * ser356_D U a i b := by
  have hm := fractionPartial_mul (U.blocks (a + 1)) (finProdFinEquiv (Fin.last (a + 1), i))
    (initMap U a x) b
  erw [ser356_dinit, zero_mul, mul_zero, add_zero, zero_add] at hm
  exact hm

private theorem ser356_coord_scalar (c : Fin (a + 1)) (ν : Exps e) (s : S) (b : BV U (a + 1)) :
    ser356_coord U c ν (scalarB U (a + 1) s * b) = scalarB U a s * ser356_coord U c ν b := by
  rw [← ser356_init_scalar, ser356_coord_mul]

private theorem ser356_DN (c : Fin (a + 1)) (μ : Exps e) (i : Fin e) :
    let N := newtonAt U (a + 1) c.castSucc (Fin.last (a + 1))
    scalarB U (a + 1) μ.c * ser356_D U a i (N μ) =
      scalarB U (a + 1) (qInt (μ i) * (ser356_prev μ i).c) * N (ser356_prev μ i) := by
  intro N
  have hs (ν) : scalarB U (a + 1) (Exps.c ν) * N ν =
      newtonNumeratorAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν :=
    newtonAt_spec U _ _ _ (Fin.castSucc_ne_last c) ν
  rw [← ser356_init_scalar, ← ser356_D_left, ser356_init_scalar, hs, map_mul, mul_assoc, hs]
  exact ser356_DN_num U c μ i

private theorem ser356_regular_c (a : ℕ) (μ : Exps e) : IsLeftRegular (scalarB U a μ.c) := by
  classical
  apply ser356_regular (U.blocks a)
  rw [Exps.c_def, map_prod]
  refine Submonoid.prod_mem _ fun i _ => ?_
  rw [cScalar, map_prod]
  refine Submonoid.prod_mem _ fun m hm => ?_
  rw [map_pow]
  exact Submonoid.pow_mem _ (cyclotomic_mem_adamsDenoms _
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) _

private theorem ser356_weight (ν μ : Exps e) (i : Fin e) (x : BV U a) :
    scalarB U a (ν.b * (qInt (μ i) * (ser356_prev μ i).c)) *
        Finsupp.single (ser356_prev μ i) x ν =
      scalarB U a (μ.c * (ν + ser356_one i).b) * Finsupp.single μ x (ν + ser356_one i) := by
  classical
  by_cases he : ν + ser356_one i = μ
  · subst μ
    have hp : ser356_prev (ν + ser356_one i) i = ν := by
      apply DFunLike.ext
      intro j
      by_cases hj : j = i
      · subst j
        rw [ser356_prev_apply, ite_eq_left rfl, ser356_plus_apply, ite_eq_left rfl, Nat.add_sub_cancel]
      · rw [ser356_prev_apply, ite_eq_right hj, ser356_plus_apply, ite_eq_right (Ne.symm hj), add_zero]
    rw [hp, ser356_plus_apply, ite_eq_left rfl, Finsupp.single_eq_same, Finsupp.single_eq_same,
      Exps.c_mul_b, ser356_d_step, ← Exps.c_mul_b]
    rw [mul_left_comm, mul_comm ν.b]
  · rw [Finsupp.single_eq_of_ne he, mul_zero]
    by_cases hz : μ i = 0
    · have hq : qInt 0 = 0 := by simp [qInt_eq_sum]
      rw [hz, hq, zero_mul, mul_zero, map_zero, zero_mul]
    have hn : ν ≠ ser356_prev μ i := by
      rintro rfl
      apply he
      apply DFunLike.ext
      intro j
      rw [ser356_plus_apply, ser356_prev_apply]
      by_cases h : j = i
      · subst j
        rw [ite_eq_left rfl, ite_eq_left rfl, Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_zero]
    rw [Finsupp.single_eq_of_ne hn, mul_zero]

private theorem ser356_step_term (c : Fin (a + 1)) (ν μ : Exps e) (i : Fin e) (x : BV U a) :
    let z := initMap U a x * newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) μ
    scalarB U a ν.b * ser356_coord U c ν (ser356_D U a i z) =
      scalarB U a (ν + ser356_one i).b * ser356_coord U c (ν + ser356_one i) z := by
  dsimp only
  apply ser356_regular_c U a μ
  have hd := ser356_DN U c μ i
  dsimp only at hd ⊢
  rw [ser356_D_left, mul_left_comm, ← ser356_coord_scalar, mul_left_comm (scalarB U (a + 1) μ.c),
    hd, mul_left_comm (initMap U a x), ser356_coord_scalar,
    ser356_coord_term, ser356_coord_term, ← mul_assoc (scalarB U a ν.b),
    ← mul_assoc (scalarB U a μ.c), ← map_mul, ← map_mul]
  exact ser356_weight U ν μ i x

private theorem ser356_basis_ext (c : Fin (a + 1)) {Q : Type} [AddCommGroup Q]
    (F G : BV U (a + 1) →+ Q)
    (he : ∀ μ x, F (initMap U a x * newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) μ) =
      G (initMap U a x * newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) μ))
    (z : BV U (a + 1)) : F z = G z := by
  obtain ⟨f, rfl⟩ := (newton_basis_last U a c).surjective z
  simp only [Finsupp.sum, map_sum, he]

private theorem ser356_step (c : Fin (a + 1)) (ν : Exps e) (i : Fin e) (z : BV U (a + 1)) :
    scalarB U a ν.b * ser356_coord U c ν (ser356_D U a i z) =
      scalarB U a (ν + ser356_one i).b * ser356_coord U c (ν + ser356_one i) z :=
  ser356_basis_ext U c
    ((AddMonoidHom.mulLeft (scalarB U a ν.b)).comp ((ser356_coord U c ν).comp (ser356_D U a i)))
    ((AddMonoidHom.mulLeft (scalarB U a (ν + ser356_one i).b)).comp
      (ser356_coord U c (ν + ser356_one i))) (fun μ x => ser356_step_term U c ν μ i x) z

end

section

-- Append each operator on the right. This follows the order in lastJet
-- without requiring a commutativity assertion about the chosen operations.
private theorem ser356_iterate {n : ℕ} {G : Type} [Monoid G]
    (d : Fin n → G) (P : G → Exps n → Prop) (h₀ : P 1 0)
    (hs : ∀ f κ i, P f κ → P (f * d i) (κ + ser356_one i)) (ν : Exps n) :
    P (List.ofFn fun i => d i ^ ν i).prod ν := by
  let e (i : Fin n) (m : ℕ) : Exps n := Finsupp.single i m
  have hp (i : Fin n) (m : ℕ) (f : G) (κ : Exps n) (h : P f κ) :
      P (f * d i ^ m) (κ + e i m) := by
    induction m with
    | zero =>
      have he : e i 0 = 0 := Finsupp.single_zero _
      rwa [pow_zero, mul_one, he, add_zero]
    | succ m ih =>
      have he : e i (m + 1) = e i m + ser356_one i := Finsupp.single_add _ _ _
      rw [pow_succ, ← mul_assoc, he, ← add_assoc]
      exact hs _ _ _ ih
  have hl (l : List (Fin n)) (f : G) (κ : Exps n) (h : P f κ) :
      P (f * (l.map fun i => d i ^ ν i).prod) (κ + (l.map fun i => e i (ν i)).sum) := by
    induction l generalizing f κ with
    | nil => simpa only [List.map_nil, List.prod_nil, List.sum_nil, mul_one, add_zero] using h
    | cons i l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc, ← add_assoc]
      exact ih _ _ (hp i _ f κ h)
  have he : ∑ i, e i (ν i) = ν := Finsupp.univ_sum_single (ν : Fin n →₀ ℕ)
  have H := hl (List.finRange n) 1 0 h₀
  rw [one_mul, zero_add, ← List.ofFn_eq_map, ← List.ofFn_eq_map, Fin.sum_ofFn, he] at H
  exact H

private theorem ser356_eval_pure (L : LastOps M ℓ a c) (r : ℕ+) (b : BV Uₗ (a + 1))
    (v : systemModule M ℓ r) :
    L.ev r (pureB M ℓ (a + 1) r b v) = pureB M ℓ a r (ser356_coord Uₗ c 0 b) v := by
  let p := (ser356_pure (ℓ := ℓ) M (a + 1) r).flip v
  let q := (ser356_pure (ℓ := ℓ) M a r).flip v
  refine ser356_basis_ext Uₗ c ((L.ev r).comp p) (q.comp (ser356_coord Uₗ c 0)) ?_ b
  intro μ x
  let z := initMap Uₗ a x * newtonAt Uₗ (a + 1) c.castSucc (Fin.last (a + 1)) μ
  change L.ev r (pureB M ℓ (a + 1) r z v) = pureB M ℓ a r (ser356_coord Uₗ c 0 z) v
  dsimp only [z]
  rw [L.ev_spec, ser356_coord_term]
  split
  · next h =>
      rw [Exps.deg_def, Finset.sum_eq_zero_iff] at h
      have he : μ = 0 := DFunLike.ext _ _ fun i => h i (Finset.mem_univ i)
      rw [he, Finsupp.single_eq_same]
  · next h =>
      have hn : (0 : Nₗ) ≠ μ := fun he => h (he ▸ Exps.deg_zero _)
      rw [Finsupp.single_eq_of_ne hn, ser356_pure_zero]

private theorem ser356_jet (L : LastOps M ℓ a c) (ν : Nₗ) (r : ℕ+) :
    ∃ s : ℕ+, ∃ h : r ≤ s, ∃ T : powModule M ℓ (a + 1) s →+ powModule M ℓ a r,
      (∀ y, lastJet L ν y r = T (y s)) ∧
      ∀ b v, T (pureB M ℓ (a + 1) s b v) =
        pureB M ℓ a r (scalarB Uₗ a ν.b * ser356_coord Uₗ c ν b) (systemTrans M ℓ h v) := by
  let V := ∀ t, powModule M ℓ (a + 1) t
  let d : Iₗ → Function.End V := fun i z t => L.diff i t (z (t + 1))
  let P (f : Function.End V) (κ : Nₗ) :=
    ∃ s : ℕ+, ∃ h : r ≤ s, ∃ T : powModule M ℓ (a + 1) s →+ powModule M ℓ a r,
      (∀ y : V, L.ev r (f y r) = T (y s)) ∧
      ∀ b v, T (pureB M ℓ (a + 1) s b v) =
        pureB M ℓ a r (scalarB Uₗ a κ.b * ser356_coord Uₗ c κ b) (systemTrans M ℓ h v)
  refine ser356_iterate d P ?_ ?_ ν
  · refine ⟨r, le_rfl, L.ev r, fun _ => rfl, fun b v => ?_⟩
    have hb : (0 : Nₗ).b = 1 := by simp [Exps.b_def, Exps.zero_apply, bScalar]
    have hv : systemTrans M ℓ (le_refl r) v = v :=
      congrArg (fun k => k.hom v) (M.map_id (Opposite.op (⟨ℓ, r⟩ : Chart R)))
    rw [hb, map_one, one_mul, hv, ser356_eval_pure]
  · intro f κ i hf
    obtain ⟨s, h, T, hT, hTv⟩ := hf
    have k : s ≤ s + 1 := Nat.le_succ s.val
    refine ⟨s + 1, h.trans k, T.comp (L.diff i s), fun y => hT (d i y), fun b v => ?_⟩
    have he := hTv (ser356_D Uₗ a i b) (systemTrans M ℓ k v)
    rw [ser356_system_comp, ser356_step] at he
    exact (congrArg T (L.diff_spec i s b v)).trans he

open scoped Classical in
private theorem ser356_jet_term (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (ν : Nₗ) {r s : ℕ+} (h : r ≤ s) (T : powModule M ℓ (a + 1) s →+ powModule M ℓ a r)
    (hT : ∀ b v, T (pureB M ℓ (a + 1) s b v) =
      pureB M ℓ a r (scalarB Uₗ a ν.b * ser356_coord Uₗ c ν b) (systemTrans M ℓ h v))
    (μ : Nₗ) (x : powModule M ℓ a s) :
    T (ser356_term L s μ x) = if ν = μ then powScalar ℓ a r ν.b
      (sw340_r39_powTransAdd ℓ hM a h x) else 0 := by
  classical
  induction x using ser356_induction with
  | hp b v =>
    rw [ser356_term_pure, hT, ser356_coord_term]
    split
    · next he =>
        subst μ
        rw [Finsupp.single_eq_same, ser356_pure_trans]
        exact (ser356_pure_mul r _ _ _).symm
    · next he => rw [Finsupp.single_eq_of_ne he, mul_zero, ser356_pure_zero]
  | ha x z hx hz =>
    rw [map_add, map_add, hx, hz]
    split
    · rw [map_add]
      exact (smul_add (ser356_res ℓ a r (scalarB Uₗ a ν.b)) _ _).symm
    · rw [add_zero]

end

/-- Paper: Complete Lemma I.2.2.2.2, equation (I.2.2.2.6), p. 59. `ν` Jackson differentiations
in the last position followed by restriction to equal positions give `b_ν v_ν`. -/
theorem last_extract (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (v : Nₗ → ∀ r, powModule M ℓ a r) (hv : ∀ ν, powCompat ℓ hM a (v ν))
    (y : ∀ r, powModule M ℓ (a + 1) r) (hy : powCompat ℓ hM (a + 1) y)
    (he : LastExpansion L v y) (ν : Nₗ) (r : ℕ+) :
    lastJet L ν y r = powScalar ℓ a r ν.b (v ν r) := by
  classical
  -- The jet reads just one precision, so compatibility of the coefficients suffices.
  clear hy
  obtain ⟨s, h, T, hT, ht⟩ := ser356_jet L ν r
  obtain ⟨t, hsum⟩ := he s
  have hs : y s = ∑ μ ∈ insert ν t, ser356_term L s μ (v μ s) := hsum _ (Finset.subset_insert _ _)
  rw [hT, hs, map_sum]
  simp only [ser356_jet_term hM L ν h T ht, Finset.sum_ite_eq, Finset.mem_insert_self, ite_true]
  exact congrArg (powScalar ℓ a r ν.b) (hv ν h).symm

section

private theorem sw340_r39_lastExpansion_eq (L : LastOps M ℓ a c)
    (v : Nₗ → ∀ r, powModule M ℓ a r) {y z : ∀ r, powModule M ℓ (a + 1) r}
    (hy : LastExpansion L v y) (hz : LastExpansion L v z) : y = z := by
  classical
  funext r
  obtain ⟨s, hs⟩ := hy r
  obtain ⟨t, ht⟩ := hz r
  exact (hs (s ∪ t) Finset.subset_union_left).trans (ht (s ∪ t) Finset.subset_union_right).symm

private theorem sw340_r39_lastExpansion_compat (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (v : Nₗ → ∀ r, powModule M ℓ a r) (y : ∀ r, powModule M ℓ (a + 1) r)
    (hv : LastAdmissible hM a v) (h : LastExpansion L v y) : powCompat ℓ hM (a + 1) y := by
  obtain ⟨z, hz, he⟩ := last_sum hM L v hv
  exact (sw340_r39_lastExpansion_eq L v h he).symm ▸ hz

private theorem sw340_r39_lastJet_continuous (L : LastOps M ℓ a c) (ν : Nₗ) (r : ℕ+) :
    ∃ s : ℕ+, ∀ y z : ∀ r, powModule M ℓ (a + 1) r, y s = z s →
      lastJet L ν y r = lastJet L ν z r := by
  let V := ∀ s, powModule M ℓ (a + 1) s
  let d : Iₗ → Function.End V := fun i y s => L.diff i s (y (s + 1))
  let good (f : Function.End V) := ∀ r : ℕ+, ∃ s : ℕ+, ∀ y z : V, y s = z s → f y r = f z r
  have hone : good 1 := fun r => ⟨r, fun _ _ h => h⟩
  have hmul (f g : Function.End V) (hf : good f) (hg : good g) : good (f * g) := by
    intro r
    obtain ⟨s, hs⟩ := hf r
    obtain ⟨t, ht⟩ := hg s
    exact ⟨t, fun y z h => hs (g y) (g z) (ht y z h)⟩
  have hd (i : Iₗ) : good (d i) :=
    fun r => ⟨r + 1, fun _ _ h => congrArg (L.diff i r) h⟩
  have hpow (i : Iₗ) (j : ℕ) : good (d i ^ j) := by
    induction j with
    | zero => simpa only [pow_zero] using hone
    | succ j ih => simpa only [pow_succ] using hmul _ _ ih (hd i)
  let l := List.ofFn fun i => d i ^ ν i
  have hl : ∀ f ∈ l, good f := by
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact hpow i (ν i)
  obtain ⟨s, hs⟩ := (List.prod_induction good hmul hone hl) r
  exact ⟨s, fun y z h => congrArg (L.ev r) (hs y z h)⟩

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. "The coefficients are continuous functions of the
section", on any diagonal: the coefficient `v_ν` at level `r` is determined by the section
modulo some `s`. -/
theorem last_continuous (hM : TowerAt M ℓ) (L : LastOps M ℓ a c) (ν : Nₗ) (r : ℕ+) :
    ∃ s, ∀ v w y z, LastAdmissible hM a v → LastAdmissible hM a w →
      LastExpansion L v y → LastExpansion L w z → y s = z s → v ν r = w ν r := by
  obtain ⟨s, hs⟩ := sw340_r39_b_division ℓ hM a ν r
  obtain ⟨t, ht⟩ := sw340_r39_lastJet_continuous L ν s
  refine ⟨t, fun v w y z hv hw hy hz he => hs (v ν) (w ν) (hv.1 ν) (hw.1 ν) ?_⟩
  have hy' : powCompat ℓ hM (a + 1) y := sw340_r39_lastExpansion_compat hM L v y hv hy
  have hz' : powCompat ℓ hM (a + 1) z := sw340_r39_lastExpansion_compat hM L w z hw hz
  exact (last_extract hM L v hv.1 y hy' hy ν s).symm.trans
    ((ht y z he).trans (last_extract hM L w hw.1 z hz' hz ν s))

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. "In particular the values of these derivatives at
equal positions determine a section. This holds also on adding a last position to any simplex." -/
theorem last_ext (hM : TowerAt M ℓ) (L : LastOps M ℓ a c)
    (y z : ∀ r, powModule M ℓ (a + 1) r)
    (hy : powCompat ℓ hM (a + 1) y) (hz : powCompat ℓ hM (a + 1) z)
    (he : ∀ ν r, lastJet L ν y r = lastJet L ν z r) : y = z := by
  classical
  obtain ⟨v, ⟨hv, hve⟩, _⟩ := last_series hM L y hy
  obtain ⟨w, ⟨hw, hwe⟩, _⟩ := last_series hM L z hz
  have hcoef : v = w := by
    funext ν r
    obtain ⟨s, hs⟩ := sw340_r39_b_division ℓ hM a ν r
    exact hs (v ν) (w ν) (hv.1 ν) (hw.1 ν)
      ((last_extract hM L v hv.1 y hy hve ν s).symm.trans
        ((he ν s).trans (last_extract hM L w hw.1 z hz hwe ν s)))
  subst w
  exact sw340_r39_lastExpansion_eq L v hve hwe

end HigherDiagonals

section

private theorem sw340_r39_tensor_unit_bijective {A : Type} [CommRing A]
    (f : A →+* A) (hf : f = RingHom.id A) (P : ModuleCat.{0} A) :
    Function.Bijective (sw340_r39_tensor_unit f (P := P)) := by
  subst f
  let e := (ModuleCat.extendScalarsId A).app P
  have he : sw340_r39_tensor_unit (RingHom.id A) (P := P) = e.inv.hom :=
    funext fun x => (ModuleCat.extendScalarsId_inv_app_apply P x).symm
  rw [he]
  exact e.symm.toLinearEquiv.bijective

private theorem sw340_r39_powUnit_zero_bijective (r : ℕ+) :
    Function.Bijective (powUnit M ℓ 0 r) := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let f := B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
  have hf : f = 𝟙 (B.obj ⦋0⦌) := by
    simp only [f, SimplexCategory.const_eq_id, B.map_id]
  exact sw340_r39_tensor_unit_bijective f.hom (congrArg CommRingCat.Hom.hom hf)
    (systemModule M ℓ r)

private def sw340_r39_lift_series (v : Exps ℓ.generators.val.card → Mlim M ℓ) :
    Exps ℓ.generators.val.card → ∀ r, powModule M ℓ 0 r := fun ν r => powUnit M ℓ 0 r ((v ν).1 r)

private theorem sw340_r39_lift_series_iff (hM : TowerAt M ℓ)
    (v : Exps ℓ.generators.val.card → Mlim M ℓ) :
    LastAdmissible hM 0 (sw340_r39_lift_series ℓ v) ↔ SeriesCondition ℓ v := by
  constructor
  · intro hv r
    obtain ⟨N, hN⟩ := hv.2 r
    refine ⟨N, fun ν hν => ?_⟩
    obtain ⟨z, hz⟩ := hN ν hν
    obtain ⟨w, rfl⟩ := (sw340_r39_powUnit_zero_bijective (M := M) ℓ r).2 z
    refine ⟨w, (sw340_r39_powUnit_zero_bijective (M := M) ℓ r).1 ?_⟩
    exact hz.trans (sw340_r39_powUnit_smul ℓ 0 r (dScalar r.val) w).symm
  · intro hv
    refine ⟨fun ν r s h => ?_, fun r => ?_⟩
    · exact (congrArg (powUnit M ℓ 0 r) ((v ν).2 h)).trans
        (sw340_r39_powTrans_unit ℓ hM 0 h ((v ν).1 s)).symm
    · obtain ⟨N, hN⟩ := (SeriesCondition_def ℓ v).mp hv r
      refine ⟨N, fun ν hν => ?_⟩
      obtain ⟨w, hw⟩ := hN ν hν
      exact ⟨powUnit M ℓ 0 r w, (congrArg (powUnit M ℓ 0 r) hw).trans
        (sw340_r39_powUnit_smul ℓ 0 r (dScalar r.val) w)⟩

private theorem sw340_r39_lift_series_term (L : LastOps M ℓ 0 0)
    (v : Exps ℓ.generators.val.card → Mlim M ℓ) (r : ℕ+) (ν : Exps ℓ.generators.val.card) :
    lastTerm L r ν (sw340_r39_lift_series ℓ v ν r) = newtonTerm ℓ ν r ((v ν).1 r) := by
  have hp (a : ℕ) (w : systemModule M ℓ r) : pureB M ℓ a r 1 w = powUnit M ℓ a r w := by
    let X : Index R := ⟨⟨ℓ, r⟩, ⦋a⦌⟩
    let B := (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌
    let P : ModuleCat B := powModule M ℓ a r
    let w' : P := powUnit M ℓ a r w
    have h1 : (1 : B) • w' = w' := one_smul B w'
    exact (congrArg (fun t : B => t • w') ((Ideal.Quotient.mk
      (X.presentation.fractional.G r.val)).map_one)).trans h1
  have hi : L.inc r (powUnit M ℓ 0 r ((v ν).1 r)) = powUnit M ℓ 1 r ((v ν).1 r) := by
    rw [← hp 0, L.inc_spec, map_one, hp]
  exact congrArg (fun w : powModule M ℓ 1 r =>
    (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌ from
      Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonB (labelPresentation ℓ) ν)) • w) hi

private theorem sw340_r39_lift_series_expansion (L : LastOps M ℓ 0 0)
    (v : Exps ℓ.generators.val.card → Mlim M ℓ) (y : ∀ r, powModule M ℓ 1 r)
    (hv : SeriesCondition ℓ v) :
    LastExpansion L (sw340_r39_lift_series ℓ v) y ↔ ∀ r, y r = seriesAt ℓ v r := by
  classical
  have hf (r : ℕ+) := seriesAt_finite ℓ v hv r
  have he (r : ℕ+) (t : Finset (Exps ℓ.generators.val.card)) (ht : (hf r).toFinset ⊆ t) :
      seriesAt ℓ v r = ∑ ν ∈ t, lastTerm L r ν (sw340_r39_lift_series ℓ v ν r) := by
    unfold seriesAt
    simp only [sw340_r39_lift_series_term]
    exact finsum_eq_sum_of_support_subset _ (fun ν hν => ht ((Set.Finite.mem_toFinset _).mpr hν))
  constructor
  · intro h r
    obtain ⟨s, hs⟩ := h r
    exact (hs (s ∪ (hf r).toFinset) Finset.subset_union_left).trans
      (he r _ Finset.subset_union_right).symm
  · intro h r
    exact ⟨(hf r).toFinset, fun t ht => (h r).trans (he r t ht)⟩

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. "The coefficients are continuous functions of the
section": the coefficient `v_ν` modulo `r` is determined by the section modulo some `s`. -/
theorem series_coefficient_continuous (hM : TowerAt M ℓ) (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ v w : Exps ℓ.generators.val.card → Mlim M ℓ,
      SeriesCondition ℓ v → SeriesCondition ℓ w → seriesAt ℓ v s = seriesAt ℓ w s →
        (v ν).1 r = (w ν).1 r := by
  obtain ⟨L⟩ := lastOps_exists (M := M) (ℓ := ℓ) 0 0
  obtain ⟨s, hs⟩ := last_continuous hM L ν r
  refine ⟨s, fun v w hv hw he => (sw340_r39_powUnit_zero_bijective (M := M) ℓ r).1 ?_⟩
  exact hs (sw340_r39_lift_series ℓ v) (sw340_r39_lift_series ℓ w) (seriesAt ℓ v) (seriesAt ℓ w)
    ((sw340_r39_lift_series_iff ℓ hM v).mpr hv) ((sw340_r39_lift_series_iff ℓ hM w).mpr hw)
    ((sw340_r39_lift_series_expansion ℓ L v _ hv).mpr (fun _ => rfl))
    ((sw340_r39_lift_series_expansion ℓ L w _ hw).mpr (fun _ => rfl)) he

section

private theorem sw340_r39_lift_series_injective :
    Function.Injective (sw340_r39_lift_series (M := M) ℓ) := by
  intro v w h
  funext ν
  apply Subtype.ext
  funext r
  exact (sw340_r39_powUnit_zero_bijective (M := M) ℓ r).1
    (congrArg (fun f => f ν r) h)

private theorem sw340_r39_lift_series_surjective (hM : TowerAt M ℓ)
    (w : Exps ℓ.generators.val.card → ∀ r, powModule M ℓ 0 r)
    (hw : ∀ ν, powCompat ℓ hM 0 (w ν)) :
    ∃ v, sw340_r39_lift_series ℓ v = w := by
  classical
  choose p hp using fun ν r => (sw340_r39_powUnit_zero_bijective (M := M) ℓ r).2 (w ν r)
  have hc (ν : Exps ℓ.generators.val.card) : systemCompat M ℓ (p ν) := by
    intro r s h
    apply (sw340_r39_powUnit_zero_bijective (M := M) ℓ r).1
    exact (hp ν r).trans ((hw ν h).trans ((congrArg (powTrans ℓ hM 0 h) (hp ν s).symm).trans
      (sw340_r39_powTrans_unit ℓ hM 0 h (p ν s))))
  exact ⟨fun ν => ⟨p ν, hc ν⟩, funext fun ν => funext fun r => hp ν r⟩

end

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. A section of `M^{(1)}` has a unique expansion
`∑_ν N_ν(X, Y) v_ν` with `v_ν ∈ M` subject to the condition on the coefficients. -/
theorem series_unique_expansion (hM : TowerAt M ℓ)
    (y : ∀ r : ℕ+, powModule M ℓ 1 r) (hy : powCompat ℓ hM 1 y) :
    ∃! v : Exps ℓ.generators.val.card → Mlim M ℓ,
      SeriesCondition ℓ v ∧ ∀ r : ℕ+, y r = seriesAt ℓ v r := by
  obtain ⟨L⟩ := lastOps_exists (M := M) (ℓ := ℓ) 0 0
  obtain ⟨w, ⟨hw, hwe⟩, huniq⟩ := last_series hM L y hy
  obtain ⟨v, hv⟩ := sw340_r39_lift_series_surjective ℓ hM w hw.1
  have hva : SeriesCondition ℓ v := (sw340_r39_lift_series_iff ℓ hM v).mp (hv.symm ▸ hw)
  have hve : LastExpansion L (sw340_r39_lift_series ℓ v) y := hv.symm ▸ hwe
  refine ⟨v, ⟨hva, (sw340_r39_lift_series_expansion ℓ L v y hva).mp hve⟩, ?_⟩
  rintro u ⟨hu, hue⟩
  apply sw340_r39_lift_series_injective ℓ
  exact (huniq (sw340_r39_lift_series ℓ u) ⟨(sw340_r39_lift_series_iff ℓ hM u).mpr hu,
    (sw340_r39_lift_series_expansion ℓ L u y hu).mpr hue⟩).trans hv.symm

/-! ### The Jackson derivative of the divided differences -/

/-- Paper: Complete Equation (I.2.2.2.7), p. 59. The ratio `b_j / b_{j-1}`:
the product of the `t_m` over the divisors `m ≥ 2` of `j` with two distinct prime divisors. -/
@[expose] def bRatio (j : ℕ) : S :=
  ∏ m ∈ (Nat.divisors j).filter (fun m => 2 ≤ m ∧ ¬ IsPrimePow m), tm m

theorem bRatio_def (j : ℕ) : bRatio j =
    ∏ m ∈ (Nat.divisors j).filter (fun m => 2 ≤ m ∧ ¬ IsPrimePow m), tm m := rfl

/-- Paper: Complete Equation (I.2.2.2.7), p. 59. `b_{j+1} = b_j · (b_{j+1}/b_j)`. -/
theorem bScalar_succ (j : ℕ) : bScalar (j + 1) = bScalar j * bRatio (j + 1) := by
  classical
  set F := (Finset.Icc 2 (j + 1)).filter (fun m => ¬ IsPrimePow m) with hF
  have h1 : bScalar j = ∏ m ∈ F, tm m ^ (j / m) := by
    unfold bScalar
    apply Finset.prod_subset
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, hF] at hm ⊢
      exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
    · intro m hm hn
      simp only [Finset.mem_filter, Finset.mem_Icc, hF] at hm hn
      have : j < m := by
        by_contra hc
        exact hn ⟨⟨hm.1.1, by omega⟩, hm.2⟩
      rw [Nat.div_eq_of_lt this, pow_zero]
  have h2 : bScalar (j + 1) = ∏ m ∈ F, tm m ^ (j / m) * (if m ∣ j + 1 then tm m else 1) := by
    unfold bScalar
    apply Finset.prod_congr rfl
    intro m _
    rw [Nat.succ_div]
    split_ifs <;> simp [pow_succ]
  rw [h2, Finset.prod_mul_distrib, ← h1]
  congr 1
  rw [← Finset.prod_filter]
  unfold bRatio
  apply Finset.prod_congr
  · ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, hF]
    constructor
    · rintro ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩
      exact ⟨⟨h5, by omega⟩, h2, h4⟩
    · rintro ⟨⟨h5, _⟩, h2, h4⟩
      exact ⟨⟨⟨h2, Nat.le_of_dvd (by omega) h5⟩, h4⟩, h5⟩
  · intros; rfl

/-- The multi-index `ν − e_i` (truncated at zero in the `i`-th entry). -/
@[expose] def Exps.dec {n : ℕ} (ν : Exps n) (i : Fin n) : Exps n :=
  (Finsupp.update (ν : Fin n →₀ ℕ) i (ν i - 1) : Fin n →₀ ℕ)

theorem Exps.dec_apply {n : ℕ} (ν : Exps n) (i j : Fin n) :
    ν.dec i j = if j = i then ν i - 1 else ν j := by
  have key : ∀ f : Fin n →₀ ℕ, (Finsupp.update f i (f i - 1)) j = if j = i then f i - 1 else f j := by
    intro f
    rw [Finsupp.update_apply]
  exact key ν

section CrysBJackson

variable {e : ℕ} {Rg : Type} [CommRing Rg] [Algebra S Rg] (U : ToricPresentation e Rg)

private theorem crysB_jackson_X_ne {n : ℕ} (i j : Fin n) (hj : j ≠ i) :
    jacksonPolynomial i (MvPolynomial.X j : P[n]) = 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hne : (MvPolynomial.C h * MvPolynomial.X i : P[n]) ≠ 0 :=
    mul_ne_zero (fun he => hh ((MvPolynomial.C_injective _ _) (he.trans (map_zero _).symm)))
      (MvPolynomial.X_ne_zero i)
  apply mul_left_cancel₀ hne
  rw [mul_zero, jacksonPolynomial_difference]
  simp only [jacksonShift, MvPolynomial.aeval_X, hj, ite_false, sub_self]

private theorem crysB_jackson_X_self {n : ℕ} (a : Fin n) :
    jacksonPolynomial a (MvPolynomial.X a : P[n]) = 1 := by
  have := jacksonPolynomial_X_pow a 1
  simpa [qInt_eq_sum] using this

private theorem crysB_jackson_shift {n : ℕ} (a : Fin n) (x : P[n]) :
    jacksonShift a x = x + MvPolynomial.C h * MvPolynomial.X a * jacksonPolynomial a x := by
  rw [jacksonPolynomial_difference]; ring

private theorem crysB_jackson_factor {n : ℕ} (a b : Fin n) (hab : b ≠ a) (m : ℕ) :
    jacksonPolynomial a (MvPolynomial.X a - MvPolynomial.C (Polynomial.X ^ m) *
      MvPolynomial.X b : P[n]) = 1 := by
  rw [map_sub, MvPolynomial.C_mul', map_smul, crysB_jackson_X_ne _ _ hab, crysB_jackson_X_self,
    smul_zero, sub_zero]

private theorem crysB_jackson_prod {n : ℕ} (a b : Fin n) (hab : b ≠ a) (m : ℕ) :
    jacksonPolynomial a (∏ l ∈ Finset.range m,
      (MvPolynomial.X a - MvPolynomial.C (Polynomial.X ^ l) * MvPolynomial.X b : P[n])) =
    MvPolynomial.C (qInt m) * ∏ l ∈ Finset.range (m - 1),
      (MvPolynomial.X a - MvPolynomial.C (Polynomial.X ^ l) * MvPolynomial.X b : P[n]) := by
  induction m with
  | zero =>
    have h0 : qInt 0 = 0 := by simp [qInt_eq_sum]
    have h1 := polynomial_C a (1 : S)
    simp only [map_one] at h1
    simp [h0, h1]
  | succ m ih =>
    rw [Finset.prod_range_succ, jacksonPolynomial_mul, crysB_jackson_shift,
      crysB_jackson_factor a b hab, ih]
    rcases m with _ | k
    · have h0 : qInt 0 = 0 := by simp [qInt_eq_sum]
      have h1 : qInt 1 = 1 := by simp [qInt_eq_sum]
      simp [h0, h1]
    · have hq : qInt (k + 1) * h = Polynomial.X ^ (k + 1) - 1 := by
        rw [qInt_eq_sum, ← TauCeti.QCrys.qInteger_eq_sum, h, TauCeti.QCrys.qInteger_mul_sub_one]
      have hpow : (MvPolynomial.C (Polynomial.X ^ (k + 1)) : P[n]) =
          MvPolynomial.C Polynomial.X * MvPolynomial.C (Polynomial.X ^ k) := by
        rw [pow_succ, map_mul, mul_comm]
      have hq' : MvPolynomial.C (qInt (k + 1)) * (MvPolynomial.C (Polynomial.X) - 1) =
          (MvPolynomial.C Polynomial.X : P[n]) * MvPolynomial.C (Polynomial.X ^ k) - 1 := by
        have := congrArg (MvPolynomial.C (σ := Fin n)) hq
        rw [← hpow]
        simpa [h, map_mul, map_sub] using this
      have h2 : qInt (k + 2) = qInt (k + 1) + Polynomial.X ^ (k + 1) := by
        rw [qInt_eq_sum, qInt_eq_sum, Finset.sum_range_succ]
      have hh : (MvPolynomial.C h : P[n]) = MvPolynomial.C Polynomial.X - 1 := by
        simp [h]
      simp only [Nat.add_sub_cancel, Finset.prod_range_succ, h2, hh, map_add, hpow]
      linear_combination (Finset.prod (Finset.range k) (fun l => (MvPolynomial.X a -
        MvPolynomial.C (Polynomial.X ^ l) * MvPolynomial.X b : P[n])) * (MvPolynomial.X a -
        MvPolynomial.C (Polynomial.X ^ k) * MvPolynomial.X b)) * hq'

private theorem crysB_frac_zero_mul {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (V : ToricPresentation n T) (i : Fin n) (x y : Ambient.Bf (Presentation.toAmbient
      (ToricPresentation.toPresentation V)) (Presentation.J (ToricPresentation.toPresentation V)))
    (hx : fractionPartial V i x = 0) (hy : fractionPartial V i y = 0) :
    fractionPartial V i (x * y) = 0 := by
  rw [fractionPartial_mul, hx, hy]
  simp only [zero_mul, mul_zero, add_zero]

private theorem crysB_frac_zero_of_coeff {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (V : ToricPresentation n T) (i : Fin n) (x : P[n]) (hx : jacksonPolynomial i x = 0) :
    fractionPartial V i (algebraMap P[n] _ x) = 0 := by
  rw [fractionPartial_coeff, hx, map_zero]

private theorem crysB_numerator_zero (i : Fin e) (ν : Exps e) (hν : ν i = 0) :
    fractionPartial (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i))
      (newtonNumeratorAt U 1 0 1 ν) = 0 := by
  unfold newtonNumeratorAt
  refine Finset.prod_induction _
    (fun x => fractionPartial (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i)) x = 0)
    (fun x y hx hy => crysB_frac_zero_mul _ _ x y hx hy)
    (by simpa only [map_one] using crysB_frac_zero_of_coeff (U.blocks 1) _ 1
          (by simpa only [map_one] using polynomial_C _ (1 : S))) ?_
  intro v _
  refine Finset.prod_induction _
    (fun x => fractionPartial (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i)) x = 0)
    (fun x y hx hy => crysB_frac_zero_mul _ _ x y hx hy)
    (by simpa only [map_one] using crysB_frac_zero_of_coeff (U.blocks 1) _ 1
          (by simpa only [map_one] using polynomial_C _ (1 : S))) ?_
  intro l hl
  have hvi : v ≠ i := by
    rintro rfl
    simp [hν] at hl
  have hfac : varB U 1 1 v - scalarB U 1 (Polynomial.X ^ l) * varB U 1 0 v =
      algebraMap P[(1 + 1) * e] (BV U 1)
        (MvPolynomial.X (finProdFinEquiv ((1 : Fin (1 + 1)), v)) -
          MvPolynomial.C (Polynomial.X ^ l) * MvPolynomial.X (finProdFinEquiv ((0 : Fin (1 + 1)), v))) := by
    simp only [varB, scalarB, map_sub, map_mul, RingHom.comp_apply]
    rfl
  rw [hfac]
  apply crysB_frac_zero_of_coeff
  rw [map_sub, MvPolynomial.C_mul', map_smul,
    crysB_jackson_X_ne _ _ (fun hc => hvi (Prod.mk.inj (finProdFinEquiv.injective hc)).2),
    crysB_jackson_X_ne _ _ (fun hc => by
      have := (Prod.mk.inj (finProdFinEquiv.injective hc)).1
      exact absurd this (by decide))]
  simp

private theorem crysB_scalar_cancel (ν : Exps e) (x : BV U 1)
    (hx : scalarB U 1 ν.c * x = 0) : x = 0 := by
  obtain ⟨N, hN, huniq⟩ := exists_unique_newtonAt U 1 0 1 (by decide) ν
  have h1 : N + x = N := huniq (N + x) (by
    show scalarB U 1 ν.c * (N + x) = _
    rw [mul_add, hN, hx, add_zero])
  exact add_eq_left.mp h1

private theorem crysB_scalar_frac_zero (i : Fin e) (s : S) :
    fractionPartial (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i)) (scalarB U 1 s) = 0 :=
  crysB_frac_zero_of_coeff (U.blocks 1) _ (algebraMap S P[(1 + 1) * e] s) (polynomial_C _ s)

private theorem crysB_newtonB_frac_zero (i : Fin e) (ν : Exps e) (hν : ν i = 0) :
    fractionPartial (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i)) (newtonB U ν) = 0 := by
  apply crysB_scalar_cancel U ν
  have hspec : scalarB U 1 ν.c * newtonB U ν = newtonNumeratorAt U 1 0 1 ν :=
    newtonAt_spec U 1 0 1 (by decide) ν
  have h0 := crysB_numerator_zero U i ν hν
  have hm := fractionPartial_mul (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i))
    (scalarB U 1 ν.c) (newtonB U ν)
  have h1 := hm.symm.trans ((congrArg (fractionPartial (U.blocks 1)
    (finProdFinEquiv ((1 : Fin (1 + 1)), i))) hspec).trans h0)
  rw [crysB_scalar_frac_zero] at h1
  erw [zero_mul] at h1
  simp only [zero_add, mul_zero] at h1
  erw [add_zero] at h1
  exact h1

private theorem crysB_assembly {B : Type*} [CommRing B] (cn c1 bn b1 R qn d1 Q P N' DN : B)
    (hcn : cn * bn = qn * d1) (hc1 : c1 * b1 = d1)
    (E1 : cn * R * DN = Q * (qn * P)) (E2 : c1 * R * N' = Q * P) :
    (cn * R) * ((c1 * R) * (b1 * DN - bn * N')) = 0 := by
  linear_combination (c1 * b1 * R) * E1 - (cn * bn * R) * E2 + (R * Q * P * qn) * hc1
    - (R * Q * P) * hcn

private theorem crysB_d_succ (n : ℕ) (hn : 0 < n) : dScalar n = qInt n * dScalar (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold dScalar
  rw [d_eq_prod, d_eq_prod, Finset.prod_range_succ, mul_comm]
  rfl

private theorem crysB_cScalar_zero : cScalar 0 = 1 := by
  simp [cScalar]

private theorem crysB_exps_prod_erase {n : ℕ} (f : ℕ → S) (ν : Exps n) (i : Fin n) :
    ∏ j, f (ν j) = f (ν i) * ∏ j ∈ Finset.univ.erase i, f (ν j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => f (ν j)) (Finset.mem_univ i)).symm

private theorem crysB_exps_c_dec {n : ℕ} (ν : Exps n) (i : Fin n) :
    ν.c = cScalar (ν i) * ∏ j ∈ Finset.univ.erase i, cScalar (ν j) ∧
    (ν.dec i).c = cScalar (ν i - 1) * ∏ j ∈ Finset.univ.erase i, cScalar (ν j) := by
  refine ⟨crysB_exps_prod_erase cScalar ν i, ?_⟩
  unfold Exps.c
  rw [crysB_exps_prod_erase cScalar (ν.dec i) i]
  congr 1
  · rw [Exps.dec_apply]; simp
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Exps.dec_apply]; simp [Finset.ne_of_mem_erase hj]

section CrysBBV

private def crysB_D (i : Fin e) (x : BV U 1) : BV U 1 :=
  fractionPartial (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i)) x

private theorem crysB_D_mul (i : Fin e) (x y : BV U 1) :
    crysB_D U i (x * y) = crysB_D U i x * y + (x + algebraMap P[(1 + 1) * e] (BV U 1)
      (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((1 : Fin (1 + 1)), i))) *
        crysB_D U i x) * crysB_D U i y :=
  fractionPartial_mul (U.blocks 1) _ x y

private theorem crysB_D_coeff (i : Fin e) (x : P[(1 + 1) * e]) :
    crysB_D U i (algebraMap P[(1 + 1) * e] (BV U 1) x) = algebraMap P[(1 + 1) * e] (BV U 1)
      (jacksonPolynomial (finProdFinEquiv ((1 : Fin (1 + 1)), i)) x) :=
  fractionPartial_coeff (U.blocks 1) _ x

private theorem crysB_D_scalar (i : Fin e) (s : S) : crysB_D U i (scalarB U 1 s) = 0 := by
  have h1 := crysB_D_coeff U i (algebraMap S P[(1 + 1) * e] s)
  have h2 : jacksonPolynomial (finProdFinEquiv ((1 : Fin (1 + 1)), i))
      (algebraMap S P[(1 + 1) * e] s) = 0 := polynomial_C _ s
  rw [h2, map_zero] at h1
  exact h1

private theorem crysB_D_scalar_mul (i : Fin e) (s : S) (x : BV U 1) :
    crysB_D U i (scalarB U 1 s * x) = scalarB U 1 s * crysB_D U i x := by
  rw [crysB_D_mul, crysB_D_scalar]
  simp only [zero_mul, zero_add, mul_zero, add_zero]

private theorem crysB_D_zero_mul (i : Fin e) (x y : BV U 1) (hx : crysB_D U i x = 0) :
    crysB_D U i (x * y) = x * crysB_D U i y := by
  rw [crysB_D_mul, hx]
  simp only [zero_mul, zero_add, mul_zero, add_zero]

private theorem crysB_factor (v : Fin e) (l : ℕ) :
    varB U 1 1 v - scalarB U 1 (Polynomial.X ^ l) * varB U 1 0 v =
      algebraMap P[(1 + 1) * e] (BV U 1)
        (MvPolynomial.X (finProdFinEquiv ((1 : Fin (1 + 1)), v)) -
          MvPolynomial.C (Polynomial.X ^ l) *
            MvPolynomial.X (finProdFinEquiv ((0 : Fin (1 + 1)), v))) := by
  simp only [varB, scalarB, map_sub, map_mul, RingHom.comp_apply]
  rfl

/-- The factor `∏_{l<m}(Y_i − q^l X_i)`. -/
private def crysB_Pn (i : Fin e) (m : ℕ) : BV U 1 :=
  ∏ l ∈ Finset.range m, (varB U 1 1 i - scalarB U 1 (Polynomial.X ^ l) * varB U 1 0 i)

/-- The product of the factors in the variables other than `i`. -/
private def crysB_Q (i : Fin e) (ν : Exps e) : BV U 1 :=
  ∏ v ∈ Finset.univ.erase i, ∏ l ∈ Finset.range (ν v),
    (varB U 1 1 v - scalarB U 1 (Polynomial.X ^ l) * varB U 1 0 v)

private theorem crysB_Pn_eq (i : Fin e) (m : ℕ) :
    crysB_Pn U i m = algebraMap P[(1 + 1) * e] (BV U 1)
      (∏ l ∈ Finset.range m, (MvPolynomial.X (finProdFinEquiv ((1 : Fin (1 + 1)), i)) -
        MvPolynomial.C (Polynomial.X ^ l) *
          MvPolynomial.X (finProdFinEquiv ((0 : Fin (1 + 1)), i)) : P[(1 + 1) * e])) := by
  unfold crysB_Pn
  rw [map_prod]
  exact Finset.prod_congr rfl fun l _ => crysB_factor U i l

private theorem crysB_D_Pn (i : Fin e) (m : ℕ) :
    crysB_D U i (crysB_Pn U i m) = scalarB U 1 (qInt m) * crysB_Pn U i (m - 1) := by
  have hab : finProdFinEquiv ((0 : Fin (1 + 1)), i) ≠ finProdFinEquiv ((1 : Fin (1 + 1)), i) :=
    fun hc => absurd (Prod.mk.inj (finProdFinEquiv.injective hc)).1 (by decide)
  rw [crysB_Pn_eq, crysB_D_coeff, crysB_jackson_prod _ _ hab, map_mul, crysB_Pn_eq]
  rfl

private theorem crysB_D_Q (i : Fin e) (ν : Exps e) : crysB_D U i (crysB_Q U i ν) = 0 := by
  unfold crysB_Q
  refine Finset.prod_induction _ (fun x => crysB_D U i x = 0)
    (fun x y hx hy => by rw [crysB_D_zero_mul U i x y hx, hy, mul_zero])
    (by simpa only [map_one] using crysB_D_scalar U i 1) ?_
  intro v hv
  refine Finset.prod_induction _ (fun x => crysB_D U i x = 0)
    (fun x y hx hy => by rw [crysB_D_zero_mul U i x y hx, hy, mul_zero])
    (by simpa only [map_one] using crysB_D_scalar U i 1) ?_
  intro l _
  have hvi : v ≠ i := Finset.ne_of_mem_erase hv
  rw [crysB_factor U v l, crysB_D_coeff]
  have hne1 : finProdFinEquiv ((1 : Fin (1 + 1)), v) ≠ finProdFinEquiv ((1 : Fin (1 + 1)), i) :=
    fun hc => hvi (Prod.mk.inj (finProdFinEquiv.injective hc)).2
  have hne0 : finProdFinEquiv ((0 : Fin (1 + 1)), v) ≠ finProdFinEquiv ((1 : Fin (1 + 1)), i) :=
    fun hc => absurd (Prod.mk.inj (finProdFinEquiv.injective hc)).1 (by decide)
  rw [map_sub, MvPolynomial.C_mul', map_smul, crysB_jackson_X_ne _ _ hne1,
    crysB_jackson_X_ne _ _ hne0]
  simp

private theorem crysB_num_eq (i : Fin e) (ν : Exps e) :
    newtonNumeratorAt U 1 0 1 ν = crysB_Pn U i (ν i) * crysB_Q U i ν :=
  (Finset.mul_prod_erase Finset.univ (fun v => ∏ l ∈ Finset.range (ν v),
    (varB U 1 1 v - scalarB U 1 (Polynomial.X ^ l) * varB U 1 0 v))
    (Finset.mem_univ i)).symm

private theorem crysB_Q_dec (i : Fin e) (ν : Exps e) : crysB_Q U i (ν.dec i) = crysB_Q U i ν := by
  unfold crysB_Q
  apply Finset.prod_congr rfl
  intro v hv
  rw [Exps.dec_apply]; simp [Finset.ne_of_mem_erase hv]

private theorem crysB_newton_jackson_key (i : Fin e) (ν : Exps e) (hν : 0 < ν i) :
    scalarB U 1 (bScalar (ν i - 1)) * crysB_D U i (newtonB U ν) =
      scalarB U 1 (bScalar (ν i)) * newtonB U (ν.dec i) := by
  obtain ⟨hc, hc'⟩ := crysB_exps_c_dec ν i
  have hspec : scalarB U 1 ν.c * newtonB U ν = newtonNumeratorAt U 1 0 1 ν :=
    newtonAt_spec U 1 0 1 (by decide) ν
  have hspec' : scalarB U 1 (ν.dec i).c * newtonB U (ν.dec i) =
      newtonNumeratorAt U 1 0 1 (ν.dec i) :=
    newtonAt_spec U 1 0 1 (by decide) (ν.dec i)
  have hdec : (ν.dec i) i = ν i - 1 := by rw [Exps.dec_apply]; simp
  have E1 : scalarB U 1 (cScalar (ν i)) * scalarB U 1 (∏ j ∈ Finset.univ.erase i, cScalar (ν j)) *
      crysB_D U i (newtonB U ν) =
      crysB_Q U i ν * (scalarB U 1 (qInt (ν i)) * crysB_Pn U i (ν i - 1)) := by
    rw [← map_mul, ← hc, ← crysB_D_scalar_mul, hspec, crysB_num_eq U i ν, mul_comm,
      crysB_D_zero_mul U i _ _ (crysB_D_Q U i ν), crysB_D_Pn]
  have E2 : scalarB U 1 (cScalar (ν i - 1)) *
      scalarB U 1 (∏ j ∈ Finset.univ.erase i, cScalar (ν j)) * newtonB U (ν.dec i) =
      crysB_Q U i ν * crysB_Pn U i (ν i - 1) := by
    rw [← map_mul, ← hc', hspec', crysB_num_eq U i (ν.dec i), hdec, crysB_Q_dec, mul_comm]
  have hcn : scalarB U 1 (cScalar (ν i)) * scalarB U 1 (bScalar (ν i)) =
      scalarB U 1 (qInt (ν i)) * scalarB U 1 (dScalar (ν i - 1)) := by
    rw [← map_mul, ← map_mul, cScalar_mul_bScalar, crysB_d_succ (ν i) hν]
  have hc1 : scalarB U 1 (cScalar (ν i - 1)) * scalarB U 1 (bScalar (ν i - 1)) =
      scalarB U 1 (dScalar (ν i - 1)) := by
    rw [← map_mul, cScalar_mul_bScalar]
  have hmain := crysB_assembly _ _ _ _ _ _ _ _ _ _ _ hcn hc1 E1 E2
  rw [← map_mul, ← hc, ← map_mul, ← hc'] at hmain
  have h1 := crysB_scalar_cancel U ν _ hmain
  have h2 := crysB_scalar_cancel U (ν.dec i) _ h1
  exact sub_eq_zero.mp h2

end CrysBBV

end CrysBJackson

section Derivative

variable {e : ℕ} {Rg : Type} [CommRing Rg] [Algebra S Rg] (U : ToricPresentation e Rg)

/-- Paper: Complete Equation (I.2.2.2.7), p. 59. The Jackson derivative in the
last position `Y_i = X_{1,i}` of the divided differences on the first diagonal, in the
`h`-factorial envelope: `b_{ν_i − 1} · ∂_{q,Y_i} N_ν = b_{ν_i} · N_{ν − e_i}` for `ν_i ≥ 1`. -/
theorem newton_jackson_succ (i : Fin e) (ν : Exps e) (hν : 0 < ν i) :
    ToricPresentation.toHabiroEnvelope (U.blocks 1) (scalarB U 1 (bScalar (ν i - 1))) *
      envelopePartial (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i))
        (ToricPresentation.toHabiroEnvelope (U.blocks 1) (newtonB U ν)) =
    ToricPresentation.toHabiroEnvelope (U.blocks 1) (scalarB U 1 (bScalar (ν i))) *
      ToricPresentation.toHabiroEnvelope (U.blocks 1) (newtonB U (ν.dec i)) := by
  have e1 : envelopePartial (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i))
      (ToricPresentation.toHabiroEnvelope (U.blocks 1) (newtonB U ν)) =
      ToricPresentation.toHabiroEnvelope (U.blocks 1) (crysB_D U i (newtonB U ν)) :=
    envelopePartial_of (U.blocks 1) _ (newtonB U ν)
  rw [e1]
  exact (map_mul _ _ _).symm.trans ((congrArg _ (crysB_newton_jackson_key U i ν hν)).trans
    (map_mul _ _ _))

/-- Paper: Complete Equation (I.2.2.2.7), p. 59. If `ν_i = 0` the derivative in
`Y_i` of `N_ν` vanishes. -/
theorem newton_jackson_zero (i : Fin e) (ν : Exps e) (hν : ν i = 0) :
    envelopePartial (U.blocks 1) (finProdFinEquiv ((1 : Fin (1 + 1)), i))
      (ToricPresentation.toHabiroEnvelope (U.blocks 1) (newtonB U ν)) = 0 := by
  exact (envelopePartial_of (U.blocks 1) _ (newtonB U ν)).trans
    ((congrArg _ (crysB_newtonB_frac_zero U i ν hν)).trans (map_zero _))

end Derivative

end Masullo.Complete.Crystals
