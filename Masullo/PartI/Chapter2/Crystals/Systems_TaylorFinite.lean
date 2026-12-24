module

public import Masullo.PartI.Chapter2.Crystals.Systems_Taylor
import Masullo.PartI.Chapter2.Crystals.Systems_Towers
import Masullo.PartI.Chapter2.Crystals.Systems_TaylorProjection
import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra

/-! Descent of the local divided-iterate Taylor expansion to each finite precision
(Complete Theorem I.2.2.3.3, p. 62). -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite ModuleCat Masullo.ADII Masullo.ADII.Site
  Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels Masullo.ADII.Scholze.RelativeNerve Hab
open scoped Simplicial TensorProduct

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

section
variable {A B H V : Type} [CommRing A] [CommRing B] [CommRing H]
  [AddCommGroup V] [Module H V]

private theorem descend_semilinear (p : A →+* B) (q : H →+* A) (N : ModuleCat.{0} A) (P : ModuleCat.{0} B)
    (l : V → N) (hl : Function.Surjective l) (hq : Function.Surjective q)
    (hla : ∀ v w, l (v + w) = l v + l w)
    (hls : ∀ a v, l (a • v) = q a • l v)
    (E : V → P) (hea : ∀ v w, E (v + w) = E v + E w)
    (hes : ∀ a v, E (a • v) = p (q a) • E v)
    (heq : ∀ v w, l v = l w → E v = E w) :
    ∃ f : Masullo.PartII.Chapter2.Pull p N ⟶ P,
      ∀ v, f.hom (Masullo.PartII.Chapter2.pullGen p N (l v)) = E v := by
  choose lift hs using hl
  let u : N →ₛₗ[p] P :=
    { toFun x := E (lift x)
      map_add' x y := by
        have h : l (lift (x + y)) = l (lift x + lift y) :=
          (hs _).trans ((hla _ _).trans (congrArg₂ (· + ·) (hs x) (hs y))).symm
        exact (heq _ _ h).trans (hea _ _)
      map_smul' a x := by
        obtain ⟨b, hb⟩ := hq a
        have h : l (lift (a • x)) = l (b • lift x) :=
          (hs _).trans ((hls _ _).trans (congrArg₂ (· • ·) hb (hs x))).symm
        exact (heq _ _ h).trans ((hes b (lift x)).trans
          (congrArg (fun a => p a • E (lift x)) hb)) }
  refine ⟨Masullo.PartII.Chapter2.pullLift p u, fun v => ?_⟩
  exact (Masullo.PartII.Chapter2.pullLift_gen p u (l v)).trans (heq _ _ (hs _))

end

section
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private theorem seriesAt_add {w z : Exps ℓ.generators.val.card → Mlim M ℓ}
    (hw : SeriesCondition ℓ w) (hz : SeriesCondition ℓ z) (r : ℕ+) :
    seriesAt ℓ (fun ν => w ν + z ν) r = seriesAt ℓ w r + seriesAt ℓ z r := by
  have e (ν : Exps ℓ.generators.val.card) :
      newtonTerm ℓ ν r ((w ν + z ν).val r) =
        newtonTerm ℓ ν r ((w ν).val r) + newtonTerm ℓ ν r ((z ν).val r) := by
    change newtonTerm ℓ ν r ((w ν).val r + (z ν).val r) = _
    let f := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom
    let u := ((extendRestrictScalarsAdj f).unit.app (systemModule M ℓ r)).hom
    let b : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌ :=
      Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonB (labelPresentation ℓ) ν)
    exact (congrArg (fun z : powModule M ℓ 1 r => b • z)
      (u.map_add ((w ν).val r) ((z ν).val r))).trans
      (smul_add b (powUnit M ℓ 1 r ((w ν).val r)) (powUnit M ℓ 1 r ((z ν).val r)))
  exact (congrArg finsum (funext e)).trans
    (finsum_add_distrib (seriesAt_finite ℓ w hw r) (seriesAt_finite ℓ z hz r))


private theorem power_continuous (nab : QConnection M ℓ) (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ v : Mlim M ℓ, v.val s = 0 → (nab.pow ν v).val r = 0 := by
  let U : Submonoid (AddMonoid.End (Mlim M ℓ)) :=
    { carrier := {f | ∀ r : ℕ+, ∃ s : ℕ+, ∀ v : Mlim M ℓ, v.val s = 0 → (f v).val r = 0}
      one_mem' := fun r => ⟨r, fun _ h => h⟩
      mul_mem' := by
        intro f g hf hg r
        obtain ⟨s, hs⟩ := hf r
        obtain ⟨t, ht⟩ := hg s
        exact ⟨t, fun v hv => hs (g v) (ht v hv)⟩ }
  have hPow : nab.pow ν ∈ U := by
    rw [QConnection.pow_def]
    refine Submonoid.list_prod_mem _ fun f hf => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact Submonoid.pow_mem _ (nab.continuous i) _
  exact hPow r


private structure TaylorSeriesData (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R))
    (ℓ : Label R) where
  tower : TowerAt M ℓ
  nab : QConnection M ℓ
  quasiNilpotent : nab.IsFactorialQN
  divided : Mlim M ℓ → Exps ℓ.generators.val.card → Mlim M ℓ
  divided_spec : ∀ v ν, coeffScalar ℓ ν.b • divided v ν = nab.pow ν v

variable {ℓ}

private theorem taylor_condition (T : TaylorSeriesData M ℓ) (v : Mlim M ℓ) : SeriesCondition ℓ (T.divided v) := by
  intro r
  obtain ⟨k,hk⟩ := T.quasiNilpotent.eventually_zero v r
  exact ⟨k, fun ν hν => hk ν hν _ (T.divided_spec v ν)⟩

private def taylorValue (T : TaylorSeriesData M ℓ) (v : Mlim M ℓ) (r : ℕ+) : powModule M ℓ 1 r :=
  seriesAt ℓ (T.divided v) r

private theorem taylor_section (T : TaylorSeriesData M ℓ) (v : Mlim M ℓ) :
    powCompat ℓ T.tower 1 (taylorValue T v) :=
  seriesAt_compat ℓ T.tower _ (taylor_condition T v)

private theorem divided_add (T : TaylorSeriesData M ℓ) (v w : Mlim M ℓ) :
    T.divided (v + w) = fun ν => T.divided v ν + T.divided w ν := by
  funext ν
  apply localTaylor_b_cancel T.tower ν
  rw [T.divided_spec, smul_add, T.divided_spec, T.divided_spec, map_add]

private theorem taylorValue_add (T : TaylorSeriesData M ℓ) (v w : Mlim M ℓ) (r : ℕ+) :
    taylorValue T (v + w) r = taylorValue T v r + taylorValue T w r := by
  change seriesAt ℓ (T.divided (v + w)) r = _
  rw [divided_add T]
  exact seriesAt_add ℓ (taylor_condition T v) (taylor_condition T w) r

private theorem taylorValue_evaluation (T : TaylorSeriesData M ℓ) (L : LastOps M ℓ 0 0)
    (v : Mlim M ℓ) (r : ℕ+) :
    L.ev r (taylorValue T v r) = powUnit M ℓ 0 r (v.val r) :=
  series_eval_divided ℓ T.tower L T.nab v _ (taylor_condition T v) (T.divided_spec v) r

private theorem taylorValue_derivative (T : TaylorSeriesData M ℓ) (L : LastOps M ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (v : Mlim M ℓ) (r : ℕ+) :
    L.diff i r (taylorValue T v (r + 1)) = taylorValue T (T.nab.D i v) r :=
  series_diff_divided ℓ T.tower L T.nab i v _ _ (taylor_condition T v) (taylor_condition T (T.nab.D i v))
    (T.divided_spec v) (T.divided_spec (T.nab.D i v)) r

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. Induction on the last-position Jackson
derivatives, using the twisted Leibniz rule and their determination of the Newton coefficients,
gives the scalar rule for the Taylor series at each precision. -/
private theorem taylorValue_smul (T : TaylorSeriesData M ℓ) (a : coeffA ℓ) (v : Mlim M ℓ) (r : ℕ+) :
    taylorValue T (a • v) r =
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
        (coeffProj ℓ r a) • taylorValue T v r := by
  obtain ⟨L⟩ := lastOps_exists (M := M) (ℓ := ℓ) 0 0
  let ht := T.tower
  let E := taylorValue T
  let Y := ∀ s, powModule M ℓ 1 s
  let p (s : ℕ+) := ((cosimp R (⟨ℓ, s⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  let mul (a : coeffA ℓ) (y : Y) : Y := fun s => p s (coeffProj ℓ s a) • y s
  let nab := T.nab
  have hj : ∀ (ν : Exps ℓ.generators.val.card) (a : coeffA ℓ) (v : Mlim M ℓ) (s : ℕ+),
      lastJet L ν (E (a • v)) s = lastJet L ν (mul a (E v)) s := by
    intro ν
    refine (measure (fun ν : Exps ℓ.generators.val.card => ν.deg)).wf.induction
      (C := fun ν => ∀ (a : coeffA ℓ) (v : Mlim M ℓ) (s : ℕ+),
        lastJet L ν (E (a • v)) s = lastJet L ν (mul a (E v)) s) ν ?_
    intro ν ih a v s
    by_cases hν : ν = 0
    · subst ν
      rw [localTaylor_jet_zero ℓ L, localTaylor_jet_zero ℓ L]
      change L.ev s (E (a • v) s) = L.ev s (p s (coeffProj ℓ s a) • E v s)
      let b : (cosimp R (⟨ℓ, s⟩ : Chart R)).obj ⦋0⦌ := coeffProj ℓ s a
      exact (taylorValue_evaluation T L (a • v) s).trans
        ((localPowUnit_zero_smul s (coeffProj ℓ s a) (v.val s)).trans
          ((congrArg (b • ·) (taylorValue_evaluation T L v s).symm).trans
            (localLast_eval_position_smul ℓ L s b (E v s)).symm))
    have hi : ∃ i : Fin ℓ.generators.val.card, ν i ≠ 0 := by
      by_contra h
      push Not at h
      exact hν (DFunLike.ext _ _ h)
    obtain ⟨i, hi⟩ := hi
    let μ : Exps ℓ.generators.val.card := ν.dec i
    have hν' : ν = μ + localTaylor_unitExponent i := by
      refine DFunLike.ext _ _ fun j => ?_
      change ν j = μ j + (localTaylor_unitExponent i) j
      by_cases hj : j = i
      · subst j
        rw [show μ i = ν i - 1 by rw [Exps.dec_apply, ite_eq_left rfl],
          show localTaylor_unitExponent i i = 1 from Finsupp.single_eq_same]
        omega
      · rw [show μ j = ν j by rw [Exps.dec_apply, ite_eq_right hj],
          show (localTaylor_unitExponent i) j = 0 from Finsupp.single_eq_of_ne hj, add_zero]
    have hlt : μ.deg < ν.deg := by
      have he : ν.deg = μ.deg + 1 := by
        rw [hν', Exps.deg_def, Exps.deg_def]
        change (∑ j : Fin ℓ.generators.val.card, (μ j + (localTaylor_unitExponent i) j)) = _
        rw [Finset.sum_add_distrib]
        congr 1
        exact (Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne hj)
          (fun h => (h (Finset.mem_univ _)).elim)).trans Finsupp.single_eq_same
      omega
    have hE (x : Mlim M ℓ) : (fun s => L.diff i s (E x (s + 1))) = E (nab.D i x) :=
      funext (taylorValue_derivative T L i x)
    have hM : (fun s => L.diff i s (mul a (E v) (s + 1))) =
        mul (coeffPartial ℓ i a) (E v) + mul (coeffSigma ℓ i a) (E (nab.D i v)) := by
      funext t
      change L.diff i t (p (t + 1) (coeffProj ℓ (t + 1) a) • E v (t + 1)) =
        p t (coeffProj ℓ t (coeffPartial ℓ i a)) • E v t +
          p t (coeffProj ℓ t (coeffSigma ℓ i a)) • E (nab.D i v) t
      exact (localLast_diff_position_smul ℓ ht L i t a (E v (t + 1))).trans
        (congrArg₂ (· + ·)
          (congrArg (p t (coeffProj ℓ t (coeffPartial ℓ i a)) • ·)
            (taylor_section T v (show t ≤ t + 1 from Nat.le_succ t.val)).symm)
          (congrArg (p t (coeffProj ℓ t (coeffSigma ℓ i a)) • ·)
            (taylorValue_derivative T L i v t)))
    let a₁ := coeffPartial ℓ i a
    let a₂ := coeffSigma ℓ i a
    let w := nab.D i v
    have ha : E (nab.D i (a • v)) = E (a₁ • v) + E (a₂ • w) :=
      (congrArg E (nab.leibniz i a v)).trans (funext (taylorValue_add T _ _))
    let J := fun y : Y => lastJet L μ y s
    have e₁ : lastJet L ν (E (a • v)) s = J (E (a₁ • v)) + J (E (a₂ • w)) :=
      (congrArg (fun n => lastJet L n (E (a • v)) s) hν').trans
        ((localTaylor_jet_step ℓ L i μ (E (a • v)) s).trans
          ((congrArg J ((hE (a • v)).trans ha)).trans (localTaylor_jet_add ℓ L μ _ _ s)))
    have e₂ : lastJet L ν (mul a (E v)) s = J (mul a₁ (E v)) + J (mul a₂ (E w)) :=
      (congrArg (fun n => lastJet L n (mul a (E v)) s) hν').trans
        ((localTaylor_jet_step ℓ L i μ (mul a (E v)) s).trans
          ((congrArg J hM).trans (localTaylor_jet_add ℓ L μ _ _ s)))
    exact e₁.trans ((congrArg₂ (· + ·) (ih μ hlt a₁ v s) (ih μ hlt a₂ w s)).trans e₂.symm)
  have he := last_ext ht L (E (a • v)) (mul a (E v)) (taylor_section T (a • v))
    (localPowCompat_position_smul ℓ ht a _ (taylor_section T v)) (fun ν s => hj ν a v s)
  exact congrFun he r


private theorem divided_continuous (T : TaylorSeriesData M ℓ) (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ v w : Mlim M ℓ, v.val s = w.val s →
      (T.divided v ν).val r = (T.divided w ν).val r := by
  obtain ⟨t, ht⟩ := localTaylor_b_division (T.tower) ν r
  obtain ⟨s, hs⟩ := power_continuous ℓ T.nab ν t
  refine ⟨s, fun v w h => ht _ _ ?_⟩
  have he := hs (v - w) (sub_eq_zero.mpr h)
  have he' : ((T.nab).pow ν v).val t = ((T.nab).pow ν w).val t :=
    sub_eq_zero.mp ((congrArg (fun z : Mlim M ℓ => z.val t) (map_sub ((T.nab).pow ν) v w)).symm.trans he)
  exact (congrArg (fun z : Mlim M ℓ => z.val t) (T.divided_spec v ν)).trans
    (he'.trans (congrArg (fun z : Mlim M ℓ => z.val t) (T.divided_spec w ν)).symm)

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. Scalar-kernel density and continuity
of division imply that the Taylor section descends to the finite-precision module. -/
private theorem taylorValue_descends (T : TaylorSeriesData M ℓ) (hdensity : ∀ {r s : ℕ+}, r ≤ s → ∀ v : Mlim M ℓ, v.val r = 0 →
      ∃ w : Mlim M ℓ, w ∈ RingHom.ker (coeffProj ℓ r) • (⊤ : Submodule (coeffA ℓ) (Mlim M ℓ)) ∧ w.val s = v.val s)
    (v w : Mlim M ℓ) (r : ℕ+) (h : v.val r = w.val r) :
    taylorValue T v r = taylorValue T w r := by
  let I := RingHom.ker (coeffProj ℓ r)
  let P := I • (⊤ : Submodule (coeffA ℓ) (Mlim M ℓ))
  have hP (x : Mlim M ℓ) (hx : x ∈ P) : taylorValue T x r = 0 := by
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun x y hx hy => ?_)
    · exact (taylorValue_smul T a y r).trans ((congrArg
        (fun a => ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom a
          • taylorValue T y r) (RingHom.mem_ker.mp ha)).trans
          (by rw [map_zero, zero_smul]))
    · exact (taylorValue_add T x y r).trans (by rw [hx, hy, add_zero])
  let z := v - w
  have hz : z.val r = 0 := sub_eq_zero.mpr h
  have hterm (ν : Exps ℓ.generators.val.card) : newtonTerm ℓ ν r ((T.divided z ν).val r) = 0 := by
    obtain ⟨s, hs⟩ := divided_continuous T ν r
    let t := max r s
    obtain ⟨u, hu, hut⟩ := hdensity (le_max_left r s) z hz
    have hus : u.val s = z.val s :=
      (u.property (le_max_right r s)).trans
        ((congrArg (systemTrans M ℓ (le_max_right r s)) hut).trans (z.property (le_max_right r s)).symm)
    exact (congrArg (newtonTerm ℓ ν r) (hs u z hus).symm).trans
      (localSeriesAt_term_zero ℓ r _ (taylor_condition T u) (hP u hu) ν)
  have hzero : taylorValue T z r = 0 := by
    change (∑ᶠ ν, newtonTerm ℓ ν r ((T.divided z ν).val r)) = 0
    rw [show (fun ν => newtonTerm ℓ ν r ((T.divided z ν).val r)) = fun _ => 0 from funext hterm,
      finsum_zero]
  exact (congrArg (fun z => taylorValue T z r) (sub_add_cancel v w).symm).trans
    ((taylorValue_add T z w r).trans ((congrArg (· + taylorValue T w r) hzero).trans (zero_add _)))


end

section
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The pointwise admissible divided-iterate series
of an integrable factorially quasi-nilpotent connection descends, at a fixed precision,
to a linear map out of the second-position scalar extension. The proof uses the
scalar rule for the Taylor series and continuity on the dense scalar-kernel submodule. -/
theorem localTaylor_finiteMap (hM : TowerAt M ℓ) (nab : QConnection M ℓ)
    (hq : nab.IsFactorialQN) (w : Mlim M ℓ → Exps ℓ.generators.val.card → Mlim M ℓ)
    (hlift : ∀ (r : ℕ+) (x : systemModule M ℓ r), ∃ v : Mlim M ℓ, v.val r = x)
    (hdensity : ∀ {r s : ℕ+}, r ≤ s → ∀ v : Mlim M ℓ, v.val r = 0 →
      ∃ w : Mlim M ℓ, w ∈ RingHom.ker (coeffProj ℓ r) • (⊤ : Submodule (coeffA ℓ) (Mlim M ℓ)) ∧ w.val s = v.val s)
    (hd : ∀ v ν, coeffScalar ℓ ν.b • w v ν = nab.pow ν v) (r : ℕ+) :
    ∃ e : pull (cosimp R (⟨ℓ,r⟩ : Chart R)) (1 : Fin 2) (systemModule M ℓ r) ⟶ powModule M ℓ 1 r,
      ∀ v : Mlim M ℓ, e.hom (((ModuleCat.extendRestrictScalarsAdj
        ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom).unit.app
        (systemModule M ℓ r)).hom (v.val r)) = seriesAt ℓ (w v) r := by
  let T : TaylorSeriesData M ℓ := ⟨hM, nab, hq, w, hd⟩
  let p := ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  exact descend_semilinear p (coeffProj ℓ r) (systemModule M ℓ r) (powModule M ℓ 1 r)
    (fun v : Mlim M ℓ => v.val r) (hlift r) (coeffProj_surjective (ℓ := ℓ) r)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun v => taylorValue T v r) (fun v w => taylorValue_add T v w r)
    (fun a v => taylorValue_smul T a v r) (fun v w h => taylorValue_descends T hdensity v w r h)

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. A factorially quasi-nilpotent connection has
local Taylor maps satisfying the differential and normalization rules. -/
theorem LocalEdge.exists_of_connection (hM : TowerAt M ℓ) (nab : QConnection M ℓ)
    (hq : nab.IsFactorialQN) : ∃ E : LocalEdge M ℓ, E.Differential hM nab := by
  classical
  choose w hw using hq.divisible
  let a (v : Mlim M ℓ) (ν : Exps ℓ.generators.val.card) := w ν v
  have ha (v : Mlim M ℓ) (ν : Exps ℓ.generators.val.card) :
      coeffScalar ℓ ν.b • a v ν = nab.pow ν v := hw ν v
  choose e he using localTaylor_finiteMap hM nab hq a (limit_lift hM) (hM.scalarKernel_dense) ha
  let E : LocalEdge M ℓ := ⟨e⟩
  exact ⟨E, E.differential_of_series hM nab hq (fun v r => ⟨a v, ha v, he r v⟩)⟩


end

end Masullo.Complete.Crystals
