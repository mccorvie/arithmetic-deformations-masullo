module

public import Masullo.PartI.Chapter2.Crystals.Series
import Masullo.PartI.Chapter2.Crystals.Systems_Towers
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Masullo.PartI.Chapter2.Globalisation.EnvelopeFiltrations
import Masullo.PartI.Chapter2.CrystallineSite.Diagram
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra

/-! Local Taylor transport and extraction of the coefficients on the first diagonal
(Complete Lemma I.2.2.2.2 and Theorem I.2.2.3.3, pp. 59–62). -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory MonoidalCategory Opposite ModuleCat Masullo.ADII Masullo.ADII.Site
  Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels Masullo.ADII.Scholze.RelativeNerve Hab
open scoped Simplicial TensorProduct

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

section

private def localTaylor_tensor_unit {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) {P : ModuleCat.{0} A} (v : P) : (ModuleCat.extendScalars f).obj P :=
  ((ModuleCat.extendRestrictScalarsAdj f).unit.app P).hom v

private theorem localTaylor_pullComp_unit {A B D : CommRingCat.{0}}
    (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (P : ModuleCat.{0} A) (v : P) :
    (pullComp f g k h P).hom.hom (localTaylor_tensor_unit g.hom (localTaylor_tensor_unit f.hom v)) =
      localTaylor_tensor_unit k.hom v := by
  subst k
  let e := (ModuleCat.extendScalarsComp f.hom g.hom).app P
  have he := ModuleCat.extendScalarsComp_hom_app_one_tmul f.hom g.hom P v
  exact (congrArg e.inv.hom he.symm).trans (e.hom_inv_id_apply _)

private theorem localTaylor_cast_unit {A D : CommRingCat.{0}} (f g : A ⟶ D) (h : f = g)
    (P : ModuleCat.{0} A) (v : P) :
    (eqToIso (congrArg (fun k : A ⟶ D => (ModuleCat.extendScalars k.hom).obj P) h)).hom.hom
      (localTaylor_tensor_unit f.hom v) = localTaylor_tensor_unit g.hom v := by
  subst g
  rfl

private theorem localTaylor_pullSwap_unit {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)
    {n : ℕ} (i : Fin (n + 1)) (P : ModuleCat.{0} (B'.obj ⦋0⦌)) (v : P) :
    (pullSwap α i).hom.hom (localTaylor_tensor_unit (α.app ⦋n⦌).hom
      (localTaylor_tensor_unit (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom v)) =
      localTaylor_tensor_unit (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom
        (localTaylor_tensor_unit (α.app ⦋0⦌).hom v) := by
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
  let w := localTaylor_tensor_unit g.hom (localTaylor_tensor_unit f.hom v)
  let w' := localTaylor_tensor_unit g'.hom (localTaylor_tensor_unit f'.hom v)
  change e'.inv.hom (E.hom.hom (e.hom.hom w)) = w'
  have he : E.hom.hom (e.hom.hom w) = e'.hom.hom w' :=
    (congrArg E.hom.hom (localTaylor_pullComp_unit f g (f ≫ g) rfl P v)).trans
      ((localTaylor_cast_unit (f ≫ g) (f' ≫ g') (α.naturality θ) P v).trans
        (localTaylor_pullComp_unit f' g' (f' ≫ g') rfl P v).symm)
  exact (congrArg e'.inv.hom he).trans (e'.hom_inv_id_apply w')

variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private theorem localTaylor_coeffProj_scalar (r : ℕ+) (s : S) :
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

private theorem localTaylor_ringMap_scalar {X Y : Index R} (f : X ⟶ Y) (s : S) :
    (Index.ringMap f).hom (Y.res (algebraMap P[(Y.a.len + 1) * Y.chart.label.generators.val.card] _
      (algebraMap S P[(Y.a.len + 1) * Y.chart.label.generators.val.card] s))) =
      X.res (algebraMap P[(X.a.len + 1) * X.chart.label.generators.val.card] _
        (algebraMap S P[(X.a.len + 1) * X.chart.label.generators.val.card] s)) := by
  obtain ⟨g, _, hg⟩ := Index.ringMap_spec f
  rw [hg, Masullo.Complete.Globalisation.fractionalMap_eq_tensorMap,
    g.tensorMap_algebraMap, g.over]

private theorem localTaylor_powUnit_smul (a : ℕ) (r : ℕ+) (s : S) (v : systemModule M ℓ r) :
    powUnit M ℓ a r (coeffProj ℓ r (coeffScalar ℓ s) • v) =
      powScalar ℓ a r s (powUnit M ℓ a r v) := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let f := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom
  let u := ((ModuleCat.extendRestrictScalarsAdj f).unit.app (systemModule M ℓ r)).hom
  let t : B.obj ⦋0⦌ := coeffProj ℓ r (coeffScalar ℓ s)
  have hf := localTaylor_ringMap_scalar
    (Index.degMap R (⟨ℓ, r⟩ : Chart R) (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)) s
  have he : f t = Index.res (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) (scalarB (labelPresentation ℓ) a s) :=
    (congrArg f (localTaylor_coeffProj_scalar ℓ r s)).trans hf
  exact (u.map_smul t v).trans (congrArg (fun z : B.obj ⦋a⦌ => z • powUnit M ℓ a r v) he)

private theorem localTaylor_powTrans_unit (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (v : systemModule M ℓ s) :
    powTrans ℓ hM a h (powUnit M ℓ a s v) = powUnit M ℓ a r (systemTrans M ℓ h v) := by
  let α := cosimpMap R (precisionHom ℓ h)
  let θ := SimplexCategory.const ⦋0⦌ ⦋a⦌ 0
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let P := systemModule M ℓ s
  let Q := systemModule M ℓ r
  let adj := ModuleCat.extendRestrictScalarsAdj (α.app ⦋0⦌).hom
  let bc := (adj.homEquiv P Q).symm (M.map (precisionHom ℓ h).op)
  have hbc : bc.hom (localTaylor_tensor_unit (α.app ⦋0⦌).hom v) = systemTrans M ℓ h v :=
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply bc v).symm.trans
      (congrArg (fun k => k.hom v) ((adj.homEquiv P Q).apply_symm_apply _))
  let b := (ModuleCat.extendScalars (B.map θ).hom).map bc
  have he := congrArg b.hom (localTaylor_pullSwap_unit α 0 P v)
  exact he.trans (congrArg (fun w : Q => powUnit M ℓ a r w) hbc)

private theorem localTaylor_tensor_unit_bijective {A : Type} [CommRing A]
    (f : A →+* A) (hf : f = RingHom.id A) (P : ModuleCat.{0} A) :
    Function.Bijective (localTaylor_tensor_unit f (P := P)) := by
  subst f
  let e := (ModuleCat.extendScalarsId A).app P
  have he : localTaylor_tensor_unit (RingHom.id A) (P := P) = e.inv.hom :=
    funext fun x => (ModuleCat.extendScalarsId_inv_app_apply P x).symm
  rw [he]
  exact e.symm.toLinearEquiv.bijective

private theorem localTaylor_powUnit_zero_bijective (r : ℕ+) :
    Function.Bijective (powUnit M ℓ 0 r) := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let f := B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
  have hf : f = 𝟙 (B.obj ⦋0⦌) := by
    simp only [f, SimplexCategory.const_eq_id, B.map_id]
  exact localTaylor_tensor_unit_bijective f.hom (congrArg CommRingCat.Hom.hom hf)
    (systemModule M ℓ r)

private def localTaylor_lift_series (v : Exps ℓ.generators.val.card → Mlim M ℓ) :
    Exps ℓ.generators.val.card → ∀ r, powModule M ℓ 0 r := fun ν r => powUnit M ℓ 0 r ((v ν).1 r)

private theorem localTaylor_lift_series_term (L : LastOps M ℓ 0 0)
    (v : Exps ℓ.generators.val.card → Mlim M ℓ) (r : ℕ+) (ν : Exps ℓ.generators.val.card) :
    lastTerm L r ν (localTaylor_lift_series ℓ v ν r) = newtonTerm ℓ ν r ((v ν).1 r) := by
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

private theorem localTaylor_lift_series_expansion (L : LastOps M ℓ 0 0)
    (v : Exps ℓ.generators.val.card → Mlim M ℓ) (y : ∀ r, powModule M ℓ 1 r)
    (hv : SeriesCondition ℓ v) :
    LastExpansion L (localTaylor_lift_series ℓ v) y ↔ ∀ r, y r = seriesAt ℓ v r := by
  classical
  have hf (r : ℕ+) := seriesAt_finite ℓ v hv r
  have he (r : ℕ+) (t : Finset (Exps ℓ.generators.val.card)) (ht : (hf r).toFinset ⊆ t) :
      seriesAt ℓ v r = ∑ ν ∈ t, lastTerm L r ν (localTaylor_lift_series ℓ v ν r) := by
    unfold seriesAt
    simp only [localTaylor_lift_series_term]
    exact finsum_eq_sum_of_support_subset _ (fun ν hν => ht ((Set.Finite.mem_toFinset _).mpr hν))
  constructor
  · intro h r
    obtain ⟨s, hs⟩ := h r
    exact (hs (s ∪ (hf r).toFinset) Finset.subset_union_left).trans
      (he r _ Finset.subset_union_right).symm
  · intro h r
    exact ⟨(hf r).toFinset, fun t ht => (h r).trans (he r t ht)⟩

end

section

private theorem transfer_iterates {A B : Type} [AddCommGroup A] (f : A → B)
    {n : ℕ} (p : Fin n → AddMonoid.End A) (q : Fin n → Function.End B)
    (h : ∀ i x, f (p i x) = q i (f x)) (x : A) :
    f ((List.ofFn p).prod x) = (List.ofFn q).prod (f x) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (h 0 _).trans (congrArg (q 0) (ih (fun i => p i.succ) (fun i => q i.succ)
      (fun i => h i.succ)))

private theorem transfer_powers {A B : Type} [AddCommGroup A] (f : A → B)
    (p : AddMonoid.End A) (q : Function.End B) (h : ∀ x, f (p x) = q (f x))
    (n : ℕ) (x : A) : f ((p ^ n) x) = (q ^ n) (f x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (h _).trans (congrArg q ih)
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

/-- Division by the factorial coefficient is continuous on the precision tower. -/
theorem localTaylor_b_division (hM : TowerAt M ℓ) (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ x y : Mlim M ℓ,
      (coeffScalar ℓ ν.b • x).val s = (coeffScalar ℓ ν.b • y).val s → x.val r = y.val r := by
  let U : Submonoid (Polynomial ℤ) :=
    { carrier := {p | ∀ r : ℕ+, ∃ s : ℕ+, ∀ x y : Mlim M ℓ,
        (coeffScalar ℓ p • x).val s = (coeffScalar ℓ p • y).val s → x.val r = y.val r}
      one_mem' := by
        intro r
        refine ⟨r, fun a b e => ?_⟩
        simpa only [coeffScalar, map_one, one_smul] using e
      mul_mem' := by
        intro p q hp hq r
        obtain ⟨s, hs⟩ := hq r
        obtain ⟨t, ht⟩ := hp s
        refine ⟨t, fun x y he => hs x y (ht _ _ ?_)⟩
        simpa only [coeffScalar, map_mul, mul_smul] using he }
  have hb (n : ℕ) : bScalar n ∈ U := by
    classical
    rw [bScalar]
    refine Submonoid.prod_mem _ fun m hm => Submonoid.pow_mem _ ?_ _
    exact tm_division_continuous_Mlim ℓ hM m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hν : ν.b ∈ U := by
    rw [Exps.b_def]
    exact Submonoid.prod_mem _ fun j _ => hb (ν j)
  exact hν r

/-- The factorial coefficient acts injectively on compatible sections. -/
theorem localTaylor_b_cancel (hM : TowerAt M ℓ) (ν : Exps ℓ.generators.val.card)
    {x y : Mlim M ℓ} (he : coeffScalar ℓ ν.b • x = coeffScalar ℓ ν.b • y) : x = y := by
  refine Subtype.ext (funext fun r => ?_)
  obtain ⟨s, hs⟩ := localTaylor_b_division hM ν r
  exact hs x y (congrArg (fun z : Mlim M ℓ => z.val s) he)
end

section

variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

/-- A family of finite-precision linear maps from the second to the first pullback. -/
structure LocalEdge (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R) where
  hom : ∀ r : ℕ+, pull (cosimp R (⟨ℓ,r⟩ : Chart R)) (1 : Fin 2) (systemModule M ℓ r) ⟶
    powModule M ℓ 1 r

/-- The value of a local edge transport on the generator from the second position. -/
@[expose] def LocalEdge.value (E : LocalEdge M ℓ) (v : Mlim M ℓ) (r : ℕ+) : powModule M ℓ 1 r :=
  (E.hom r).hom (((ModuleCat.extendRestrictScalarsAdj
    ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom).unit.app
      (systemModule M ℓ r)).hom (v.val r))

/-- The normalization, precision compatibility and first-order differentiation rule for
a local Taylor transport. -/
structure LocalEdge.Differential (E : LocalEdge M ℓ) (hM : TowerAt M ℓ) (nab : QConnection M ℓ) : Prop where
  compatible : ∀ v, powCompat ℓ hM 1 (E.value v)
  evaluate : ∀ (L : LastOps M ℓ 0 0) v r, L.ev r (E.value v r) = powUnit M ℓ 0 r (v.val r)
  derivative : ∀ (L : LastOps M ℓ 0 0) i v r, L.diff i r (E.value v (r+1)) = E.value (nab.D i v) r

/-- Paper: Complete Equation (I.2.2.2.6), p. 59. Extraction of an iterated jet from
an admissible Newton series, with the coefficient expressed in the degree zero module. -/
theorem series_jet_value (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (w : Exps ℓ.generators.val.card → Mlim M ℓ) (hw : SeriesCondition ℓ w)
    (ν : Exps ℓ.generators.val.card) (r : ℕ+) :
    lastJet L ν (seriesAt ℓ w) r =
      powUnit M ℓ 0 r ((coeffScalar ℓ ν.b • w ν).val r) := by
  have hc : ∀ ν, powCompat ℓ hM 0 (localTaylor_lift_series ℓ w ν) := by
    intro μ a b hab
    exact (congrArg (powUnit M ℓ 0 a) ((w μ).property hab)).trans
      (localTaylor_powTrans_unit ℓ hM 0 hab ((w μ).val b)).symm
  have he := (localTaylor_lift_series_expansion ℓ L w (seriesAt ℓ w) hw).mpr (fun _ => rfl)
  exact (last_extract hM L _ hc _ (fun {_ _} h => seriesAt_compat ℓ hM w hw h) he ν r).trans
    (localTaylor_powUnit_smul ℓ 0 r ν.b ((w ν).val r)).symm

private theorem localEdge_jet (E : LocalEdge M ℓ) (hM : TowerAt M ℓ) (nab : QConnection M ℓ)
    (h : E.Differential hM nab) (L : LastOps M ℓ 0 0)
    (ν : Exps ℓ.generators.val.card) (v : Mlim M ℓ) (r : ℕ+) :
    lastJet L ν (E.value v) r = powUnit M ℓ 0 r ((nab.pow ν v).val r) := by
  let d (i : Fin ℓ.generators.val.card) : Function.End (∀ s, powModule M ℓ 1 s) :=
    fun z s => L.diff i s (z (s + 1))
  have hd (i : Fin ℓ.generators.val.card) (x : Mlim M ℓ) :
      E.value (nab.op i x) = d i (E.value x) :=
    funext fun s => (h.derivative L i x s).symm
  have H := transfer_iterates E.value (fun i => nab.op i ^ ν i) (fun i => d i ^ ν i)
    (fun i => transfer_powers _ _ _ (hd i) (ν i)) v
  exact (congrArg (fun y : ∀ s, powModule M ℓ 1 s => L.ev r (y r)) H.symm).trans
    (h.evaluate L (nab.pow ν v) r)

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. A normalized local Taylor transport satisfying
the differential rule has the divided iterates as its admissible Newton coefficients. -/
theorem LocalEdge.coefficients (E : LocalEdge M ℓ) (hM : TowerAt M ℓ) (nab : QConnection M ℓ)
    (h : E.Differential hM nab) (v : Mlim M ℓ) :
    ∃ w : Exps ℓ.generators.val.card → Mlim M ℓ, SeriesCondition ℓ w ∧
      (∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν v) ∧
      ∀ r, E.value v r = seriesAt ℓ w r := by
  obtain ⟨L⟩ := lastOps_exists (M := M) (ℓ := ℓ) 0 0
  obtain ⟨w, ⟨hw, hwe⟩, _⟩ := series_unique_expansion ℓ hM _ (h.compatible v)
  refine ⟨w, hw, ?_, hwe⟩
  intro ν
  have hy : E.value v = seriesAt ℓ w := funext hwe
  apply Subtype.ext
  funext r
  apply (localTaylor_powUnit_zero_bijective (M := M) ℓ r).1
  exact (series_jet_value hM L w hw ν r).symm.trans
    ((congrArg (fun z => lastJet L ν z r) hy.symm).trans (localEdge_jet E hM nab h L ν v r))

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. Division is unique on a finite
projective tower, so the coefficients of a differential transport give factorial
quasi-nilpotence, including eventual vanishing of every divided iterate. -/
theorem LocalEdge.quasiNilpotent (E : LocalEdge M ℓ) (hM : TowerAt M ℓ) (nab : QConnection M ℓ)
    (h : E.Differential hM nab) : nab.IsFactorialQN where
  divisible ν v := by
    obtain ⟨w, _, hw, _⟩ := E.coefficients hM nab h v
    exact ⟨w ν, hw ν⟩
  eventually_zero v r := by
    obtain ⟨w, hw, hw', _⟩ := E.coefficients hM nab h v
    obtain ⟨n, hn⟩ := (SeriesCondition_def ℓ w).mp hw r
    refine ⟨n, fun ν hν y hy => ?_⟩
    have eq := localTaylor_b_cancel hM ν (hy.trans (hw' ν).symm)
    rw [eq]
    exact hn ν hν

end


section

open Masullo.PartII.Chapter2
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private def localTaylor_res (a : ℕ) (r : ℕ+) : BV (labelPresentation ℓ) a →+* (cosimp R ⟨ℓ, r⟩).obj ⦋a⦌ :=
  Ideal.Quotient.mk (show Ideal (BV (labelPresentation ℓ) a) from
    ((labelPresentation ℓ).blocks a).fractional.G r.val)

/-- The additive homomorphism underlying reduction of precision on a scalar-extended module. -/
@[expose] def localPowTransAdd (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s) :
    powModule M ℓ a s →+ powModule M ℓ a r :=
  ((pullSwap (cosimpMap R (precisionHom ℓ h)) (M' := M.obj (op ⟨ℓ, s⟩))
    (0 : Fin (a + 1)) ≪≫ pullMapIso (B := cosimp R ⟨ℓ, r⟩) (0 : Fin (a + 1))
      (@asIso _ _ _ _ _ (hM.bc h))).hom.hom.toAddMonoidHom).comp
    (((extendRestrictScalarsAdj ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom).unit.app
      (powModule M ℓ a s)).hom.toAddMonoidHom)

private theorem powTrans_smul (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (b : (cosimp R (⟨ℓ, s⟩ : Chart R)).obj ⦋a⦌) (v : powModule M ℓ a s) :
    powTrans ℓ hM a h (b • v) =
      ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom b • powTrans ℓ hM a h v := by
  let α := cosimpMap R (precisionHom ℓ h)
  let f := (α.app ⦋a⦌).hom
  let u := ((extendRestrictScalarsAdj f).unit.app (powModule M ℓ a s)).hom
  let e := (pullSwap α (M' := M.obj (op ⟨ℓ, s⟩)) (0 : Fin (a + 1)) ≪≫
    pullMapIso (B := cosimp R ⟨ℓ, r⟩) (0 : Fin (a + 1)) (@asIso _ _ _ _ _ (hM.bc h))).hom.hom
  exact (congrArg e (u.map_smul b v)).trans (e.map_smul (f b) (u v))

private theorem powTrans_pure (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (b : BV (labelPresentation ℓ) a) (v : systemModule M ℓ s) :
    powTrans ℓ hM a h (pureB M ℓ a s b v) =
      pureB M ℓ a r b (systemTrans M ℓ h v) :=
  (powTrans_smul ℓ hM a h (localTaylor_res ℓ a s b) (powUnit M ℓ a s v)).trans
    (congrArg₂ (· • ·) (Index.ringMap_precision ℓ ⦋a⦌ h b) (localTaylor_powTrans_unit ℓ hM a h v))

private theorem systemTrans_comp {r s t : ℕ+} (h : r ≤ s) (k : s ≤ t) (v : systemModule M ℓ t) :
    systemTrans M ℓ h (systemTrans M ℓ k v) = systemTrans M ℓ (h.trans k) v := by
  have he : (precisionHom ℓ k).op ≫ (precisionHom ℓ h).op = (precisionHom ℓ (h.trans k)).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (Chart.Hom.ext (Category.id_comp (𝟙 ℓ)))
  exact (PresheafOfModules.map_comp_apply M (precisionHom ℓ k).op
    (precisionHom ℓ h).op v).symm.trans (M.congr_map_apply he v)

private theorem localTaylor_diff_compat (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0) (i : Fin ℓ.generators.val.card)
    (y : ∀ r, powModule M ℓ 1 r) (hy : powCompat ℓ hM 1 y) :
    powCompat ℓ hM 1 (fun r => L.diff i r (y (r + 1))) := by
  intro r s h
  have hs : r + 1 ≤ s + 1 := Nat.add_le_add_right h 1
  let F := (L.diff i r).comp (localPowTransAdd ℓ hM 1 hs)
  let G := (localPowTransAdd ℓ hM 1 h).comp (L.diff i s)
  have e (z : powModule M ℓ 1 (s + 1)) : F z = G z := by
    let B := cosimp R (⟨ℓ, s + 1⟩ : Chart R)
    refine pull_induction (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom (systemModule M ℓ (s + 1))
      (P := fun z => F z = G z) (fun b v => ?_)
      (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) z
    have hb : ∃ b' : BV (labelPresentation ℓ) 1, localTaylor_res ℓ 1 (s + 1) b' = b :=
      Index.res_surjective (⟨⟨ℓ, s + 1⟩, ⦋1⦌⟩ : Index R) b
    obtain ⟨b', rfl⟩ := hb
    let D : BV (labelPresentation ℓ) 1 →+ BV (labelPresentation ℓ) 1 :=
      (fractionPartial ((labelPresentation ℓ).blocks 1) (finProdFinEquiv (Fin.last 1, i))).toAddMonoidHom
    let hr : r ≤ r + 1 := Nat.le_succ _
    let hs' : s ≤ s + 1 := Nat.le_succ _
    change L.diff i r (powTrans ℓ hM 1 hs (pureB M ℓ 1 (s + 1) b' v)) =
      powTrans ℓ hM 1 h (L.diff i s (pureB M ℓ 1 (s + 1) b' v))
    have e₁ := (congrArg (L.diff i r) (powTrans_pure ℓ hM 1 hs b' v)).trans
      (L.diff_spec i r b' (systemTrans M ℓ hs v))
    have e₂ := (congrArg (powTrans ℓ hM 1 h) (L.diff_spec i s b' v)).trans
      (powTrans_pure ℓ hM 1 h (D b') (systemTrans M ℓ hs' v))
    exact e₁.trans ((congrArg (pureB M ℓ 1 r (D b')) ((systemTrans_comp ℓ hr hs v).trans
      (systemTrans_comp ℓ h hs' v).symm)).trans e₂.symm)
  exact (congrArg (L.diff i r) (hy hs)).trans (e (y (s + 1)))

private theorem localTaylor_diff_commute (L : LastOps M ℓ 0 0)
    (i j : Fin ℓ.generators.val.card) (r : ℕ+) (z : powModule M ℓ 1 (r + 1 + 1)) :
    L.diff i r (L.diff j (r + 1) z) = L.diff j r (L.diff i (r + 1) z) := by
  let B := cosimp R (⟨ℓ, r + 1 + 1⟩ : Chart R)
  let p := B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let F := (L.diff i r).comp (L.diff j (r + 1))
  let G := (L.diff j r).comp (L.diff i (r + 1))
  change F z = G z
  refine pull_induction p.hom (systemModule M ℓ (r + 1 + 1))
    (P := fun w => F w = G w)
    (fun b v => ?_) (fun x y hx hy =>
      (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) z
  have hs : ∃ b' : BV (labelPresentation ℓ) 1, localTaylor_res ℓ 1 (r + 1 + 1) b' = b :=
    Index.res_surjective (⟨⟨ℓ, r + 1 + 1⟩, ⦋1⦌⟩ : Index R) b
  obtain ⟨b', rfl⟩ := hs
  change L.diff i r (L.diff j (r + 1) (pureB M ℓ 1 (r + 1 + 1) b' v)) =
    L.diff j r (L.diff i (r + 1) (pureB M ℓ 1 (r + 1 + 1) b' v))
  let U := (labelPresentation ℓ).blocks 1
  let d (i : Fin ℓ.generators.val.card) := fractionPartial U (finProdFinEquiv (Fin.last 1, i))
  let w := systemTrans M ℓ (show r + 1 ≤ r + 1 + 1 from Nat.le_succ (r + 1).val) v
  let w' := systemTrans M ℓ (show r ≤ r + 1 from Nat.le_succ r.val) w
  have e (i j : Fin ℓ.generators.val.card) :
      L.diff i r (L.diff j (r + 1) (pureB M ℓ 1 (r + 1 + 1) b' v)) =
        pureB M ℓ 1 r (d i (d j b')) w' :=
    (congrArg (L.diff i r) (L.diff_spec j (r + 1) b' v)).trans (L.diff_spec i r (d j b') w)
  exact (e i j).trans ((congrArg (fun b => pureB M ℓ 1 r b w')
    (fractionPartial_commute U (finProdFinEquiv (Fin.last 1, i))
      (finProdFinEquiv (Fin.last 1, j)) b')).trans (e j i).symm)
private theorem localTaylor_prod_step {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (f g : Fin n → G) (i : Fin n) (a : G), g i = f i * a →
      (∀ j, j ≠ i → g j = f j) → (∀ j, Commute a (f j)) →
      (List.ofFn g).prod = (List.ofFn f).prod * a
  | 0, _, _, i, _, _, _, _ => i.elim0
  | n + 1, f, g, i, a, hi, ho, hc => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_assoc]
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin n => g j.succ) = fun j => f j.succ :=
        funext fun j => ho _ (Fin.succ_ne_zero j)
      rw [ht, hi, mul_assoc]
      congr 1
      exact (Commute.list_prod_right _ _ (by
        intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact hc _)).eq
    | succ i =>
      rw [ho _ (Fin.succ_ne_zero i).symm]
      exact congrArg (f 0 * ·) (localTaylor_prod_step (fun j : Fin n => f j.succ)
        (fun j => g j.succ) i a hi (fun j hj => ho _ (fun h => hj (Fin.succ_injective _ h)))
        (fun _ => hc _))

/-- The multi-index with one in the specified coordinate and zeros elsewhere. -/
@[expose] def localTaylor_unitExponent {n : ℕ} (i : Fin n) : Exps n := Finsupp.single i 1

private theorem ordered_pow_step {G : Type*} [Monoid G] {n : ℕ} (g : Fin n → G)
    (hc : ∀ i j, Commute (g i) (g j)) (ν : Exps n) (i : Fin n) :
    (List.ofFn fun j => g j ^ (ν + localTaylor_unitExponent i) j).prod =
      (List.ofFn fun j => g j ^ ν j).prod * g i := by
  classical
  apply localTaylor_prod_step _ _ i
  · rw [show (ν + localTaylor_unitExponent i) i = ν i + 1 by
      exact congrArg (ν i + ·) Finsupp.single_eq_same, pow_succ]
  · intro j hj
    rw [show (ν + localTaylor_unitExponent i) j = ν j by
      exact (congrArg (ν j + ·) (Finsupp.single_eq_of_ne hj)).trans (Nat.add_zero _)]
  · intro j
    exact (hc i j).pow_right (ν j)

/-- A last-position derivative increments the multi-index of a Newton coefficient. -/
theorem localTaylor_jet_step (L : LastOps M ℓ 0 0) (i : Fin ℓ.generators.val.card)
    (ν : Exps ℓ.generators.val.card) (y : ∀ r, powModule M ℓ 1 r) (r : ℕ+) :
    lastJet L (ν + localTaylor_unitExponent i) y r =
      lastJet L ν (fun s => L.diff i s (y (s + 1))) r := by
  let d : Fin ℓ.generators.val.card → Function.End (∀ s, powModule M ℓ 1 s) :=
    fun j z s => L.diff j s (z (s + 1))
  have hc (j k : Fin ℓ.generators.val.card) : Commute (d j) (d k) :=
    funext fun z => funext fun s => localTaylor_diff_commute ℓ L j k s (z (s + 1 + 1))
  exact congrArg (fun k : Function.End (∀ s, powModule M ℓ 1 s) => L.ev r (k y r))
    (ordered_pow_step d hc ν i)

/-- Paper: Complete Equation (I.2.2.3.7), p. 62. Termwise Jackson differentiation of
admissible divided iterates gives the series of one more connection derivative. -/
theorem series_diff_divided (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (nab : QConnection M ℓ) (i : Fin ℓ.generators.val.card) (v : Mlim M ℓ)
    (u w : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hu : SeriesCondition ℓ u) (hw : SeriesCondition ℓ w)
    (hdu : ∀ ν, coeffScalar ℓ ν.b • u ν = nab.pow ν v)
    (hdw : ∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν (nab.D i v)) (r : ℕ+) :
    L.diff i r (seriesAt ℓ u (r + 1)) = seriesAt ℓ w r := by
  have huc : powCompat ℓ hM 1 (seriesAt ℓ u) := fun {_ _} h => seriesAt_compat ℓ hM u hu h
  have hwc : powCompat ℓ hM 1 (seriesAt ℓ w) := fun {_ _} h => seriesAt_compat ℓ hM w hw h
  have he : (fun s => L.diff i s (seriesAt ℓ u (s + 1))) = seriesAt ℓ w := by
    apply last_ext hM L _ _ (localTaylor_diff_compat ℓ hM L i _ huc) hwc
    intro ν s
    have hc (j k : Fin ℓ.generators.val.card) : Commute (nab.op j) (nab.op k) :=
      AddMonoidHom.ext (nab.commute j k)
    have hp : nab.pow (ν + localTaylor_unitExponent i) v = nab.pow ν (nab.D i v) :=
      congrArg (fun d : AddMonoid.End (Mlim M ℓ) => d v) (ordered_pow_step nab.op hc ν i)
    have hjetU (μ : Exps ℓ.generators.val.card) :
        lastJet L μ (seriesAt ℓ u) s = powUnit M ℓ 0 s ((nab.pow μ v).val s) :=
      (series_jet_value hM L u hu μ s).trans
        (congrArg (fun z : Mlim M ℓ => powUnit M ℓ 0 s (z.val s)) (hdu μ))
    have hjetW : lastJet L ν (seriesAt ℓ w) s = powUnit M ℓ 0 s ((nab.pow ν (nab.D i v)).val s) :=
      (series_jet_value hM L w hw ν s).trans
        (congrArg (fun z : Mlim M ℓ => powUnit M ℓ 0 s (z.val s)) (hdw ν))
    exact (localTaylor_jet_step ℓ L i ν (seriesAt ℓ u) s).symm.trans
      ((hjetU (ν + localTaylor_unitExponent i)).trans
        ((congrArg (fun z : Mlim M ℓ => powUnit M ℓ 0 s (z.val s)) hp).trans hjetW.symm))
  exact congrFun he r

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. Evaluation of a divided-iterate series
at equal positions gives its original section. -/
theorem series_eval_divided (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (nab : QConnection M ℓ) (v : Mlim M ℓ)
    (w : Exps ℓ.generators.val.card → Mlim M ℓ) (hw : SeriesCondition ℓ w)
    (hd : ∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν v) (r : ℕ+) :
    L.ev r (seriesAt ℓ w r) = powUnit M ℓ 0 r (v.val r) := by
  let d : Fin ℓ.generators.val.card → Function.End (∀ s, powModule M ℓ 1 s) :=
    fun i z s => L.diff i s (z (s + 1))
  have hz : (List.ofFn fun j => d j ^ ((0 : Exps ℓ.generators.val.card) j)).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    rw [Exps.zero_apply, pow_zero]
  have he : lastJet L (0 : Exps ℓ.generators.val.card) (seriesAt ℓ w) r = L.ev r (seriesAt ℓ w r) :=
    congrArg (fun k : Function.End (∀ s, powModule M ℓ 1 s) => L.ev r (k (seriesAt ℓ w) r)) hz
  have hpow : nab.pow 0 = 1 := by
    rw [QConnection.pow_def]
    apply List.prod_eq_one
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    rw [Exps.zero_apply, pow_zero]
  have hb : (0 : Exps ℓ.generators.val.card).b = 1 := by
    simp [Exps.b_def, Exps.zero_apply, bScalar]
  have hdiv := hd 0
  rw [hb, coeffScalar, map_one, map_one, one_smul, hpow] at hdiv
  have hj := series_jet_value hM L w hw 0 r
  rw [hb, coeffScalar, map_one, map_one, one_smul] at hj
  exact he.symm.trans (hj.trans (congrArg (fun z : Mlim M ℓ => powUnit M ℓ 0 r (z.val r)) hdiv))

end


section
open scoped TensorProduct

variable {D : Type} [Category D] (B : Dᵒᵖ ⥤ CommRingCat.{0})

private def localTensor_pull (M : PresheafOfModulesOfCommRing.{0} B) {X Z : Dᵒᵖ} (f : X ⟶ Z) :
    (ModuleCat.extendScalars (B.map f).hom).obj (M.obj X) ⟶ M.obj Z :=
  ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _).symm (M.map f)

private theorem localTensor_pull_homEquiv (M : PresheafOfModulesOfCommRing.{0} B) {X Z : Dᵒᵖ}
    (f : X ⟶ Z) :
    (ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _ (localTensor_pull B M f) =
      M.map f :=
  ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _).apply_symm_apply _

private theorem localTensor_pull_one_tmul (M : PresheafOfModulesOfCommRing.{0} B) {X Z : Dᵒᵖ}
    (f : X ⟶ Z) (x : M.obj X) :
    localTensor_pull B M f ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).unit.app _ x) =
      M.map f x := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{0} (B.map f).hom
  have h : adj.homEquiv _ _ (localTensor_pull B M f) = M.map f := localTensor_pull_homEquiv B M f
  calc
    _ = (adj.homEquiv _ _ (localTensor_pull B M f)) x := rfl
    _ = M.map f x := by rw [h]

private theorem localTensor_pull_tensor (M N : PresheafOfModulesOfCommRing.{0} B) {X Z : Dᵒᵖ}
    (f : X ⟶ Z) :
    localTensor_pull B (M ⊗ N) f =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (B.map f).hom) (M.obj X) (N.obj X) ≫
        (localTensor_pull B M f ⊗ₘ localTensor_pull B N f) := by
  apply ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _).injective
  rw [localTensor_pull_homEquiv]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  have hM := localTensor_pull_one_tmul B M f m
  have hN := localTensor_pull_one_tmul B N f n
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hM hN
  exact (congrArg₂ (fun a b => a ⊗ₜ b) hM hN).symm

end

section

variable {M N : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

/-- The tensor product at a fixed label is a finite projective tower, with the
base-change isomorphisms inherited from those of both factors. -/
theorem TowerAt.tensor (hM : TowerAt M ℓ) (hN : TowerAt N ℓ) : TowerAt (M ⊗ N) ℓ := by
  refine ⟨fun r => ?_, fun h => ?_⟩
  · obtain ⟨h₁,h₂⟩ := hM.fp r
    obtain ⟨h₃,h₄⟩ := hN.fp r
    let A := (chartRings0 R).obj (op ⟨ℓ,r⟩)
    exact ⟨inferInstanceAs (Module.Finite A (systemModule M ℓ r ⊗[A] systemModule N ℓ r)),
      inferInstanceAs (Module.Projective A (systemModule M ℓ r ⊗[A] systemModule N ℓ r))⟩
  · let f := (precisionHom ℓ h).op
    have h₁ : IsIso (localTensor_pull (chartRings0 R) M f) := hM.bc h
    have h₂ : IsIso (localTensor_pull (chartRings0 R) N f) := hN.bc h
    have h₃ : IsIso (localTensor_pull (chartRings0 R) M f ⊗ₘ localTensor_pull (chartRings0 R) N f) :=
      inferInstance
    have hδ : IsIso (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars ((chartRings0 R).map f).hom)
        (M.obj _) (N.obj _)) := by
      rw [← Functor.Monoidal.μIso_inv]
      infer_instance
    change IsIso (localTensor_pull (chartRings0 R) (M ⊗ N) f)
    rw [localTensor_pull_tensor]
    exact IsIso.comp_isIso' hδ h₃

/-- The edge maps of a stratification, restricted to a single label. -/
@[expose] def LocalEdge.ofStratified (X : Stratified R) (ℓ : Label R) : LocalEdge X.M ℓ :=
  ⟨fun r => (X.strat ⟨ℓ,r⟩).ε.hom⟩

/-- The edge values of a stratified module respect the transition maps on the tower. -/
theorem LocalEdge.ofStratified_compatible (X : Stratified R) (ℓ : Label R) (v : Mlim X.M ℓ) :
    powCompat ℓ (TowerAt.of_finiteCartesian X.cart ℓ) 1 ((LocalEdge.ofStratified X ℓ).value v) := by
  intro r s hrs
  let α := cosimpMap R (precisionHom ℓ hrs)
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let P := systemModule X.M ℓ s
  let Q := systemModule X.M ℓ r
  let adj := ModuleCat.extendRestrictScalarsAdj (α.app ⦋0⦌).hom
  let bc := (adj.homEquiv P Q).symm (X.M.map (precisionHom ℓ hrs).op)
  have hbc : bc.hom (localTaylor_tensor_unit (α.app ⦋0⦌).hom (v.val s)) = v.val r :=
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply bc (v.val s)).symm.trans
      ((congrArg (fun k => k.hom (v.val s)) ((adj.homEquiv P Q).apply_symm_apply _)).trans
        (v.property hrs).symm)
  let b := (ModuleCat.extendScalars (B.map θ).hom).map bc
  have he := congrArg b.hom (localTaylor_pullSwap_unit α 1 P (v.val s))
  have hv := he.trans (congrArg (fun w : Q => localTaylor_tensor_unit (B.map θ).hom w) hbc)
  let z := localTaylor_tensor_unit (α.app ⦋1⦌).hom
    (localTaylor_tensor_unit ((cosimp R (⟨ℓ,s⟩ : Chart R)).map θ).hom (v.val s))
  have hw := congrArg (fun k => k.hom z) (X.natural (precisionHom ℓ hrs))
  exact (congrArg (X.strat ⟨ℓ,r⟩).ε.hom.hom hv.symm).trans hw

/-- Tensor the edge maps using the strong monoidal scalar extension at each position. -/
@[expose] def LocalEdge.tensor (E : LocalEdge M ℓ) (F : LocalEdge N ℓ) : LocalEdge (M ⊗ N) ℓ where
  hom r := (pullTensor (cosimp R ⟨ℓ,r⟩) (systemModule M ℓ r) (systemModule N ℓ r) (1 : Fin 2)).hom ≫
    (E.hom r ⊗ₘ F.hom r) ≫
    (pullTensor (cosimp R ⟨ℓ,r⟩) (systemModule M ℓ r) (systemModule N ℓ r) (0 : Fin 2)).inv

/-- The tensor of stratification edge maps is the edge map of the tensor stratification. -/
theorem LocalEdge.tensor_ofStratified (X Y : Stratified R) (ℓ : Label R) :
    (LocalEdge.ofStratified X ℓ).tensor (LocalEdge.ofStratified Y ℓ) =
      LocalEdge.ofStratified (Stratified.tensor X Y) ℓ := by
  rfl

/-- Paper: Complete Equation (I.2.2.3.7), p. 62. If the finite edge maps realize the
divided Newton series, the differential and evaluation rules follow from the
series calculation. The same coefficient family can be used at every precision. -/
theorem LocalEdge.differential_of_series (E : LocalEdge M ℓ) (hM : TowerAt M ℓ)
    (nab : QConnection M ℓ) (hq : nab.IsFactorialQN)
    (he : ∀ v r, ∃ w : Exps ℓ.generators.val.card → Mlim M ℓ,
      (∀ ν, coeffScalar ℓ ν.b • w ν = nab.pow ν v) ∧ E.value v r = seriesAt ℓ w r) :
    E.Differential hM nab := by
  classical
  choose w hw using hq.divisible
  let a (v : Mlim M ℓ) (ν : Exps ℓ.generators.val.card) := w ν v
  have ha (v : Mlim M ℓ) (ν : Exps ℓ.generators.val.card) :
      coeffScalar ℓ ν.b • a v ν = nab.pow ν v := hw ν v
  have hc (v : Mlim M ℓ) : SeriesCondition ℓ (a v) := by
    intro r
    obtain ⟨k,hk⟩ := hq.eventually_zero v r
    exact ⟨k, fun ν hn => hk ν hn _ (ha v ν)⟩
  have hv (v : Mlim M ℓ) (r : ℕ+) : E.value v r = seriesAt ℓ (a v) r := by
    obtain ⟨z,hz,hze⟩ := he v r
    have hza : z = a v := funext fun ν => localTaylor_b_cancel hM ν ((hz ν).trans (ha v ν).symm)
    exact hze.trans (congrArg (fun z => seriesAt ℓ z r) hza)
  refine ⟨?_, ?_, ?_⟩
  · intro v r s h
    exact (hv v r).trans ((seriesAt_compat ℓ hM _ (hc v) h).trans
      (congrArg (powTrans ℓ hM 1 h) (hv v s).symm))
  · intro L v r
    exact (congrArg (L.ev r) (hv v r)).trans (series_eval_divided ℓ hM L nab v _ (hc v) (ha v) r)
  · intro L i v r
    exact (congrArg (L.diff i r) (hv v (r+1))).trans
      ((series_diff_divided ℓ hM L nab i v _ _ (hc v) (hc (nab.D i v)) (ha v) (ha (nab.D i v)) r).trans
        (hv (nab.D i v) r).symm)


end


section
open Masullo.Complete.Globalisation
variable {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] {U : ToricPresentation n T} {V : ToricPresentation m T'}

private theorem presentationMap_ext {g g' : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private theorem fractional_coeff (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[n]) :
    ToricPresentation.fractionalMap g (algebraMap P[n] (U.toAmbient.Bf U.J) x) =
      algebraMap P[m] (V.toAmbient.Bf V.J) (g.toRingHom x) := by
  rw [fractionalMap_eq_tensorMap, g.tensorMap_algebraMap]
end

section
variable {e : ℕ} {A : Type} [CommRing A] [Algebra S A] (U : ToricPresentation e A)

private theorem newton_scalar_regular (a : ℕ) (ν : Exps e) : IsLeftRegular (scalarB U a ν.c) := by
  classical
  let V := U.blocks a
  have hz : algebraMap S P[(a + 1) * e] ν.c ∈ adamsDenoms P[(a + 1) * e] := by
    rw [Exps.c_def, map_prod]
    refine Submonoid.prod_mem _ fun i _ => ?_
    rw [cScalar, map_prod]
    refine Submonoid.prod_mem _ fun m hm => ?_
    rw [map_pow]
    exact Submonoid.pow_mem _ (cyclotomic_mem_adamsDenoms _
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) _
  have reg (z : P[(a + 1) * e]) (hz : z ∈ adamsDenoms P[(a + 1) * e]) :
      IsLeftRegular (algebraMap P[(a + 1) * e] (V.toAmbient.Bf V.J) z) := by
    have hu := IsLocalization.map_units (Localization (adamsDenoms P[(a + 1) * e]))
      (⟨z, hz⟩ : adamsDenoms P[(a + 1) * e])
    intro x y hxy
    apply V.toAmbient.multiplication_injective V.J
    have he := congrArg (V.toAmbient.multiplication V.J) hxy
    simp only [map_mul, AlgHom.commutes] at he
    exact hu.mul_right_inj.mp he
  exact reg (algebraMap S P[(a + 1) * e] ν.c) hz

private theorem collapse_newton (F : BV U 1 →+* BV U 0)
    (hs : ∀ p, F (scalarB U 1 p) = scalarB U 0 p)
    (hv : ∀ i v, F (varB U 1 i v) = varB U 0 0 v) (ν : Exps e) :
    F (newtonB U ν) = if ν.deg = 0 then 1 else 0 := by
  have hn := congrArg F (newtonAt_spec U 1 0 1 (by decide) ν)
  rw [map_mul, hs] at hn
  change scalarB U 0 ν.c * F (newtonB U ν) = F (newtonNumeratorAt U 1 0 1 ν) at hn
  by_cases hd : ν.deg = 0
  · have hν : ν = 0 := by
      rw [Exps.deg_def, Finset.sum_eq_zero_iff] at hd
      exact DFunLike.ext _ _ fun i => hd i (Finset.mem_univ _)
    subst ν
    rw [Exps.c_zero, map_one, one_mul] at hn
    simp only [Exps.deg_zero, ite_true]
    exact hn.trans (by simp only [newtonNumeratorAt, Exps.zero_apply, Finset.range_zero,
      Finset.prod_empty, Finset.prod_const_one, map_one])
  · obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra! h
      exact hd (by simp only [Exps.deg_def, h, Finset.sum_const_zero])
    have hnum : F (newtonNumeratorAt U 1 0 1 ν) = 0 := by
      rw [newtonNumeratorAt, map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hi))
      rw [map_sub, map_mul, hv, hv, hs, pow_zero, map_one, one_mul, sub_self]
    rw [ite_eq_right hd]
    exact newton_scalar_regular U 0 ν (hn.trans (hnum.trans (mul_zero _).symm))
end

section
variable (ℓ : Label R)

private theorem labels_deg {a a' : SimplexCategory} (r : ℕ+) (θ : a ⟶ a')
    (b : Fin (a.len + 1)) (i : Fin ℓ.generators.val.card) :
    Index.Hom.labels (Index.degMap R (⟨ℓ, r⟩ : Chart R) θ) (finProdFinEquiv (b, i)) =
      finProdFinEquiv (θ.toOrderHom b, i) := by
  let V := ℓ.generators
  have he : (⟨(R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm i).val,
      (𝟙 ℓ : ℓ ⟶ ℓ).labels _ (V.val.equivFin.symm i).2⟩ : V.val) = V.val.equivFin.symm i := by
    apply Subtype.ext
    change (R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm i).val = _
    rw [R.map_id]
    rfl
  simp only [Index.Hom.labels, Equiv.symm_apply_apply]
  exact congrArg finProdFinEquiv (Prod.ext rfl
    ((congrArg V.val.equivFin he).trans (V.val.equivFin.apply_symm_apply i)))

private theorem init_res (r : ℕ+) (b : BV (labelPresentation ℓ) 0) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom
      (Index.res (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) b) =
    Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (initMap (labelPresentation ℓ) 0 b) := by
  let f := Index.degMap R (⟨ℓ, r⟩ : Chart R) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec f
  have hl : Index.Hom.labels f = initLabels (e := ℓ.generators.val.card) 0 := by
    funext i
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    have he : (b : Fin 1) = 0 := (show ∀ i : Fin 1, i = 0 from fun i => Subsingleton.elim i 0) b
    subst b
    exact (labels_deg ℓ r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) 0 j).trans
      (by simp only [initLabels, Equiv.symm_apply_apply]; rfl)
  have he : g = (exists_initMap (labelPresentation ℓ) 0).choose :=
    presentationMap_ext (hg.trans ((congrArg (fun l => (MvPolynomial.rename l (R := S)).toRingHom)
      hl).trans (exists_initMap (labelPresentation ℓ) 0).choose_spec.symm))
  subst g
  exact h b

private theorem degenerate_newton (r : ℕ+) (ν : Exps ℓ.generators.val.card) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.σ (0 : Fin 1))).hom
      (Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonB (labelPresentation ℓ) ν)) =
      if ν.deg = 0 then 1 else 0 := by
  let U := labelPresentation ℓ
  let f := Index.degMap R (⟨ℓ, r⟩ : Chart R) (SimplexCategory.σ (0 : Fin 1))
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec f
  let g' : PresentationMap (U.blocks 1).toAmbient (U.blocks 1).J
      (U.blocks 0).toAmbient (U.blocks 0).J := g
  have hg' : g'.toRingHom = (MvPolynomial.rename (Index.Hom.labels f) (R := S)).toRingHom := hg
  let F : BV U 1 →+* BV U 0 := ToricPresentation.fractionalMap g'
  have hs (p : S) : F (scalarB U 1 p) = scalarB U 0 p := by
    exact (fractional_coeff (U := U.blocks 1) (V := U.blocks 0) g' (algebraMap S P[(1 + 1) * ℓ.generators.val.card] p)).trans
      (congrArg (algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0))
        ((RingHom.congr_fun hg' _).trans ((MvPolynomial.rename (Index.Hom.labels f)).commutes p)))
  have hv (i : Fin 2) (v : Fin ℓ.generators.val.card) : F (varB U 1 i v) = varB U 0 0 v := by
    have he : g'.toRingHom (MvPolynomial.X (finProdFinEquiv (i, v))) =
        MvPolynomial.X (finProdFinEquiv (0, v)) := by
      rw [hg', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
        labels_deg ℓ r (SimplexCategory.σ (0 : Fin 1)) i v]
      have hσ : (SimplexCategory.σ (0 : Fin 1)).toOrderHom i = (0 : Fin 1) :=
        (show ∀ i : Fin 1, i = 0 from fun i => Subsingleton.elim i 0) _
      rw [hσ]
    exact (fractional_coeff (U := U.blocks 1) (V := U.blocks 0) g' (MvPolynomial.X (finProdFinEquiv (i, v)))).trans
      (congrArg (algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0)) he)
  have hF := collapse_newton U F hs hv ν
  let q := Ideal.Quotient.mk ((U.blocks 0).fractional.G r.val)
  exact (h _).trans ((congrArg q hF).trans (by split <;> first | exact map_one q | exact map_zero q))

end


section

open Masullo.PartII.Chapter2
variable {M N : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

/-- The bilinear product of two scalar-extended sections at the first position. -/
@[expose] def edgeProduct (a : ℕ) (r : ℕ+) (x : powModule M ℓ a r) (y : powModule N ℓ a r) :
    powModule (M ⊗ N) ℓ a r :=
  (pullTensor (cosimp R ⟨ℓ,r⟩) (systemModule M ℓ r) (systemModule N ℓ r) (0 : Fin (a+1))).inv.hom
    (x ⊗ₜ[((cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋a⦌)] y)

theorem edgeProduct_add_left (a : ℕ) (r : ℕ+) (x x' : powModule M ℓ a r) (y : powModule N ℓ a r) :
    edgeProduct a r (x+x') y = edgeProduct a r x y + edgeProduct a r x' y := by
  let A := (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋a⦌
  let f : (powModule M ℓ a r ⊗[A] powModule N ℓ a r) →ₗ[A] powModule (M ⊗ N) ℓ a r :=
    (pullTensor (cosimp R ⟨ℓ,r⟩) (systemModule M ℓ r) (systemModule N ℓ r) (0 : Fin (a+1))).inv.hom
  exact (congrArg f (TensorProduct.add_tmul x x' y)).trans (f.map_add (x ⊗ₜ y) (x' ⊗ₜ y))

theorem edgeProduct_add_right (a : ℕ) (r : ℕ+) (x : powModule M ℓ a r) (y y' : powModule N ℓ a r) :
    edgeProduct a r x (y+y') = edgeProduct a r x y + edgeProduct a r x y' := by
  let A := (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋a⦌
  let f : (powModule M ℓ a r ⊗[A] powModule N ℓ a r) →ₗ[A] powModule (M ⊗ N) ℓ a r :=
    (pullTensor (cosimp R ⟨ℓ,r⟩) (systemModule M ℓ r) (systemModule N ℓ r) (0 : Fin (a+1))).inv.hom
  exact (congrArg f (TensorProduct.tmul_add x y y')).trans (f.map_add (x ⊗ₜ y) (x ⊗ₜ y'))

theorem edgeProduct_smul_left (a : ℕ) (r : ℕ+) (b : (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋a⦌)
    (x : powModule M ℓ a r) (y : powModule N ℓ a r) :
    edgeProduct a r (b • x) y = b • edgeProduct a r x y := by
  let A := (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋a⦌
  let f : (powModule M ℓ a r ⊗[A] powModule N ℓ a r) →ₗ[A] powModule (M ⊗ N) ℓ a r :=
    (pullTensor (cosimp R ⟨ℓ,r⟩) (systemModule M ℓ r) (systemModule N ℓ r) (0 : Fin (a+1))).inv.hom
  exact (congrArg f (TensorProduct.smul_tmul' b x y)).trans (f.map_smul b (x ⊗ₜ y))

theorem edgeProduct_smul_right (a : ℕ) (r : ℕ+) (b : (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋a⦌)
    (x : powModule M ℓ a r) (y : powModule N ℓ a r) :
    edgeProduct a r x (b • y) = b • edgeProduct a r x y := by
  let A := (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋a⦌
  let f : (powModule M ℓ a r ⊗[A] powModule N ℓ a r) →ₗ[A] powModule (M ⊗ N) ℓ a r :=
    (pullTensor (cosimp R ⟨ℓ,r⟩) (systemModule M ℓ r) (systemModule N ℓ r) (0 : Fin (a+1))).inv.hom
  exact (congrArg f (TensorProduct.tmul_smul b x y)).trans (f.map_smul b (x ⊗ₜ y))

/-- The product of pure generators is the scalar-extension generator of the tensor. -/
theorem edgeProduct_gen (a : ℕ) (r : ℕ+) (x : systemModule M ℓ r) (y : systemModule N ℓ r) :
    edgeProduct a r (powUnit M ℓ a r x) (powUnit N ℓ a r y) =
      powUnit (M ⊗ N) ℓ a r (x ⊗ₜ[(chartRings0 R).obj (op ⟨ℓ,r⟩)] y) := by
  let e := pullTensor (cosimp R ⟨ℓ,r⟩) (systemModule M ℓ r) (systemModule N ℓ r) (0 : Fin (a+1))
  let z := powUnit (M ⊗ N) ℓ a r (x ⊗ₜ[(chartRings0 R).obj (op ⟨ℓ,r⟩)] y)
  have h : e.hom.hom z =
      (powUnit M ℓ a r x) ⊗ₜ[((cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋a⦌)] (powUnit N ℓ a r y) := by
    rfl
  exact (congrArg e.inv.hom h.symm).trans (e.hom_inv_id_apply z)

private theorem edgeProduct_pure (a : ℕ) (r : ℕ+) (b c : BV (labelPresentation ℓ) a)
    (x : systemModule M ℓ r) (y : systemModule N ℓ r) :
    edgeProduct a r (pureB M ℓ a r b x) (pureB N ℓ a r c y) =
      pureB (M ⊗ N) ℓ a r (b*c) (x ⊗ₜ[(chartRings0 R).obj (op ⟨ℓ,r⟩)] y) := by
  change edgeProduct a r (localTaylor_res ℓ a r b • powUnit M ℓ a r x)
    (localTaylor_res ℓ a r c • powUnit N ℓ a r y) =
      localTaylor_res ℓ a r (b*c) • powUnit (M ⊗ N) ℓ a r (x ⊗ₜ y)
  rw [edgeProduct_smul_left, edgeProduct_smul_right, edgeProduct_gen, map_mul, mul_smul]

/-- On each precision the value of a tensor of local edge maps is the product of
their values on the two pure tensor factors. -/
theorem LocalEdge.tensor_value (E : LocalEdge M ℓ) (F : LocalEdge N ℓ)
    (v : Mlim M ℓ) (w : Mlim N ℓ) (z : Mlim (M ⊗ N) ℓ) (r : ℕ+)
    (hz : z.val r = v.val r ⊗ₜ[(chartRings0 R).obj (op ⟨ℓ,r⟩)] w.val r) :
    (E.tensor F).value z r = edgeProduct 1 r (E.value v r) (F.value w r) := by
  let G : systemModule (M ⊗ N) ℓ r → powModule (M ⊗ N) ℓ 1 r :=
    fun t => ((E.tensor F).hom r).hom (pullGen
      ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom _ t)
  exact (congrArg G hz).trans (by rfl)

/-- The local edge value at a fixed precision is additive in the degree zero section. -/
@[expose] def LocalEdge.valueAdd (E : LocalEdge M ℓ) (r : ℕ+) : Mlim M ℓ →+ powModule M ℓ 1 r where
  toFun v := E.value v r
  map_zero' := by
    change (E.hom r).hom (pullGen _ _ (0 : systemModule M ℓ r)) = 0
    let e := (E.hom r).hom
    exact (congrArg e (map_zero (pullGen _ _))).trans e.map_zero
  map_add' v w := by
    change (E.hom r).hom (pullGen _ _ (v.val r + w.val r)) = _
    exact (congrArg (E.hom r).hom (map_add (pullGen _ _) (v.val r) (w.val r))).trans
      ((E.hom r).hom.map_add _ _)

theorem LocalEdge.value_add (E : LocalEdge M ℓ) (v w : Mlim M ℓ) (r : ℕ+) :
    E.value (v+w) r = E.value v r + E.value w r :=
  (E.valueAdd r).map_add _ _

theorem LocalEdge.value_eq (E : LocalEdge M ℓ) (r : ℕ+) (v w : Mlim M ℓ)
    (h : v.val r = w.val r) : E.value v r = E.value w r :=
  congrArg (fun z : systemModule M ℓ r => (E.hom r).hom (((ModuleCat.extendRestrictScalarsAdj
    ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom).unit.app
    (systemModule M ℓ r)).hom z)) h

/-- The local edge maps send a coefficient scalar to its second-position image. -/
theorem LocalEdge.value_smul (E : LocalEdge M ℓ) (a : coeffA ℓ) (v : Mlim M ℓ) (r : ℕ+) :
    E.value (a • v) r =
      ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (coeffProj ℓ r a) • E.value v r := by
  let f := ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  let P : ModuleCat ((cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋0⦌) := systemModule M ℓ r
  exact (congrArg (E.hom r).hom ((pullGen f P).map_smulₛₗ (coeffProj ℓ r a) (v.val r))).trans
    ((E.hom r).hom.map_smul _ _)

private theorem edgeProduct_induction (a : ℕ) (r : ℕ+)
    (P : powModule M ℓ a r → powModule N ℓ a r → Prop)
    (hp : ∀ b c x y, P (pureB M ℓ a r b x) (pureB N ℓ a r c y))
    (ha : ∀ x x' y, P x y → P x' y → P (x+x') y)
    (hb : ∀ x y y', P x y → P x y' → P x (y+y'))
    (x : powModule M ℓ a r) (y : powModule N ℓ a r) : P x y := by
  let p := ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom
  refine pull_induction p (systemModule M ℓ r) (P := fun x => P x y) (fun b v => ?_)
    (fun x x' hx hx' => ha x x' y hx hx') x
  obtain ⟨b',rfl⟩ := Index.res_surjective (⟨⟨ℓ,r⟩,⦋a⦌⟩ : Index R) b
  refine pull_induction p (systemModule N ℓ r) (P := fun y => P (pureB M ℓ a r b' v) y)
    (fun c w => ?_) (fun y y' hy hy' => hb _ y y' hy hy') y
  obtain ⟨c',rfl⟩ := Index.res_surjective (⟨⟨ℓ,r⟩,⦋a⦌⟩ : Index R) c
  exact hp b' c' v w

/-- Reduction in precision commutes with the product of scalar-extended sections. -/
theorem powTrans_edgeProduct (hM : TowerAt M ℓ) (hN : TowerAt N ℓ) (a : ℕ)
    {r s : ℕ+} (h : r ≤ s) (x : powModule M ℓ a s) (y : powModule N ℓ a s) :
    powTrans ℓ (hM.tensor hN) a h (edgeProduct a s x y) =
      edgeProduct a r (powTrans ℓ hM a h x) (powTrans ℓ hN a h y) := by
  let pM := localPowTransAdd ℓ hM a h
  let pN := localPowTransAdd ℓ hN a h
  let pT := localPowTransAdd ℓ (hM.tensor hN) a h
  change pT (edgeProduct a s x y) = edgeProduct a r (pM x) (pN y)
  apply edgeProduct_induction a s (fun x y => pT (edgeProduct a s x y) = edgeProduct a r (pM x) (pN y))
    _ _ _ x y
  · intro b c v w
    change powTrans ℓ (hM.tensor hN) a h (edgeProduct a s (pureB M ℓ a s b v) (pureB N ℓ a s c w)) =
      edgeProduct a r (powTrans ℓ hM a h (pureB M ℓ a s b v)) (powTrans ℓ hN a h (pureB N ℓ a s c w))
    refine (congrArg (powTrans ℓ (hM.tensor hN) a h) (edgeProduct_pure a s b c v w)).trans ?_
    refine (powTrans_pure ℓ (hM.tensor hN) a h (b*c) _).trans ?_
    have ht : systemTrans (M ⊗ N) ℓ h (v ⊗ₜ[(chartRings0 R).obj (op ⟨ℓ,s⟩)] w) =
        systemTrans M ℓ h v ⊗ₜ[(chartRings0 R).obj (op ⟨ℓ,r⟩)] systemTrans N ℓ h w :=
      PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (M₁ := M) (M₂ := N) (precisionHom ℓ h).op v w
    exact (congrArg (pureB (M ⊗ N) ℓ a r (b*c)) ht).trans
      ((edgeProduct_pure a r b c _ _).symm.trans
        (congrArg₂ (edgeProduct a r) (powTrans_pure ℓ hM a h b v).symm (powTrans_pure ℓ hN a h c w).symm))
  · intro x x' y hx hx'
    simp only [edgeProduct_add_left, map_add, hx, hx']
  · intro x y y' hy hy'
    simp only [edgeProduct_add_right, map_add, hy, hy']

private theorem last_eval_pure_scalar (L : LastOps M ℓ 0 0) (r : ℕ+)
    (b : BV (labelPresentation ℓ) 1) (v : systemModule M ℓ r) :
    L.ev r (pureB M ℓ 1 r b v) =
      ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.σ (0 : Fin 1))).hom
        (localTaylor_res ℓ 1 r b) • powUnit M ℓ 0 r v := by
  let B := cosimp R (⟨ℓ,r⟩ : Chart R)
  let p := (B.map (SimplexCategory.σ (0 : Fin 1))).hom
  let U := labelPresentation ℓ
  let res := localTaylor_res ℓ 1 r
  let u : BV U 1 →+ powModule M ℓ 1 r :=
    { toFun b := pureB M ℓ 1 r b v
      map_zero' := (congrArg (fun b => b • powUnit M ℓ 1 r v) (map_zero res)).trans (zero_smul _ _)
      map_add' := fun b c => (congrArg (fun b => b • powUnit M ℓ 1 r v) (map_add res b c)).trans
        (add_smul _ _ _) }
  let t := (L.ev r).comp u
  have hinit (a : BV U 0) : p (res (initMap U 0 a)) = localTaylor_res ℓ 0 r a := by
    let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)
    have h : θ ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by decide
    have he : B.map θ ≫ B.map (SimplexCategory.σ (0 : Fin 1)) = 𝟙 (B.obj ⦋0⦌) := by
      rw [← B.map_comp, h, B.map_id]
    exact (congrArg p (init_res ℓ r a).symm).trans
      (congrArg (fun f : B.obj ⦋0⦌ ⟶ B.obj ⦋0⦌ => f.hom (localTaylor_res ℓ 0 r a)) he)
  have hterm (ν : Exps ℓ.generators.val.card) (a : BV U 0) :
      t (initMap U 0 a * newtonB U ν) =
        p (res (initMap U 0 a * newtonB U ν)) • powUnit M ℓ 0 r v := by
    have he : p (res (initMap U 0 a * newtonB U ν)) =
        localTaylor_res ℓ 0 r a * (if ν.deg = 0 then 1 else 0) :=
      ((congrArg p (res.map_mul _ _)).trans (p.map_mul _ _)).trans
        (congrArg₂ (· * ·) (hinit a) (degenerate_newton ℓ r ν))
    exact (L.ev_spec r ν a v).trans ((congrArg (fun b => b • powUnit M ℓ 0 r v) he).trans (by
      split <;> simp only [mul_one, mul_zero, zero_smul] <;> rfl)).symm
  obtain ⟨f,hf⟩ := (newton_basis_last U 0 (0 : Fin 1)).2 b
  change t b = p (res b) • powUnit M ℓ 0 r v
  rw [← hf]
  change t (∑ ν ∈ f.support, initMap U 0 (f ν) * newtonB U ν) =
    p (res (∑ ν ∈ f.support, initMap U 0 (f ν) * newtonB U ν)) • powUnit M ℓ 0 r v
  rw [map_sum, map_sum, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun ν _ => hterm ν (f ν)

/-- Paper: Complete Theorem I.2.2.3.3, pp. 61–62. Diagonal evaluation of the tensor
of two first-diagonal sections is the tensor of their evaluations. This is the
multiplicativity of restriction along the diagonal, in the Newton-series model. -/
theorem last_eval_edgeProduct (L : LastOps M ℓ 0 0) (K : LastOps N ℓ 0 0)
    (T : LastOps (M ⊗ N) ℓ 0 0) (r : ℕ+) (x : powModule M ℓ 1 r) (y : powModule N ℓ 1 r) :
    T.ev r (edgeProduct 1 r x y) = edgeProduct 0 r (L.ev r x) (K.ev r y) := by
  apply edgeProduct_induction 1 r (fun x y => T.ev r (edgeProduct 1 r x y) =
    edgeProduct 0 r (L.ev r x) (K.ev r y)) _ _ _ x y
  · intro b c v w
    let p := ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.σ (0 : Fin 1))).hom
    refine (congrArg (T.ev r) (edgeProduct_pure 1 r b c v w)).trans ?_
    refine (last_eval_pure_scalar T r (b*c) _).trans ?_
    have hp := (congrArg p ((localTaylor_res ℓ 1 r).map_mul b c)).trans
      (p.map_mul (localTaylor_res ℓ 1 r b) (localTaylor_res ℓ 1 r c))
    rw [hp, mul_smul]
    rw [last_eval_pure_scalar L, last_eval_pure_scalar K, edgeProduct_smul_left, edgeProduct_smul_right,
      edgeProduct_gen]
  · intro x x' y hx hx'
    simp only [edgeProduct_add_left, map_add, hx, hx']
  · intro x y y' hy hy'
    simp only [edgeProduct_add_right, map_add, hy, hy']

private theorem coeffHX_position (i : Fin ℓ.generators.val.card) (r : ℕ+) :
    ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (coeffProj ℓ r (coeffHX ℓ i)) =
      localTaylor_res ℓ 1 r (algebraMap P[(1+1) * ℓ.generators.val.card] (BV (labelPresentation ℓ) 1)
        (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv (Fin.last 1, i)))) := by
  let U := labelPresentation ℓ
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)
  let f := Index.degMap R (⟨ℓ,r⟩ : Chart R) θ
  obtain ⟨g,hg,hgr⟩ := Index.ringMap_spec f
  let b : P[(0+1)*ℓ.generators.val.card] :=
    MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))
  have hb : coeffProj ℓ r (coeffHX ℓ i) = localTaylor_res ℓ 0 r (algebraMap _ _ b) := rfl
  refine (congrArg ((cosimp R (⟨ℓ,r⟩ : Chart R)).map θ).hom hb).trans ?_
  refine (hgr (algebraMap _ _ b)).trans ?_
  refine congrArg (localTaylor_res ℓ 1 r) ((fractional_coeff g b).trans ?_)
  apply congrArg (algebraMap P[(1+1)*ℓ.generators.val.card] (BV U 1))
  change g.toRingHom (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))) = _
  rw [hg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.rename_C,
    MvPolynomial.rename_X, labels_deg ℓ r θ 0 i]
  rfl

private theorem pureB_add_coeff (a : ℕ) (r : ℕ+) (b c : BV (labelPresentation ℓ) a)
    (v : systemModule M ℓ r) : pureB M ℓ a r (b+c) v = pureB M ℓ a r b v + pureB M ℓ a r c v :=
  (congrArg (fun b => b • powUnit M ℓ a r v) ((localTaylor_res ℓ a r).map_add b c)).trans (add_smul _ _ _)

private theorem pureB_mul_coeff (a : ℕ) (r : ℕ+) (b c : BV (labelPresentation ℓ) a)
    (v : systemModule M ℓ r) : pureB M ℓ a r (b*c) v = localTaylor_res ℓ a r b • pureB M ℓ a r c v :=
  (congrArg (fun b => b • powUnit M ℓ a r v) ((localTaylor_res ℓ a r).map_mul b c)).trans (mul_smul _ _ _)

private theorem last_diff_edgeProduct_pure (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (L : LastOps M ℓ 0 0) (K : LastOps N ℓ 0 0) (T : LastOps (M ⊗ N) ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (b c : BV (labelPresentation ℓ) 1)
    (v : systemModule M ℓ (r+1)) (w : systemModule N ℓ (r+1)) :
    let x := pureB M ℓ 1 (r+1) b v
    let y := pureB N ℓ 1 (r+1) c w
    T.diff i r (edgeProduct 1 (r+1) x y) =
      edgeProduct 1 r (L.diff i r x) (powTrans ℓ hN 1 (show r ≤ r+1 from Nat.le_succ r.val) y) +
      edgeProduct 1 r (powTrans ℓ hM 1 (show r ≤ r+1 from Nat.le_succ r.val) x) (K.diff i r y) +
      ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
        (coeffProj ℓ r (coeffHX ℓ i)) • edgeProduct 1 r (L.diff i r x) (K.diff i r y) := by
  intro x y
  let hr : r ≤ r+1 := Nat.le_succ r.val
  let k : (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋1⦌ :=
    ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (coeffProj ℓ r (coeffHX ℓ i))
  let U := labelPresentation ℓ
  let d : BV (labelPresentation ℓ) 1 → BV (labelPresentation ℓ) 1 :=
    fun b => fractionPartial (U.blocks 1) (finProdFinEquiv (Fin.last 1, i)) b
  let k' : BV (labelPresentation ℓ) 1 := algebraMap P[(1+1)*ℓ.generators.val.card] (BV U 1)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv (Fin.last 1, i)))
  let v' := systemTrans M ℓ hr v
  let w' := systemTrans N ℓ hr w
  let z : systemModule (M ⊗ N) ℓ r := v' ⊗ₜ[(chartRings0 R).obj (op ⟨ℓ,r⟩)] w'
  have htr : systemTrans (M ⊗ N) ℓ hr (v ⊗ₜ[(chartRings0 R).obj (op ⟨ℓ,r+1⟩)] w) = z :=
    PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (M₁ := M) (M₂ := N)
      (precisionHom ℓ hr).op v w
  have hmul : d (b*c) = d b * c + b * d c + k' * (d b * d c) := by
    rw [show d (b*c) = d b * c + (b + k' * d b) * d c from
      fractionPartial_mul (U.blocks 1) (finProdFinEquiv (Fin.last 1,i)) b c]
    ring
  have hlhs : T.diff i r (edgeProduct 1 (r+1) (pureB M ℓ 1 (r+1) b v) (pureB N ℓ 1 (r+1) c w)) =
      pureB (M ⊗ N) ℓ 1 r (d b * c) z + pureB (M ⊗ N) ℓ 1 r (b * d c) z +
        k • pureB (M ⊗ N) ℓ 1 r (d b * d c) z := by
    refine (congrArg (T.diff i r) (edgeProduct_pure 1 (r+1) b c v w)).trans ?_
    refine (T.diff_spec i r (b*c) _).trans ?_
    refine (congrArg₂ (pureB (M ⊗ N) ℓ 1 r) hmul htr).trans ?_
    rw [pureB_add_coeff, pureB_add_coeff, pureB_mul_coeff 1 r k' (d b * d c) z]
    exact congrArg (fun a => pureB (M ⊗ N) ℓ 1 r (d b * c) z +
      pureB (M ⊗ N) ℓ 1 r (b * d c) z + a • pureB (M ⊗ N) ℓ 1 r (d b * d c) z)
      (coeffHX_position i r).symm
  refine hlhs.trans ?_
  have hv := L.diff_spec i r b v
  have hw := K.diff_spec i r c w
  have pv := powTrans_pure ℓ hM 1 hr b v
  have pw := powTrans_pure ℓ hN 1 hr c w
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      ((edgeProduct_pure 1 r (d b) c v' w').symm.trans (congrArg₂ (edgeProduct 1 r) hv.symm pw.symm))
      ((edgeProduct_pure 1 r b (d c) v' w').symm.trans (congrArg₂ (edgeProduct 1 r) pv.symm hw.symm)))
    (congrArg (fun z : powModule (M ⊗ N) ℓ 1 r => k • z) ((edgeProduct_pure 1 r (d b) (d c) v' w').symm.trans
      (congrArg₂ (edgeProduct 1 r) hv.symm hw.symm)))

/-- Paper: Complete Equation (I.2.2.3.8), p. 62. The Jackson product rule on the
scalar-extended modules over the first diagonal, before evaluating at equal
positions. Each derivative lowers the precision by one. -/
theorem last_diff_edgeProduct (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (L : LastOps M ℓ 0 0) (K : LastOps N ℓ 0 0) (T : LastOps (M ⊗ N) ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (x : powModule M ℓ 1 (r+1))
    (y : powModule N ℓ 1 (r+1)) :
    T.diff i r (edgeProduct 1 (r+1) x y) =
      edgeProduct 1 r (L.diff i r x) (powTrans ℓ hN 1 (show r ≤ r+1 from Nat.le_succ r.val) y) +
      edgeProduct 1 r (powTrans ℓ hM 1 (show r ≤ r+1 from Nat.le_succ r.val) x) (K.diff i r y) +
      ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
        (coeffProj ℓ r (coeffHX ℓ i)) • edgeProduct 1 r (L.diff i r x) (K.diff i r y) := by
  let hr : r ≤ r+1 := Nat.le_succ r.val
  let pM := localPowTransAdd ℓ hM 1 hr
  let pN := localPowTransAdd ℓ hN 1 hr
  let k := ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
    (coeffProj ℓ r (coeffHX ℓ i))
  change T.diff i r (edgeProduct 1 (r+1) x y) =
    edgeProduct 1 r (L.diff i r x) (pN y) + edgeProduct 1 r (pM x) (K.diff i r y) +
      k • edgeProduct 1 r (L.diff i r x) (K.diff i r y)
  apply edgeProduct_induction 1 (r+1) (fun x y =>
    T.diff i r (edgeProduct 1 (r+1) x y) =
      edgeProduct 1 r (L.diff i r x) (pN y) + edgeProduct 1 r (pM x) (K.diff i r y) +
        k • edgeProduct 1 r (L.diff i r x) (K.diff i r y)) _ _ _ x y
  · intro b c v w
    exact last_diff_edgeProduct_pure hM hN L K T i r b c v w
  · intro x x' y hx hx'
    simp only [edgeProduct_add_left, map_add, smul_add, hx, hx']
    abel
  · intro x y y' hy hy'
    simp only [edgeProduct_add_right, map_add, smul_add, hy, hy']
    abel

end

section
open Masullo.ADII.Scholze.RelativeNerve Masullo.Complete.Globalisation

private theorem shift_rename {n m : ℕ} (u : Fin n → Fin m) (i : Fin n) (j : Fin m)
    (hu : ∀ k, u k = j ↔ k = i) (x : P[n]) :
    MvPolynomial.rename u (jacksonShift i x) = jacksonShift j (MvPolynomial.rename u x) := by
  suffices h : (MvPolynomial.rename u).comp (jacksonShift i) =
      (jacksonShift j).comp (MvPolynomial.rename u) from DFunLike.congr_fun h x
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, jacksonShift, MvPolynomial.rename_X, MvPolynomial.aeval_X,
    apply_ite (MvPolynomial.rename u), map_mul, MvPolynomial.rename_C, hu]

private theorem jackson_rename {n m : ℕ} (u : Fin n → Fin m) (i : Fin n) (j : Fin m)
    (hu : ∀ k, u k = j ↔ k = i) (x : P[n]) :
    MvPolynomial.rename u (jacksonPolynomial i x) =
      jacksonPolynomial j (MvPolynomial.rename u x) := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero j))
  have hd := congrArg (MvPolynomial.rename u) (jacksonPolynomial_difference i x)
  rw [map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, (hu i).mpr rfl,
    map_sub, shift_rename u i j hu] at hd
  rw [hd, jacksonPolynomial_difference]

private theorem denominator_partial_zero {n : ℕ} (i : Fin n) {s : P[n]} (hs : s ∈ adamsDenoms P[n]) :
    jacksonPolynomial i s = 0 := by
  rw [adamsDenoms_def] at hs
  refine Submonoid.closure_induction (motive := fun x _ => jacksonPolynomial i x = 0) ?_ ?_ ?_ hs
  · rintro _ ⟨m, hm, rfl⟩
    exact polynomial_C i (Polynomial.cyclotomic m ℤ)
  · have h := polynomial_C i (1 : S)
    rwa [map_one] at h
  · intro a b ha hb hda hdb
    rw [jacksonPolynomial_mul, hda, hdb, zero_mul, mul_zero, add_zero]

private theorem regular_coefficient {n : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation n A) (z : P[n]) (hz : z ∈ adamsDenoms P[n]) :
    IsLeftRegular (algebraMap P[n] (U.toAmbient.Bf U.J) z) := by
  have hu := IsLocalization.map_units (Localization (adamsDenoms P[n])) (⟨z, hz⟩ : adamsDenoms P[n])
  intro x y hxy
  apply U.toAmbient.multiplication_injective U.J
  have he := congrArg (U.toAmbient.multiplication U.J) hxy
  simp only [map_mul, AlgHom.commutes] at he
  exact hu.mul_right_inj.mp he

private theorem fractional_rename_partial {n m : ℕ} {A B : Type}
    [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (U : ToricPresentation n A) (V : ToricPresentation m B)
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (u : Fin n → Fin m) (hg : g.toRingHom = (MvPolynomial.rename u (R := S)).toRingHom)
    (i : Fin n) (j : Fin m) (hu : ∀ k, u k = j ↔ k = i) (x : U.toAmbient.Bf U.J) :
    ToricPresentation.fractionalMap g (fractionPartial U i x) =
      fractionPartial V j (ToricPresentation.fractionalMap g x) := by
  let F := ToricPresentation.fractionalMap g
  let ι := algebraMap P[n] (U.toAmbient.Bf U.J)
  let κ := algebraMap P[m] (V.toAmbient.Bf V.J)
  have hc (b : P[n]) : F (ι b) = κ (MvPolynomial.rename u b) :=
    (fractional_coeff g b).trans (congrArg κ (RingHom.congr_fun hg b))
  have hd (b : P[n]) : F (fractionPartial U i (ι b)) = fractionPartial V j (F (ι b)) :=
    (congrArg F (fractionPartial_coeff U i b)).trans ((hc (jacksonPolynomial i b)).trans
      ((congrArg κ (jackson_rename u i j hu b)).trans
        ((fractionPartial_coeff V j (MvPolynomial.rename u b)).symm.trans
          (congrArg (fractionPartial V j) (hc b)).symm)))
  obtain ⟨s, hs, a, he⟩ := exists_clear U x
  have hs₀ : fractionPartial U i (ι s) = 0 :=
    (fractionPartial_coeff U i s).trans ((congrArg ι (denominator_partial_zero i hs)).trans (map_zero ι))
  have hs₁ : fractionPartial V j (F (ι s)) = 0 := (hd s).symm.trans
    ((congrArg F hs₀).trans (map_zero F))
  have h₀ : ι s * fractionPartial U i x = fractionPartial U i (ι a) := by
    have h := congrArg (fractionPartial U i) he
    rw [fractionPartial_mul, hs₀, zero_mul, mul_zero, add_zero, zero_add] at h
    exact h
  have he' : F (ι s) * F x = F (ι a) := (F.map_mul _ _).symm.trans (congrArg F he)
  have h₁ : F (ι s) * fractionPartial V j (F x) = fractionPartial V j (F (ι a)) := by
    have h := congrArg (fractionPartial V j) he'
    rw [fractionPartial_mul, hs₁, zero_mul, mul_zero, add_zero, zero_add] at h
    exact h
  have hs' : MvPolynomial.rename u s ∈ adamsDenoms P[m] :=
    (RingHom.congr_fun hg s) ▸ g.maps_adamsDenoms hs
  have hreg : IsLeftRegular (F (ι s)) := (hc s).symm ▸ regular_coefficient V _ hs'
  exact hreg (((F.map_mul _ _).symm.trans (congrArg F h₀)).trans ((hd a).trans h₁.symm))

private theorem posMap_partial {e : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation e A) (a : ℕ) (j : Fin (a + 1)) (i : Fin e) (x : BV U 0) :
    posMap U a j (fractionPartial (U.blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) x) =
      fractionPartial (U.blocks a) (finProdFinEquiv (j, i)) (posMap U a j x) := by
  let u := posLabels (e := e) a j
  have hu : Function.Injective u := by
    intro x y h
    obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨c, l⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [u, posLabels, Equiv.symm_apply_apply] at h
    have he : k = l := congrArg Prod.snd (finProdFinEquiv.injective h)
    exact congrArg finProdFinEquiv (Prod.ext
      ((show ∀ b c : Fin 1, b = c from fun b c => Subsingleton.elim b c) b c) he)
  have hpos : u (finProdFinEquiv ((0 : Fin 1), i)) = finProdFinEquiv (j, i) := by
    simp only [u, posLabels, Equiv.symm_apply_apply]
  exact fractional_rename_partial (U.blocks 0) (U.blocks a) (exists_posMap U a j).choose u
    (exists_posMap U a j).choose_spec _ _
    (fun k => ⟨fun hk => hu (hk.trans hpos.symm), fun hk => hk ▸ hpos⟩) x
end

section
variable (ℓ : Label R)

private theorem position_res (a : ℕ) (j : Fin (a + 1)) (r : ℕ+) (b : BV (labelPresentation ℓ) 0) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ j)).hom (localTaylor_res ℓ 0 r b) =
      localTaylor_res ℓ a r (posMap (labelPresentation ℓ) a j b) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋a⦌ j
  let f := Index.degMap R (⟨ℓ, r⟩ : Chart R) θ
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec f
  have hl : Index.Hom.labels f = posLabels (e := ℓ.generators.val.card) a j := by
    funext i
    obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact (labels_deg ℓ r θ b k).trans (by simp only [posLabels, Equiv.symm_apply_apply]; rfl)
  have he : g = (exists_posMap (labelPresentation ℓ) a j).choose :=
    presentationMap_ext (hg.trans ((congrArg (fun l => (MvPolynomial.rename l (R := S)).toRingHom)
      hl).trans (exists_posMap (labelPresentation ℓ) a j).choose_spec.symm))
  subst g
  exact h b

open Masullo.ADII.Scholze.RelativeNerve in
private theorem scalar_representative (a : coeffA ℓ) (i : Fin ℓ.generators.val.card) (r : ℕ+) :
    ∃ b : BV (labelPresentation ℓ) 0,
      coeffProj ℓ (r + 1) a = localTaylor_res ℓ 0 (r + 1) b ∧
      coeffProj ℓ r a = localTaylor_res ℓ 0 r b ∧
      coeffProj ℓ r (coeffPartial ℓ i a) =
        localTaylor_res ℓ 0 r (fractionPartial ((labelPresentation ℓ).blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) b) := by
  let U := (labelPresentation ℓ).blocks 0
  let X := U.fractional
  let j := finProdFinEquiv ((0 : Fin 1), i)
  let x : X.HSystem.limit := a
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val (3 * (3 * r.val + 1)))
  have ha (s : ℕ+) (h : 3 * s.val ≤ 3 * (3 * r.val + 1)) :
      coeffProj ℓ s a = localTaylor_res ℓ 0 s b := by
    change Ideal.Quotient.factor (X.H_three_le_G s.val) (x.val (3 * s.val)) = _
    exact (congrArg (Ideal.Quotient.factor (X.H_three_le_G s.val)) (Residue.lower X.HSystem h hb.symm)).trans
      (Ideal.Quotient.factor_mk _ _)
  have hd : ((envelopePartial U j a : X.HSystem.limit)).val (3 * r.val) =
      Ideal.Quotient.mk (X.H (3 * r.val)) (fractionPartial U j b) :=
    envelopePartial_residue U j (3 * r.val) a b hb.symm
  refine ⟨b, ha (r + 1) (by change 3 * (r.val + 1) ≤ _; omega), ha r (by omega), ?_⟩
  change Ideal.Quotient.factor (X.H_three_le_G r.val)
    ((envelopePartial U j a : X.HSystem.limit).val (3 * r.val)) = _
  exact (congrArg (Ideal.Quotient.factor (X.H_three_le_G r.val)) hd).trans (Ideal.Quotient.factor_mk _ _)
end

section
open Masullo.PartII.Chapter2
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ : Label R}

/-- The degree-zero generator respects the coefficient scalar action. -/
theorem localPowUnit_zero_smul (r : ℕ+) (a : (chartRings0 R).obj (op ⟨ℓ,r⟩))
    (v : systemModule M ℓ r) :
    powUnit M ℓ 0 r (a • v) = (show (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋0⦌ from a) • powUnit M ℓ 0 r v := by
  let B := cosimp R (⟨ℓ,r⟩ : Chart R)
  have h0 : B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1)) = 𝟙 (B.obj ⦋0⦌) := by
    rw [SimplexCategory.const_eq_id, B.map_id]
  let P : ModuleCat (B.obj ⦋0⦌) := systemModule M ℓ r
  let a' : B.obj ⦋0⦌ := a
  let u := pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1))).hom P
  have h := u.map_smulₛₗ a' (show P from v)
  exact h.trans (congrArg (fun b : B.obj ⦋0⦌ => b • powUnit M ℓ 0 r v)
    (congrArg (fun f : B.obj ⦋0⦌ ⟶ B.obj ⦋0⦌ => f.hom a') h0))

/-- Evaluating the second-position scalar applied to a first-position generator
amounts to the original scalar action on the degree zero generator. -/
theorem last_eval_scalar_gen (L : LastOps M ℓ 0 0) (a : coeffA ℓ) (r : ℕ+)
    (v : systemModule M ℓ r) :
    L.ev r (((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (coeffProj ℓ r a) • powUnit M ℓ 1 r v) =
      powUnit M ℓ 0 r (coeffProj ℓ r a • v) := by
  let B := cosimp R (⟨ℓ,r⟩ : Chart R)
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)
  let p := (B.map θ).hom
  let δ := (B.map (SimplexCategory.σ (0 : Fin 1))).hom
  obtain ⟨b,hb⟩ := Index.res_surjective (⟨⟨ℓ,r⟩,⦋0⦌⟩ : Index R) (coeffProj ℓ r a)
  have hpos : p (coeffProj ℓ r a) = localTaylor_res ℓ 1 r (posMap (labelPresentation ℓ) 1 1 b) :=
    (congrArg p hb.symm).trans (position_res ℓ 1 1 r b)
  have hmerge : B.map θ ≫ B.map (SimplexCategory.σ (0 : Fin 1)) = 𝟙 (B.obj ⦋0⦌) := by
    rw [← B.map_comp, show θ ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ by decide, B.map_id]
  have hd : δ (p (coeffProj ℓ r a)) = coeffProj ℓ r a :=
    congrArg (fun f : B.obj ⦋0⦌ ⟶ B.obj ⦋0⦌ => f.hom (coeffProj ℓ r a)) hmerge
  exact (congrArg (fun b => L.ev r (b • powUnit M ℓ 1 r v)) hpos).trans
    ((last_eval_pure_scalar L r (posMap (labelPresentation ℓ) 1 1 b) v).trans
      ((congrArg (fun b => b • powUnit M ℓ 0 r v) ((congrArg δ hpos.symm).trans hd)).trans (localPowUnit_zero_smul r (coeffProj ℓ r a) v).symm))

/-- The last-position derivative of the second-position coefficient acting on a
first-position generator differentiates the coefficient and reduces the generator. -/
theorem last_diff_scalar_gen (L : LastOps M ℓ 0 0) (a : coeffA ℓ)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (v : Mlim M ℓ) :
    L.diff i r (((cosimp R (⟨ℓ,r+1⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (coeffProj ℓ (r+1) a) • powUnit M ℓ 1 (r+1) (v.val (r+1))) =
      ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
        (coeffProj ℓ r (coeffPartial ℓ i a)) • powUnit M ℓ 1 r (v.val r) := by
  let U := labelPresentation ℓ
  let p (s : ℕ+) := ((cosimp R (⟨ℓ,s⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  obtain ⟨b,hb,_,hd⟩ := scalar_representative ℓ a i r
  have h₁ : p (r+1) (coeffProj ℓ (r+1) a) = localTaylor_res ℓ 1 (r+1) (posMap U 1 1 b) :=
    (congrArg (p (r+1)) hb).trans (position_res ℓ 1 1 (r+1) b)
  let d := fractionPartial (U.blocks 0) (finProdFinEquiv ((0 : Fin 1), i))
  let D := fractionPartial (U.blocks 1) (finProdFinEquiv (Fin.last 1, i))
  have h₂ : p r (coeffProj ℓ r (coeffPartial ℓ i a)) = localTaylor_res ℓ 1 r (D (posMap U 1 1 b)) :=
    (congrArg (p r) hd).trans ((position_res ℓ 1 1 r (d b)).trans
      (congrArg (localTaylor_res ℓ 1 r) (posMap_partial U 1 1 i b)))
  exact (congrArg (fun b => L.diff i r (b • powUnit M ℓ 1 (r+1) (v.val (r+1)))) h₁).trans
    ((L.diff_spec i r (posMap U 1 1 b) (v.val (r+1))).trans
      ((congrArg (pureB M ℓ 1 r (D (posMap U 1 1 b)))
        (v.property (show r ≤ r+1 from Nat.le_succ r.val)).symm).trans
        (congrArg (fun b => b • powUnit M ℓ 1 r (v.val r)) h₂.symm)))

end

section
open Masullo.PartII.Chapter2
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private theorem last_diff_product (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (a : BV (labelPresentation ℓ) 1)
    (z : powModule M ℓ 1 (r + 1)) :
    let U := (labelPresentation ℓ).blocks 1
    let j := finProdFinEquiv (Fin.last 1, i)
    let D : BV (labelPresentation ℓ) 1 →+ BV (labelPresentation ℓ) 1 := (fractionPartial U j).toAddMonoidHom
    let k := algebraMap P[(1 + 1) * ℓ.generators.val.card] (BV (labelPresentation ℓ) 1)
      (MvPolynomial.C h * MvPolynomial.X j)
    L.diff i r (localTaylor_res ℓ 1 (r + 1) a • z) =
      localTaylor_res ℓ 1 r (D a) • powTrans ℓ hM 1 (show r ≤ r + 1 from Nat.le_succ r.val) z +
      localTaylor_res ℓ 1 r (a + k * D a) • L.diff i r z := by
  intro U j D k
  let hrs : r ≤ r + 1 := Nat.le_succ _
  let F := (smulAddHom _ (powModule M ℓ 1 r) (localTaylor_res ℓ 1 r (D a))).comp
    (localPowTransAdd ℓ hM 1 hrs)
  let G := (smulAddHom _ (powModule M ℓ 1 r) (localTaylor_res ℓ 1 r (a + k * D a))).comp (L.diff i r)
  let H := (L.diff i r).comp (smulAddHom _ (powModule M ℓ 1 (r + 1)) (localTaylor_res ℓ 1 (r + 1) a))
  change H z = (F + G) z
  let B := cosimp R (⟨ℓ, r + 1⟩ : Chart R)
  refine pull_induction (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))).hom (systemModule M ℓ (r + 1))
    (P := fun w => H w = (F + G) w)
    (fun b v => ?_) (fun x y hx hy => (H.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans ((F + G).map_add x y).symm)) z
  have hs : ∃ b' : BV (labelPresentation ℓ) 1, localTaylor_res ℓ 1 (r + 1) b' = b :=
    Index.res_surjective (⟨⟨ℓ, r + 1⟩, ⦋1⦌⟩ : Index R) b
  obtain ⟨b', rfl⟩ := hs
  let v' := systemTrans M ℓ hrs v
  change L.diff i r (localTaylor_res ℓ 1 (r + 1) a • pureB M ℓ 1 (r + 1) b' v) =
    localTaylor_res ℓ 1 r (D a) • powTrans ℓ hM 1 hrs (pureB M ℓ 1 (r + 1) b' v) +
      localTaylor_res ℓ 1 r (a + k * D a) • L.diff i r (pureB M ℓ 1 (r + 1) b' v)
  have hd : D (a * b') = D a * b' + (a + k * D a) * D b' := fractionPartial_mul U j a b'
  have e₁ : L.diff i r (localTaylor_res ℓ 1 (r + 1) a • pureB M ℓ 1 (r + 1) b' v) =
      pureB M ℓ 1 r (D a * b' + (a + k * D a) * D b') v' :=
    (congrArg (L.diff i r) (pureB_mul_coeff 1 (r + 1) a b' v).symm).trans
      ((L.diff_spec i r (a * b') v).trans (congrArg (fun b => pureB M ℓ 1 r b v') hd))
  have e₂ := pureB_add_coeff 1 r (D a * b') ((a + k * D a) * D b') v'
  have e₃ := (pureB_mul_coeff 1 r (D a) b' v').trans (congrArg (localTaylor_res ℓ 1 r (D a) • ·)
    (powTrans_pure ℓ hM 1 hrs b' v).symm)
  have e₄ := (pureB_mul_coeff 1 r (a + k * D a) (D b') v').trans (congrArg
    (localTaylor_res ℓ 1 r (a + k * D a) • ·) (L.diff_spec i r b' v).symm)
  exact e₁.trans (e₂.trans (congrArg₂ (· + ·) e₃ e₄))

private theorem coeffProj_of (r : ℕ+) (b : BV (labelPresentation ℓ) 0) :
    coeffProj ℓ r (((labelPresentation ℓ).blocks 0).toHabiroEnvelope b) = localTaylor_res ℓ 0 r b := rfl

private theorem posMap_factor (i : Fin ℓ.generators.val.card) :
    let U := labelPresentation ℓ
    posMap U 1 (1 : Fin 2)
      (algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0)
        (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)))) =
      algebraMap P[(1 + 1) * ℓ.generators.val.card] (BV U 1)
        (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv (Fin.last 1, i))) := by
  let U := labelPresentation ℓ
  let g := (exists_posMap U 1 (1 : Fin 2)).choose
  refine (fractional_coeff g _).trans (congrArg (algebraMap P[(1 + 1) * ℓ.generators.val.card] (BV U 1)) ?_)
  rw [(exists_posMap U 1 (1 : Fin 2)).choose_spec, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, posLabels, Equiv.symm_apply_apply]
  rfl

private theorem scalar_sigma_rep (i : Fin ℓ.generators.val.card) (r : ℕ+) (f : coeffA ℓ)
    (b : BV (labelPresentation ℓ) 0)
    (hf : coeffProj ℓ r f = localTaylor_res ℓ 0 r b)
    (hd : coeffProj ℓ r (coeffPartial ℓ i f) =
      localTaylor_res ℓ 0 r (fractionPartial ((labelPresentation ℓ).blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) b)) :
    coeffProj ℓ r (coeffSigma ℓ i f) = localTaylor_res ℓ 0 r
      (b + algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV (labelPresentation ℓ) 0)
        (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))) *
        (show BV (labelPresentation ℓ) 0 from
          fractionPartial ((labelPresentation ℓ).blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) b)) := by
  let U := labelPresentation ℓ
  let k : BV U 0 := algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)))
  have hk : coeffProj ℓ r (coeffHX ℓ i) = localTaylor_res ℓ 0 r k := coeffProj_of ℓ r k
  rw [coeffSigma_def, map_add, map_mul, hf, hd, hk]
  rw [map_add]
  exact congrArg (localTaylor_res ℓ 0 r b + ·)
    ((localTaylor_res ℓ 0 r).map_mul k (show BV U 0 from
      fractionPartial (U.blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) b)).symm

/-- Paper: Complete Theorem I.2.2.3.3, pp. 61–62. The last-position derivative applied
to a scalar from position one times a section has the twisted Leibniz rule, with the
scalar partial derivative and the shift coming from the coefficient limit. -/
theorem localLast_diff_position_smul (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (f : coeffA ℓ)
    (z : powModule M ℓ 1 (r + 1)) :
    L.diff i r (((cosimp R (⟨ℓ, r + 1⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (coeffProj ℓ (r + 1) f) • z) =
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (coeffProj ℓ r (coeffPartial ℓ i f)) •
        powTrans ℓ hM 1 (show r ≤ r + 1 from Nat.le_succ r.val) z +
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (coeffProj ℓ r (coeffSigma ℓ i f)) • L.diff i r z := by
  let U := labelPresentation ℓ
  let F := posMap U 1 (1 : Fin 2)
  let D₀ : BV U 0 →+ BV U 0 := (fractionPartial (U.blocks 0) (finProdFinEquiv ((0 : Fin 1), i))).toAddMonoidHom
  let D₁ : BV U 1 →+ BV U 1 := (fractionPartial (U.blocks 1) (finProdFinEquiv (Fin.last 1, i))).toAddMonoidHom
  let k₀ : BV U 0 := algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)))
  let k₁ : BV U 1 := algebraMap P[(1 + 1) * ℓ.generators.val.card] (BV U 1)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv (Fin.last 1, i)))
  obtain ⟨b, hb₁, hb₀, hd⟩ := scalar_representative ℓ f i r
  have hσ := scalar_sigma_rep ℓ i r f b hb₀ hd
  let p := (cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))
  let p' := (cosimp R (⟨ℓ,r+1⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))
  have hb : p'.hom (coeffProj ℓ (r + 1) f) = localTaylor_res ℓ 1 (r + 1) (F b) :=
    (congrArg p'.hom hb₁).trans (position_res ℓ 1 1 (r + 1) b)
  have hD : localTaylor_res ℓ 1 r (D₁ (F b)) = p.hom (coeffProj ℓ r (coeffPartial ℓ i f)) :=
    (congrArg (localTaylor_res ℓ 1 r) (posMap_partial U 1 1 i b).symm).trans
      ((position_res ℓ 1 1 r (D₀ b)).symm.trans (congrArg p.hom hd).symm)
  have hs : F (b + k₀ * D₀ b) = F b + k₁ * D₁ (F b) := by
    rw [map_add, map_mul]
    exact congrArg (F b + ·) (congrArg₂ (· * ·) (posMap_factor ℓ i) (posMap_partial U 1 1 i b))
  have hS : localTaylor_res ℓ 1 r (F b + k₁ * D₁ (F b)) = p.hom (coeffProj ℓ r (coeffSigma ℓ i f)) :=
    (congrArg (localTaylor_res ℓ 1 r) hs.symm).trans ((position_res ℓ 1 1 r _).symm.trans (congrArg p.hom hσ).symm)
  exact (congrArg (fun a => L.diff i r (a • z)) hb).trans
    ((last_diff_product ℓ hM L i r (F b) z).trans (congrArg₂ (· + ·)
      (congrArg (· • powTrans ℓ hM 1 (show r ≤ r + 1 from Nat.le_succ r.val) z) hD)
      (congrArg (· • L.diff i r z) hS)))

private theorem localLast_eval_smul (L : LastOps M ℓ 0 0) (r : ℕ+)
    (b : (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋1⦌) (z : powModule M ℓ 1 r) :
    L.ev r (b • z) = ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.σ (0 : Fin 1))).hom b •
      L.ev r z := by
  let B := cosimp R (⟨ℓ,r⟩ : Chart R)
  let p := (B.map (SimplexCategory.σ (0 : Fin 1))).hom
  let F := (L.ev r).comp (smulAddHom _ (powModule M ℓ 1 r) b)
  let G := (smulAddHom _ (powModule M ℓ 0 r) (p b)).comp (L.ev r)
  change F z = G z
  refine pull_induction (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))).hom
    (systemModule M ℓ r) (P := fun w => F w = G w) (fun c v => ?_) (fun x y hx hy =>
      (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) z
  have hsurj : Function.Surjective (localTaylor_res ℓ 1 r) :=
    Index.res_surjective (⟨⟨ℓ,r⟩,⦋1⦌⟩ : Index R)
  obtain ⟨b', hb⟩ := hsurj b
  obtain ⟨c', hc⟩ := hsurj c
  change L.ev r (b • (c • powUnit M ℓ 1 r v)) = p b • L.ev r (c • powUnit M ℓ 1 r v)
  rw [← hb, ← hc]
  change L.ev r (localTaylor_res ℓ 1 r b' • pureB M ℓ 1 r c' v) =
    p (localTaylor_res ℓ 1 r b') • L.ev r (pureB M ℓ 1 r c' v)
  rw [← pureB_mul_coeff, last_eval_pure_scalar, last_eval_pure_scalar, map_mul, map_mul, mul_smul]

/-- Evaluation along the diagonal is semilinear for the second-position scalar. -/
theorem localLast_eval_position_smul (L : LastOps M ℓ 0 0) (r : ℕ+)
    (a : (cosimp R (⟨ℓ,r⟩ : Chart R)).obj ⦋0⦌) (z : powModule M ℓ 1 r) :
    L.ev r (((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom a • z) = a • L.ev r z := by
  let B := cosimp R (⟨ℓ,r⟩ : Chart R)
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)
  let δ := SimplexCategory.σ (0 : Fin 1)
  have he : B.map θ ≫ B.map δ = 𝟙 (B.obj ⦋0⦌) := by
    rw [← B.map_comp, show θ ≫ δ = 𝟙 ⦋0⦌ by decide, B.map_id]
  have ha : (B.map δ).hom ((B.map θ).hom a) = a :=
    congrArg (fun f : B.obj ⦋0⦌ ⟶ B.obj ⦋0⦌ => f.hom a) he
  exact (localLast_eval_smul ℓ L r _ z).trans (congrArg (· • L.ev r z) ha)

/-- Multiplying by a compatible second-position scalar preserves compatibility. -/
theorem localPowCompat_position_smul (hM : TowerAt M ℓ) (a : coeffA ℓ)
    (y : ∀ r, powModule M ℓ 1 r) (hy : powCompat ℓ hM 1 y) :
    powCompat ℓ hM 1 (fun r => ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (coeffProj ℓ r a) • y r) := by
  intro r s h
  let α := cosimpMap R (precisionHom ℓ h)
  let B := cosimp R (⟨ℓ,r⟩ : Chart R)
  let B' := cosimp R (⟨ℓ,s⟩ : Chart R)
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)
  have he : (α.app ⦋1⦌).hom ((B'.map θ).hom (coeffProj ℓ s a)) =
      (B.map θ).hom (coeffProj ℓ r a) :=
    (congrArg (fun k : B'.obj ⦋0⦌ ⟶ B.obj ⦋1⦌ => k.hom (coeffProj ℓ s a))
      (α.naturality θ)).trans (congrArg (B.map θ).hom (coeffProj_precision h a))
  exact (congrArg₂ (· • ·) he.symm (hy h)).trans
    (powTrans_smul ℓ hM 1 h _ _).symm

end

section
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

/-- Each iterated last-position derivative followed by evaluation is additive. -/
theorem localTaylor_jet_add (L : LastOps M ℓ 0 0) (ν : Exps ℓ.generators.val.card)
    (y z : ∀ s, powModule M ℓ 1 s) (r : ℕ+) :
    lastJet L ν (y + z) r = lastJet L ν y r + lastJet L ν z r := by
  let Y := ∀ s, powModule M ℓ 1 s
  let d (i : Fin ℓ.generators.val.card) : AddMonoid.End Y :=
    { toFun := fun w s => L.diff i s (w (s + 1))
      map_zero' := funext fun s => (L.diff i s).map_zero
      map_add' := fun x y => funext fun s => (L.diff i s).map_add (x (s + 1)) (y (s + 1)) }
  let k : Fin ℓ.generators.val.card → Function.End Y := fun i w s => L.diff i s (w (s + 1))
  let P := (List.ofFn fun i => d i ^ ν i).prod
  have he (w : Y) : P w = (List.ofFn fun i => k i ^ ν i).prod w :=
    transfer_iterates id (fun i => d i ^ ν i) (fun i => k i ^ ν i)
      (fun i => transfer_powers id (d i) (k i) (fun _ => rfl) (ν i)) w
  have h (w : Y) : lastJet L ν w r = L.ev r (P w r) :=
    congrArg (fun x : Y => L.ev r (x r)) (he w).symm
  rw [h, h, h, map_add P]
  exact (L.ev r).map_add _ _

/-- The zero multi-index jet is evaluation along the diagonal. -/
theorem localTaylor_jet_zero (L : LastOps M ℓ 0 0) (y : ∀ s, powModule M ℓ 1 s) (r : ℕ+) :
    lastJet L (0 : Exps ℓ.generators.val.card) y r = L.ev r (y r) := by
  let d : Fin ℓ.generators.val.card → Function.End (∀ s, powModule M ℓ 1 s) :=
    fun j w s => L.diff j s (w (s + 1))
  have h : (List.ofFn fun j => d j ^ ((0 : Exps ℓ.generators.val.card) j)).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    rw [Exps.zero_apply, pow_zero]
  exact congrArg (fun k : Function.End (∀ s, powModule M ℓ 1 s) => L.ev r (k y r)) h

end

end Masullo.Complete.Crystals
