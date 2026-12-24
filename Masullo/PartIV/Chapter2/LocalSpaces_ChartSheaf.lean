module

public import Masullo.PartIV.Chapter2.LocalShtukaSpaces
import Masullo.PartIV.Chapter2.LocalSpaces_ChartSheaf_Imports

/-! The quotient of the framed charts and its canonical v-sheafification. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory Opposite
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p n : ℕ} [Fact p.Prime]
variable {Y : LegCurve p} {D : ShtukaDatum p n} {Z X : LegTest p}

section Pullback

private theorem chart_ext {x y : LocalShtukaChart Y D Z} (h : x.β = y.β) : x = y := by
  cases x
  cases y
  cases h
  rfl

private def pullChart (f : LegMap X Z) (z : LocalShtukaChart Y D Z) :
    LocalShtukaChart Y D X where
  β := map (Y.pull f) z.β
  descent := by
    have hφ : map (Y.φ X).toRingHom (map (Y.pull f) z.β) =
        map (Y.pull f) (map (Y.φ Z).toRingHom z.β) := by
      simpa only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply] using
        congrArg (fun k => map k z.β) (Y.pull_φ f).symm
    have hb : map (Y.pull f) (map (Y.coeff Z) D.b) = map (Y.coeff X) D.b := by
      simpa only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply] using
        congrArg (fun k => map k D.b) (Y.pull_coeff f)
    rw [hφ, ← hb, ← map_mul, z.descent]
  bound := by
    intro W hW g
    have he : map (Y.expand X) (map (Y.pull f) z.β) =
        map f.punct (map (Y.expand Z) z.β) := by
      simpa only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply] using
        congrArg (fun k => map k z.β) (Y.pull_expand f)
    rw [he]
    exact z.bound W hW (g.arrow ≫ f.arrow)

private theorem pullChart_id (z : LocalShtukaChart Y D Z) : pullChart (𝟙 Z) z = z := by
  apply chart_ext
  change map (Y.pull (𝟙 Z)) z.β = z.β
  rw [Y.pull_id, GeneralLinearGroup.map_id, MonoidHom.id_apply]

private theorem pullChart_comp {W : LegTest p} (f : LegMap W X) (g : LegMap X Z)
    (z : LocalShtukaChart Y D Z) : pullChart (f.arrow ≫ g.arrow) z = pullChart f (pullChart g z) := by
  apply chart_ext
  change map (Y.pull (f.arrow ≫ g.arrow)) z.β = map (Y.pull f) (map (Y.pull g) z.β)
  rw [Y.pull_comp, GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

end Pullback

/-- Paper: Complete IV.2.8.1, p. 435. Equality of Tate-level charts tested at
geometric points after a change of integral basis in the prescribed level. -/
@[expose] def chartOrbit (K : TateLevel p n) (x y : LocalShtukaChart Y D Z) : Prop :=
  ∀ (W : LegTest p) (_ : W.Geometric) (f : LegMap W Z), ∃ k : K.K,
    map ((Y.expand W).comp (Y.pull f)) x.β =
      map ((Y.expand W).comp (Y.pull f)) y.β *
        map ((algebraMap W.R W.K).comp W.zp) k.val

private def chartOrbitSetoid (K : TateLevel p n) (Z : LegTest p) : Setoid (LocalShtukaChart Y D Z) where
  r := chartOrbit K
  iseqv := by
    constructor
    · intro x W hW f
      exact ⟨1, by rw [show (1 : K.K).val = 1 from rfl, map_one, mul_one]⟩
    · intro x y h W hW f
      obtain ⟨k, hk⟩ := h W hW f
      refine ⟨k⁻¹, ?_⟩
      rw [hk, mul_assoc, show (k⁻¹ : K.K).val = k.val⁻¹ from rfl, ← map_mul, mul_inv_cancel, map_one, mul_one]
    · intro x y z h h' W hW f
      obtain ⟨k, hk⟩ := h W hW f
      obtain ⟨l, hl⟩ := h' W hW f
      refine ⟨l * k, ?_⟩
      rw [hk, hl, mul_assoc, show (l * k : K.K).val = l.val * k.val from rfl, map_mul]

private theorem pullChart_orbit (K : TateLevel p n) (f : LegMap X Z)
    {x y : LocalShtukaChart Y D Z} (h : chartOrbit K x y) :
    chartOrbit K (pullChart f x) (pullChart f y) := by
  intro W hW g
  obtain ⟨k, hk⟩ := h W hW (g.arrow ≫ f.arrow)
  rw [Y.pull_comp, ← RingHom.comp_assoc] at hk
  refine ⟨k, ?_⟩
  simpa only [pullChart, GeneralLinearGroup.map_comp, MonoidHom.comp_apply] using hk

/-- The presheaf of pointwise Tate-level orbits of the framed charts. -/
def orbitChartPresheaf (Y : LegCurve p) (D : ShtukaDatum p n) (K : TateLevel p n) :
    (LegTest p)ᵒᵖ ⥤ Type 1 where
  obj Z := ULift.{1} (Quotient (chartOrbitSetoid (Y := Y) (D := D) K Z.unop))
  map f := ↾fun x => ⟨Quotient.map (pullChart f.unop)
    (fun _ _ h => pullChart_orbit K f.unop h) x.down⟩
  map_id Z := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x⟩ := x
    induction x using Quotient.inductionOn with
    | _ x =>
      change ULift.up (Quotient.mk _ (pullChart (𝟙 Z.unop) x)) = ULift.up (Quotient.mk _ x)
      rw [pullChart_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x⟩ := x
    induction x using Quotient.inductionOn with
    | _ x =>
      change ULift.up (Quotient.mk _ (pullChart (g.unop ≫ f.unop) x)) =
        ULift.up (Quotient.mk _ (pullChart g.unop (pullChart f.unop x)))
      exact congrArg (fun z => ULift.up (Quotient.mk _ z)) (pullChart_comp g.unop f.unop x)

/-- The chart's class in the presheaf of orbits. -/
def orbitChartClass (K : TateLevel p n) (x : LocalShtukaChart Y D Z) :
    (orbitChartPresheaf Y D K).obj (op Z) := ⟨Quotient.mk _ x⟩

/-- The quotient identifies exactly the geometric orbit relation. -/
theorem orbitChartClass_eq_iff (K : TateLevel p n) (x y : LocalShtukaChart Y D Z) :
    orbitChartClass K x = orbitChartClass K y ↔ chartOrbit K x y := by
  constructor
  · intro h
    exact Quotient.exact (s := chartOrbitSetoid K Z) (congrArg ULift.down h)
  · intro h
    exact congrArg ULift.up (Quotient.sound (s := chartOrbitSetoid K Z) h)

/-- Every orbit class has a representative chart. -/
theorem orbitChartClass_surjective (K : TateLevel p n) :
    Function.Surjective (orbitChartClass (Y := Y) (D := D) (Z := Z) K) := by
  rintro ⟨q⟩
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨x, rfl⟩

/-- A chart restricts to the class of its pullback. -/
theorem orbitChartClass_natural (K : TateLevel p n) (f : LegMap X Z)
    (x : LocalShtukaChart Y D X) (z : LocalShtukaChart Y D Z)
    (h : x.β = map (Y.pull f) z.β) :
    (orbitChartPresheaf Y D K).map f.arrow.op (orbitChartClass K z) = orbitChartClass K x := by
  have he : x = pullChart f z := chart_ext h
  subst x
  rfl

/-- The canonical sheafification of the pointwise chart quotient. -/
def orbitChartSheaf (Y : LegCurve p) (D : ShtukaDatum p n) (K : TateLevel p n) :
    Sheaf Y.v (Type 1) :=
  ⟨Y.v.sheafify (orbitChartPresheaf Y D K), Y.v.sheafify_isSheaf _⟩

/-- The unit of sheafification on orbit classes. -/
def orbitChartUnit (Y : LegCurve p) (D : ShtukaDatum p n) (K : TateLevel p n) :
    orbitChartPresheaf Y D K ⟶ (orbitChartSheaf Y D K).obj :=
  Y.v.toSheafify _

section GeometricRefinement

private theorem mapChart_injective {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : Function.Injective g) :
    Function.Injective (map (n := Fin n) g) := by
  intro x y h
  apply Units.ext
  apply Matrix.map_injective hg
  exact congrArg Units.val h

/-- Paper: Complete IV.2.8.1, p. 435. Pointwise orbit equality descends
whenever a v-cover of a geometric test admits a geometric refinement
injective on its punctured period ring. -/
theorem orbitChartUnit_injective (Y : LegCurve p) (D : ShtukaDatum p n) (K : TateLevel p n)
    (refineGeometric : ∀ (W : LegTest p), W.Geometric → ∀ (V : Sieve W), V ∈ Y.v W →
      ∃ (U : LegTest p) (_ : U.Geometric) (f : LegMap U W), V f.arrow ∧ Function.Injective f.punct)
    (Z : LegTest p) : Function.Injective ((orbitChartUnit Y D K).app (op Z)) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := orbitChartClass_surjective K a
  obtain ⟨y, rfl⟩ := orbitChartClass_surjective K b
  let P := orbitChartPresheaf Y D K
  let η := orbitChartUnit Y D K
  have : Presheaf.IsLocallyInjective Y.v η := by
    change Presheaf.IsLocallyInjective Y.v (Y.v.toSheafify P)
    infer_instance
  have hV := Presheaf.equalizerSieve_mem Y.v η _ _ hab
  apply (orbitChartClass_eq_iff K x y).2
  intro W hW g
  obtain ⟨U, hU, f, hf, hinj⟩ := refineGeometric W hW _ (Y.v.pullback_stable g.arrow hV)
  have he : P.map (f.arrow ≫ g.arrow).op (orbitChartClass K x) =
      P.map (f.arrow ≫ g.arrow).op (orbitChartClass K y) := hf
  change orbitChartClass K (pullChart (f.arrow ≫ g.arrow) x) =
    orbitChartClass K (pullChart (f.arrow ≫ g.arrow) y) at he
  obtain ⟨k, hk⟩ := (orbitChartClass_eq_iff K _ _).1 he U hU (𝟙 U)
  rw [Y.pull_id, RingHom.comp_id] at hk
  change map (Y.expand U) (map (Y.pull (f.arrow ≫ g.arrow)) x.β) =
    map (Y.expand U) (map (Y.pull (f.arrow ≫ g.arrow)) y.β) * _ at hk
  have hp : (Y.expand U).comp (Y.pull (f.arrow ≫ g.arrow)) =
      f.punct.comp ((Y.expand W).comp (Y.pull g)) := by
    rw [Y.pull_comp, ← RingHom.comp_assoc, Y.pull_expand, RingHom.comp_assoc]
  have hc : (algebraMap U.R U.K).comp U.zp =
      f.punct.comp ((algebraMap W.R W.K).comp W.zp) := by
    rw [← RingHom.comp_assoc, f.square, RingHom.comp_assoc, f.integral]
  refine ⟨k, mapChart_injective f.punct hinj ?_⟩
  rw [map_mul, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp, ← hp,
    GeneralLinearGroup.map_comp, MonoidHom.comp_apply,
    ← MonoidHom.comp_apply (map f.punct) (map ((Y.expand W).comp (Y.pull g))),
    ← GeneralLinearGroup.map_comp, ← hp, GeneralLinearGroup.map_comp, MonoidHom.comp_apply,
    ← MonoidHom.comp_apply (map f.punct) (map ((algebraMap W.R W.K).comp W.zp)),
    ← GeneralLinearGroup.map_comp, ← hc]
  exact hk

end GeometricRefinement

/-- Paper: Complete IV.2.8.1, p. 435. If pointwise orbit equality descends
along v-covers, and every geometric section of the orbit sheaf has a framed
representative, the canonical sheafification is a local shtuka space.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
def localShtukaSpaceOfOrbitSheaf (Y : LegCurve p) (D : ShtukaDatum p n) (K : TateLevel p n)
    (separated : ∀ Z, Function.Injective ((orbitChartUnit Y D K).app (op Z)))
    (geometric : ∀ Z, Z.Geometric → Function.Surjective ((orbitChartUnit Y D K).app (op Z))) :
    LocalShtukaSpace Y D K where
  sht := orbitChartSheaf Y D K
  point x := (orbitChartUnit Y D K).app _ (orbitChartClass K x)
  natural f x z h := by
    rw [← NatTrans.naturality_apply, orbitChartClass_natural K f x z h]
  orbit x y := by
    change _ = _ ↔ chartOrbit K x y
    rw [← orbitChartClass_eq_iff K x y]
    exact ⟨fun h => separated _ h, congrArg _⟩
  localCharts z := by
    let P := orbitChartPresheaf Y D K
    let η := orbitChartUnit Y D K
    have : Presheaf.IsLocallySurjective Y.v η := by
      change Presheaf.IsLocallySurjective Y.v (Y.v.toSheafify P)
      infer_instance
    refine ⟨Presheaf.imageSieve η z, Presheaf.imageSieve_mem Y.v η z, ?_⟩
    intro W f hf
    obtain ⟨a, ha⟩ := hf
    obtain ⟨x, rfl⟩ := orbitChartClass_surjective K a
    exact ⟨x, ha⟩
  geometric h := (geometric _ h).comp (orbitChartClass_surjective K)

/-- The sheaf of the canonical local shtuka space is the orbit sheaf. -/
theorem localShtukaSpaceOfOrbitSheaf_sht (Y : LegCurve p) (D : ShtukaDatum p n) (K : TateLevel p n)
    (separated : ∀ Z, Function.Injective ((orbitChartUnit Y D K).app (op Z)))
    (geometric : ∀ Z, Z.Geometric → Function.Surjective ((orbitChartUnit Y D K).app (op Z))) :
    (localShtukaSpaceOfOrbitSheaf Y D K separated geometric).sht = orbitChartSheaf Y D K := by rfl

section RankOne

local notation "W₀" => WittVector p (AlgebraicClosure (ZMod p))
local notation "Q₀" => FractionRing W₀

private theorem witt_unit_rotation (u : W₀ˣ) : ∃ v : W₀ˣ,
    u.val * WittVector.frobenius v.val = v.val := by
  have h₁ : u.val.coeff 0 ≠ 0 :=
    ((WittVector.constantCoeff : W₀ →+* _).isUnit_map u.isUnit).ne_zero
  have h₂ : (1 : W₀).coeff 0 ≠ 0 := by rw [WittVector.one_coeff_zero]; exact one_ne_zero
  let b := WittVector.frobeniusRotation p h₁ h₂
  have hb : b.coeff 0 ≠ 0 := by
    change WittVector.frobeniusRotationCoeff p h₁ h₂ 0 ≠ 0
    rw [WittVector.frobeniusRotationCoeff.eq_1]
    exact WittVector.RecursionBase.solution_ne_zero p h₁ h₂
  have hu : IsUnit b := WittVector.isUnit_iff_isUnit_coeff_zero.2 (isUnit_iff_ne_zero.mpr hb)
  refine ⟨hu.unit, ?_⟩
  rw [hu.unit_spec, mul_comm]
  simpa only [b, mul_one] using WittVector.frobenius_frobeniusRotation p h₁ h₂

private theorem rankOne_det_injective {R : Type} [CommRing R] :
    Function.Injective (GeneralLinearGroup.det : GL (Fin 1) R → Rˣ) := by
  intro A B h
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  exact (Matrix.det_fin_one _).symm.trans
    ((congrArg Units.val h).trans (Matrix.det_fin_one _))

private theorem rankOne_diagonal {R : Type} [CommRing R] (t : Rˣ) (a : Fin 1 → ℤ) :
    legDiagonal t a = GeneralLinearGroup.scalar _ (t ^ a 0) := by
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  rfl

private theorem pullParameter {W Z : LegTest p} (f : LegMap W Z) :
    ∃ u : W.Rˣ, f.dR (Z.inc Z.ξ) = u.val * W.inc W.ξ := by
  have h := WittVector.ker_fontaineTheta_eq_span_map f.plus Z.kernel
  rw [W.kernel] at h
  have h' := congrArg (Ideal.map W.inc) h
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at h'
  have he : f.dR (Z.inc Z.ξ) = W.inc (WittVector.map (PreTilt.map p f.plus) Z.ξ) :=
    RingHom.congr_fun f.witt Z.ξ
  rw [← he] at h'
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
    (h'.symm ▸ Ideal.mem_span_singleton_self (f.dR (Z.inc Z.ξ)))
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp
    (h' ▸ Ideal.mem_span_singleton_self (W.inc W.ξ))
  have hm : W.inc W.ξ * (u * v) = W.inc W.ξ * 1 := by
    rw [mul_one, ← mul_assoc, ← hu, ← hv]
  have huv : u * v = 1 := W.parameter.left hm
  exact ⟨⟨u, v, huv, (mul_comm v u).trans huv⟩, hu.trans (mul_comm _ _)⟩

private theorem pullUniformizer {W Z : LegTest p} (f : LegMap W Z) :
    ∃ u : W.Rˣ, Units.map f.punct.toMonoidHom Z.uniformizer =
      Units.map (algebraMap W.R W.K).toMonoidHom u * W.uniformizer := by
  obtain ⟨u, hu⟩ := pullParameter f
  refine ⟨u, ?_⟩
  apply Units.ext
  change f.punct Z.uniformizer.val = algebraMap W.R W.K u.val * W.uniformizer.val
  rw [LegTest.uniformizer, IsUnit.unit_spec, LegTest.uniformizer, IsUnit.unit_spec,
    ← RingHom.comp_apply, f.square, RingHom.comp_apply, hu, map_mul]

private theorem rankOne_bound (Y : LegCurve p) (D : ShtukaDatum p 1) (z : (Y.M Z)ˣ)
    (v : Z.Rˣ) (hz : Units.map (Y.expand Z).toMonoidHom z =
      Units.map (algebraMap Z.R Z.K).toMonoidHom v * Z.uniformizer ^ D.μ 0) :
    BoundedModification (Z := Z) (map (Y.expand Z) (GeneralLinearGroup.scalar _ z)) D.μ := by
  intro W hW f
  obtain ⟨u, hu⟩ := pullUniformizer f
  let w := Units.map f.dR.toMonoidHom v * u ^ D.μ 0
  refine ⟨D.μ, GeneralLinearGroup.scalar _ w, 1, LegBound.refl D.dominant, ?_⟩
  rw [rankOne_diagonal, map_one, mul_one, GeneralLinearGroup.map_scalar,
    GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar, ← map_mul]
  congr 1
  change Units.map f.punct.toMonoidHom (Units.map (Y.expand Z).toMonoidHom z) =
    Units.map (algebraMap W.R W.K).toMonoidHom w * W.uniformizer ^ D.μ 0
  have hv : Units.map f.punct.toMonoidHom (Units.map (algebraMap Z.R Z.K).toMonoidHom v) =
      Units.map (algebraMap W.R W.K).toMonoidHom (Units.map f.dR.toMonoidHom v) :=
    Units.ext (RingHom.congr_fun f.square v.val)
  rw [hz, map_mul, map_zpow, hv, hu, mul_zpow]
  simp only [w, map_mul, map_zpow, mul_assoc]

/-- Paper: Complete IV.2.9.1, p. 438. Every degree-compatible rank-one datum
has a chart at every geometric test. The Fontaine period supplies the
integral exponent, and the Witt Frobenius equation removes the unit factor
of the isocrystal. -/
theorem rankOneChart_exists (Y : LegCurve p) (Z : LegTest p) (hZ : Z.Geometric)
    (D : ShtukaDatum p 1) (hd : D.HasDegree (∑ i, D.μ i)) :
    Nonempty (LocalShtukaChart Y D Z) := by
  obtain ⟨u, hdet⟩ := hd
  rw [Fin.sum_univ_one] at hdet
  let pu := Units.mk0 (p : Q₀) (WittVector.FractionRing.p_ne_zero p _)
  let c := Units.map (algebraMap W₀ Q₀).toMonoidHom u
  have hb : D.b = GeneralLinearGroup.scalar _ (pu ^ (-D.μ 0) * c) := by
    apply rankOne_det_injective
    apply Units.ext
    rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one, hdet]
    simp only [pu, c, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  obtain ⟨v, hv⟩ := witt_unit_rotation u
  obtain ⟨t, a, ht, ha⟩ := Y.fontaineT Z hZ
  let m := D.μ 0
  let k := Units.map (algebraMap W₀ Q₀).toMonoidHom v
  let s := Units.map (Y.coeff Z).toMonoidHom k
  let z := t ^ m * s
  let φ := Units.map (Y.φ Z).toRingHom.toMonoidHom
  let q := Units.map (Y.coeff Z).toMonoidHom pu
  have hφt : φ t = q * t := Units.ext ht
  have hφs : Units.map (Y.coeff Z).toMonoidHom c * φ s = s := by
    apply Units.ext
    change Y.coeff Z (algebraMap W₀ Q₀ u.val) *
      Y.φ Z (Y.coeff Z (algebraMap W₀ Q₀ v.val)) = Y.coeff Z (algebraMap W₀ Q₀ v.val)
    rw [Y.frob, ← map_mul, ← map_mul, hv]
  have hdesc : map (Y.coeff Z) D.b * map (Y.φ Z).toRingHom (GeneralLinearGroup.scalar _ z) =
      GeneralLinearGroup.scalar _ z := by
    rw [hb, GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar, ← map_mul]
    congr 1
    rw [map_mul, map_zpow]
    change (q ^ (-m) * Units.map (Y.coeff Z).toMonoidHom c) * φ (t ^ m * s) = t ^ m * s
    rw [map_mul, map_zpow, hφt, mul_zpow]
    calc
      _ = (q ^ (-m) * q ^ m) * (t ^ m * (Units.map (Y.coeff Z).toMonoidHom c * φ s)) := by
        simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = t ^ m * (Units.map (Y.coeff Z).toMonoidHom c * φ s) := by
        rw [← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      _ = _ := by rw [hφs]
  let b := Units.map Z.unram.toMonoidHom k
  have hb' : Units.map (Y.expand Z).toMonoidHom s =
      Units.map (algebraMap Z.R Z.K).toMonoidHom b := by
    apply Units.ext
    exact RingHom.congr_fun (Y.constants Z) k.val
  have ht' : Units.map (Y.expand Z).toMonoidHom t =
      Units.map (algebraMap Z.R Z.K).toMonoidHom a * Z.uniformizer := by
    apply Units.ext
    change Y.expand Z t.val = algebraMap Z.R Z.K a.val * Z.uniformizer.val
    rw [ha, map_mul, LegTest.uniformizer, IsUnit.unit_spec]
  have hz : Units.map (Y.expand Z).toMonoidHom z =
      Units.map (algebraMap Z.R Z.K).toMonoidHom (a ^ m * b) * Z.uniformizer ^ m := by
    dsimp only [z]
    rw [map_mul, map_zpow, ht', hb', mul_zpow, map_mul, map_zpow]
    exact mul_right_comm _ _ _
  exact ⟨⟨GeneralLinearGroup.scalar _ z, hdesc, rankOne_bound Y D z (a ^ m * b) hz⟩⟩

end RankOne

/-- The zero-rank chart exists independently of the analytic section ring. -/
theorem rankZeroChart_exists (Y : LegCurve p) (Z : LegTest p) (D : ShtukaDatum p 0) :
    Nonempty (LocalShtukaChart Y D Z) := by
  refine ⟨⟨1, ?_, ?_⟩⟩
  · exact Subsingleton.elim _ _
  · intro W hW f
    exact ⟨D.μ, 1, 1, LegBound.refl D.dominant, Subsingleton.elim _ _⟩

end Masullo.PartIV.Shtukas
