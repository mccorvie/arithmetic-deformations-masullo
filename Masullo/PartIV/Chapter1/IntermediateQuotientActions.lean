module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry
public import Masullo.PartIV.Chapter1.IntermediateQuotientLevels
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Imports

/-! Complete §IV.1.8 (2026-12-13), unit actions on cyclic descent data, pp. 398–399. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

variable {a : Generator D} {B : Base D}
  {G : Type} [Group G] {q : G →* D.units}

/-- Paper: Complete IV.1.8.2–3, pp. 398–399. A labelled arrow over u
may include any power of the generator. Distinct labels over the same
element of Γ are retained, even when the action on the base has a kernel. -/
structure LiftArrow (a : Generator D) (q : G →* D.units) (u : G) (U T : X M B) where
  arrow : LocalCompletion.Arrow ⟨B, ⊤⟩ U T
  allowed : arrow.a * (q u).val⁻¹ ∈ (cyclic a B).scalars

/-- Paper: Complete IV.1.8.3, p. 399. Lift of a unit action to a finite
étale cover of M. Cyclic descent presents covers of the orbit space in
the generic cases. On S the last field fixes the prescribed lift of [a].
The mixed composition law includes commutation with that lift. -/
structure Lift (T : Cover M (cyclic a B)) (q : G →* D.units) where
  pull : ∀ {U Z' : X M B} (u : G), LiftArrow a q u U Z' →
    (T.alg U).obj →+* (T.alg Z').obj
  cartesian : ∀ {U Z' : X M B} (u : G) (f : LiftArrow a q u U Z'),
    Cartesian (R := T.alg U) (S := T.alg Z') f.arrow (pull u f)
  mul : ∀ {U Z' R : X M B} (u v : G) (f : LiftArrow a q u U Z')
    (h : LiftArrow a q v Z' R) (j : LiftArrow a q (u * v) U R),
    j.arrow.a = f.arrow.a * h.arrow.a → j.arrow.φ = f.arrow.φ ≫ h.arrow.φ →
    pull (u * v) j = (pull v h).comp (pull u f)
  cyclicPull : ∀ {U Z' : X M B} (f : LiftArrow a q 1 U Z')
    (h : LocalCompletion.Arrow (cyclic a B) U Z'), f.arrow.a = h.a → f.arrow.φ = h.φ →
    pull 1 f = T.pull h

/-- Paper: Complete Lemma IV.1.8.3.1, p. 399. Continuity on every stable
affinoid test with open stabilizer, as in Family.ContinuousAction. -/
@[expose] def Lift.ContinuousAction [TopologicalSpace G] {T : Cover M (cyclic a B)}
    (ρ : Lift T q) : Prop :=
  ∀ (U : X M B) (S : OpenSubgroup G) (f : ∀ u : S, LiftArrow a q u.val U U),
    (∀ u, (f u).arrow.a = (q u.val).val) →
    (f 1).arrow.φ = 𝟙 U.test →
    (∀ u v, (f (u * v)).arrow.φ = (f u).arrow.φ ≫ (f v).arrow.φ) →
    (∀ b, Continuous (fun u ↦ (f u).arrow.φ.toRingHom b)) →
    ∀ y : (T.alg U).obj, letI := moduleTopology U.test.carrier (T.alg U).obj
      Continuous (fun u ↦ ρ.pull u.val (f u) y)

/-- Paper: Complete IV.1.8.3, p. 400. A morphism of covers of M
commutes with the generator and intertwines the unit descent maps. -/
@[expose] def Intertwines {T R : Cover M (cyclic a B)} (ρ : Lift T q) (σ : Lift R q)
    (h : T ⟶ R) : Prop :=
  ∀ {U Z' : X M B} (u : G) (f : LiftArrow a q u U Z') (x : (R.alg U).obj),
    h.app Z' (σ.pull u f x) = ρ.pull u f (h.app U x)

/-- Paper: Complete IV.1.8.2, p. 398. Restriction of unit descent to S.
The pullbacks on the two sides agree on each arrow, including the
arrows with an arbitrary power of the generator. -/
@[expose] def Restricts {T : Cover M (cyclic a (integral D))} (ρ : Lift T q)
    (σ : Lift (((cyclicMap a).restrict M).obj T) q) : Prop :=
  ∀ {U Z' : X M (special D)} (u : G) (f : LiftArrow a q u U Z')
    (h : LiftArrow a q u ((cyclicMap a).onTest U) ((cyclicMap a).onTest Z')),
    h.arrow.a = f.arrow.a → h.arrow.φ = f.arrow.φ → σ.pull u f = ρ.pull u h

section

local notation "E" => D.v.adicCompletion F

/-- The unit projection identifies the label of each scalar in the acting subgroup. -/
private structure UnitLabels (a : Generator D) (q : G →* D.units) (S : Subgroup Eˣ) where
  label : S →* G
  mem_iff : ∀ (s : Eˣ) (u : G),
    s * (q u).val⁻¹ ∈ Subgroup.zpowers a.localScalar ↔ ∃ hs : s ∈ S, label ⟨s, hs⟩ = u

private theorem arrow_eq {Q : Presentation D} {U W : X M Q.base}
    {f h : LocalCompletion.Arrow Q U W} (ha : f.a = h.a) (hφ : f.φ = h.φ) : f = h := by
  cases f
  cases h
  cases ha
  cases hφ
  rfl

private theorem lift_ext {T : Cover M (cyclic a B)} {ρ σ : Lift T q}
    (h : ∀ {U W : X M B} (u : G) (f : LiftArrow a q u U W), ρ.pull u f = σ.pull u f) :
    ρ = σ := by
  cases ρ
  cases σ
  congr
  exact funext fun U ↦ funext fun W ↦ funext fun u ↦ funext fun f ↦ h u f

private theorem cyclic_allowed (f : Eˣ) :
    f * (q 1).val⁻¹ ∈ (cyclic a B).scalars ↔ f ∈ (cyclic a B).scalars := by
  simp only [map_one, OneMemClass.coe_one, inv_one, mul_one]

private def arrowTop {S : Subgroup Eˣ} {U W : X M B}
    (f : LocalCompletion.Arrow ⟨B, S⟩ U W) : LocalCompletion.Arrow ⟨B, ⊤⟩ U W :=
  ⟨f.a, Subgroup.mem_top _, f.φ, f.coeff, f.point⟩

private def UnitLabels.liftArrow {S : Subgroup Eˣ} (L : UnitLabels a q S)
    {U W : X M B} (f : LocalCompletion.Arrow ⟨B, S⟩ U W) :
    LiftArrow a q (L.label ⟨f.a, f.allowed⟩) U W :=
  ⟨arrowTop f, (L.mem_iff _ _).mpr ⟨f.allowed, rfl⟩⟩

private def UnitLabels.arrowAt {S : Subgroup Eˣ} (L : UnitLabels a q S)
    {U W : X M B} (f : LocalCompletion.Arrow ⟨B, S⟩ U W) {u : G}
    (h : L.label ⟨f.a, f.allowed⟩ = u) : LiftArrow a q u U W :=
  ⟨arrowTop f, (L.mem_iff _ _).mpr ⟨f.allowed, h⟩⟩

private theorem pull_congr {T : Cover M (cyclic a B)} (ρ : Lift T q)
    {U W : X M B} {u v : G} {f : LiftArrow a q u U W} {h : LiftArrow a q v U W}
    (hu : u = v) (ha : f.arrow.a = h.arrow.a) (hφ : f.arrow.φ = h.arrow.φ) :
    ρ.pull u f = ρ.pull v h := by
  subst v
  have he := arrow_eq ha hφ
  cases f
  cases h
  cases he
  rfl

private def UnitLabels.forgetLabel {S : Subgroup Eˣ} (L : UnitLabels a q S)
    {U W : X M B} {u : G} (f : LiftArrow a q u U W) :
    LocalCompletion.Arrow ⟨B, S⟩ U W :=
  ⟨f.arrow.a, ((L.mem_iff _ _).mp f.allowed).choose, f.arrow.φ, f.arrow.coeff, f.arrow.point⟩

private theorem UnitLabels.forgetLabel_eq {S : Subgroup Eˣ} (L : UnitLabels a q S)
    {U W : X M B} {u : G} (f : LiftArrow a q u U W) :
    L.label ⟨(L.forgetLabel f).a, (L.forgetLabel f).allowed⟩ = u :=
  ((L.mem_iff _ _).mp f.allowed).choose_spec

private def UnitLabels.cyclicArrow {S : Subgroup Eˣ} (L : UnitLabels a q S)
    {U W : X M B} (f : LocalCompletion.Arrow (cyclic a B) U W) :
    LocalCompletion.Arrow ⟨B, S⟩ U W :=
  L.forgetLabel (u := 1) ⟨arrowTop f, (cyclic_allowed f.a).mpr f.allowed⟩

private def labelsOfDecomposition (a : Generator D) {S : Subgroup Eˣ}
    (b : Multiplicative ℤ × G ≃* S)
    (hb : ∀ n u, (b (n, u)).val = a.localScalar ^ n.toAdd * (q u).val) :
    UnitLabels a q S := by
  let l : S →* G :=
    (MonoidHom.snd (Multiplicative ℤ) G).comp b.symm.toMonoidHom
  refine ⟨l, fun s u ↦ ?_⟩
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hs
    have he : (b (Multiplicative.ofAdd n, u)).val = s := by
      rw [hb]
      calc
        a.localScalar ^ n * (q u).val =
            (s * (q u).val⁻¹) * (q u).val :=
          congrArg (· * (q u).val) hn
        _ = s := inv_mul_cancel_right _ _
    have hs' : s ∈ S := he ▸ (b (Multiplicative.ofAdd n, u)).property
    have he' : (⟨s, hs'⟩ : S) = b (Multiplicative.ofAdd n, u) := Subtype.ext he.symm
    exact ⟨hs', congrArg Prod.snd ((b.symm_apply_eq).mpr he')⟩
  · rintro ⟨hs, hu⟩
    let x := b.symm ⟨s, hs⟩
    have he : s = a.localScalar ^ x.1.toAdd * (q u).val := by
      have hh := congrArg Subtype.val (b.apply_symm_apply ⟨s, hs⟩)
      exact hh.symm.trans ((hb x.1 x.2).trans (congrArg
        (fun v ↦ a.localScalar ^ x.1.toAdd * (q v).val) hu))
    exact Subgroup.mem_zpowers_iff.mpr ⟨x.1.toAdd, by rw [he, mul_inv_cancel_right]⟩

private theorem discreteLabeling (a : Generator D) :
    Nonempty (UnitLabels a (inclusion D) D.denseScalars) := by
  let i : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hi : Function.Injective i :=
    Units.map_injective (FaithfulSMul.algebraMap_injective F E)
  let e := MonoidHom.ofInjective hi
  obtain ⟨d, hd, _⟩ := global_decomposition a
  let b := d.trans e
  have hb (n : Multiplicative ℤ) (u : gamma0 D) :
      (b (n, u)).val = a.localScalar ^ n.toAdd * (inclusion D u).val := by
    change i (d (n, u)) = _
    rw [hd, map_mul, map_zpow]
    rfl
  exact ⟨labelsOfDecomposition a b hb⟩

private def discreteLabels (a : Generator D) : UnitLabels a (inclusion D) D.denseScalars :=
  (discreteLabeling a).some

private def labelledFamily {S : Subgroup Eˣ} (L : UnitLabels a q S)
    {T : Cover M (cyclic a B)} (ρ : Lift T q) : Family M ⟨B, S⟩ where
  alg := T.alg
  pull f := ρ.pull _ (L.liftArrow f)

private theorem labelled_identity {S : Subgroup Eˣ} (L : UnitLabels a q S)
    {T : Cover M (cyclic a B)} (ρ : Lift T q) {U : X M B}
    (f : LocalCompletion.Arrow ⟨B, S⟩ U U) (ha : f.a = 1) (hφ : f.φ = 𝟙 U.test) :
    (labelledFamily L ρ).pull f = RingHom.id _ := by
  have h₁ : L.label ⟨f.a, f.allowed⟩ = 1 :=
    ((L.mem_iff f.a 1).mp ((cyclic_allowed (B := B) f.a).mpr
      (ha ▸ (cyclic a B).scalars.one_mem))).choose_spec
  let j : LocalCompletion.Arrow (cyclic a B) U U :=
    ⟨f.a, ha ▸ (cyclic a B).scalars.one_mem, f.φ, f.coeff, f.point⟩
  exact (pull_congr ρ (h := L.arrowAt f h₁) h₁ rfl rfl).trans
    ((ρ.cyclicPull (L.arrowAt f h₁) j rfl rfl).trans (T.descent.identity j ha hφ))

private theorem labelled_composition {S : Subgroup Eˣ} (L : UnitLabels a q S)
    {T : Cover M (cyclic a B)} (ρ : Lift T q) {U W Z' : X M B}
    (f : LocalCompletion.Arrow ⟨B, S⟩ U W) (h : LocalCompletion.Arrow ⟨B, S⟩ W Z')
    (j : LocalCompletion.Arrow ⟨B, S⟩ U Z')
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    (labelledFamily L ρ).pull j = ((labelledFamily L ρ).pull h).comp ((labelledFamily L ρ).pull f) := by
  have he : L.label ⟨j.a, j.allowed⟩ = L.label ⟨f.a, f.allowed⟩ * L.label ⟨h.a, h.allowed⟩ :=
    (congrArg L.label (Subtype.ext ha)).trans (map_mul _ _ _)
  exact (pull_congr ρ (h := L.arrowAt j he) he rfl rfl).trans
    (ρ.mul _ _ (L.liftArrow f) (L.liftArrow h) (L.arrowAt j he) ha hφ)

private def W.ofLift {T : Cover M (cyclic a B)} (ρ : Lift T (inclusion D)) : W M B where
  toFamily := labelledFamily (discreteLabels a) ρ
  cartesian f := ρ.cartesian _ ((discreteLabels a).liftArrow f)
  identity := labelled_identity (discreteLabels a) ρ
  composition := labelled_composition (discreteLabels a) ρ

private theorem cyclicContinuous (Y : Family M (cyclic a B)) : Y.ContinuousAction := by
  intro U S x
  have : DiscreteTopology ((cyclic a B).scalars) := cyclic_discrete a
  have : DiscreteTopology S.group := inferInstanceAs
    (DiscreteTopology {z : (cyclic a B).scalars // z ∈ S.group})
  let := moduleTopology U.test.carrier (Y.alg U).obj
  exact continuous_of_discreteTopology

private def W.toCyclic (a : Generator D) (Y : W M B) : Cover M (cyclic a B) where
  alg := Y.alg
  pull f := Y.pull ((discreteLabels a).cyclicArrow f)
  descent :=
    { cartesian := fun f ↦ Y.cartesian ((discreteLabels a).cyclicArrow f)
      identity := fun f ↦ Y.identity ((discreteLabels a).cyclicArrow f)
      composition := fun f h j ↦ Y.composition ((discreteLabels a).cyclicArrow f)
        ((discreteLabels a).cyclicArrow h) ((discreteLabels a).cyclicArrow j)
      continuous := cyclicContinuous _ }

private theorem labelled_cyclic_pull {S : Subgroup Eˣ} (L : UnitLabels a q S)
    {T : Cover M (cyclic a B)} (ρ : Lift T q)
    {U Z' : X M B} (f : LocalCompletion.Arrow (cyclic a B) U Z') :
    (labelledFamily L ρ).pull (L.cyclicArrow f) = T.pull f := by
  let j : LiftArrow a q 1 U Z' :=
    ⟨arrowTop f, (cyclic_allowed f.a).mpr f.allowed⟩
  have he := L.forgetLabel_eq j
  exact (pull_congr ρ (f := L.liftArrow (L.cyclicArrow f)) (h := j) he rfl rfl).trans
    (ρ.cyclicPull j f rfl rfl)

end

section

open scoped TensorProduct

private def coverIsoApp {Q : Presentation D} {T R : Cover M Q} (e : T ≅ R) (U : X M Q.base) :
    (R.alg U).obj ≃ₐ[U.test.carrier] (T.alg U).obj :=
  AlgEquiv.ofAlgHom (e.hom.app U) (e.inv.app U)
    (congrArg (fun f : T ⟶ T ↦ f.app U) e.hom_inv_id)
    (congrArg (fun f : R ⟶ R ↦ f.app U) e.inv_hom_id)

private theorem cartesian_conj {Q : Presentation D} {U W : X M Q.base}
    (f : LocalCompletion.Arrow Q U W)
    {A A' : CommAlgCat.FiniteEtale.{0} U.test.carrier}
    {C C' : CommAlgCat.FiniteEtale.{0} W.test.carrier}
    (eU : A'.obj ≃ₐ[U.test.carrier] A.obj) (eW : C'.obj ≃ₐ[W.test.carrier] C.obj)
    {p : A'.obj →+* C'.obj} (hp : Cartesian f p) :
    Cartesian f (eW.toRingHom.comp (p.comp eU.symm.toRingHom)) := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := hp
  let eTensor := Algebra.TensorProduct.congr
    (AlgEquiv.refl : W.test.carrier ≃ₐ[W.test.carrier] W.test.carrier) eU.symm
  refine ⟨(eTensor.trans e).trans eW, fun x ↦ ?_⟩
  dsimp only [eTensor]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.coe_toAlgHom, he]
  rfl

private def transportLift {T R : Cover M (cyclic a B)} (e : T ≅ R) (σ : Lift R q) :
    Lift T q where
  pull {U W} u f :=
    (coverIsoApp e W).toRingHom.comp ((σ.pull u f).comp (coverIsoApp e U).symm.toRingHom)
  cartesian u f := cartesian_conj f.arrow (coverIsoApp e _) (coverIsoApp e _) (σ.cartesian u f)
  mul {_U W Z'} u v f h j ha hφ := RingHom.ext fun _x ↦
    congrArg (coverIsoApp e Z') ((RingHom.congr_fun (σ.mul u v f h j ha hφ) _).trans
      (congrArg (σ.pull v h) ((coverIsoApp e W).symm_apply_apply _).symm))
  cyclicPull {U W} f j ha hφ := RingHom.ext fun x ↦
    (congrArg (fun p : (R.alg U).obj →+* (R.alg W).obj ↦ coverIsoApp e W (p ((coverIsoApp e U).symm x)))
      (σ.cyclicPull f j ha hφ)).trans
      ((e.hom.natural j _).trans (congrArg (T.pull j) ((coverIsoApp e U).apply_symm_apply x)))

private def liftOfDiscrete (Y : W M B) : Lift (W.toCyclic a Y) (inclusion D) where
  pull _ f := Y.pull ((discreteLabels a).forgetLabel f)
  cartesian _ f := Y.cartesian ((discreteLabels a).forgetLabel f)
  mul _ _ f h j := Y.composition ((discreteLabels a).forgetLabel f)
    ((discreteLabels a).forgetLabel h) ((discreteLabels a).forgetLabel j)
  cyclicPull f j ha hφ := congrArg Y.pull (arrow_eq
    (f := (discreteLabels a).forgetLabel f) (h := (discreteLabels a).cyclicArrow j) ha hφ)

private theorem discrete_restriction_exists (T : Cover M (cyclic a (integral D)))
    (σ : Lift (((cyclicMap a).restrict M).obj T) (inclusion D)) :
    ∃ ρ, Restricts ρ σ := by
  let R := (cyclicMap a).restrict M
  let F := IntermediateQuotient.restrict M (reduce D)
  have : R.IsEquivalence := ainter a M
  have : F.IsEquivalence := discrete_germs M D
  -- Lift the full discrete descent datum, then identify its cyclic restriction with T.
  let Y := F.objPreimage (W.ofLift σ)
  let d := F.objObjPreimageIso (W.ofLift σ)
  let e₀ : R.obj T ≅ R.obj (W.toCyclic a Y) :=
    { hom := ⟨d.inv.app, fun f x ↦
        (d.inv.natural ((discreteLabels a).cyclicArrow f) x).trans
          (RingHom.congr_fun (labelled_cyclic_pull (discreteLabels a) σ f) _)⟩
      inv := ⟨d.hom.app, fun f x ↦
        (congrArg (d.hom.app _)
        (RingHom.congr_fun (labelled_cyclic_pull (discreteLabels a) σ f) x)).symm.trans
          (d.hom.natural ((discreteLabels a).cyclicArrow f) x)⟩
      hom_inv_id := Cover.Hom.ext (congrArg (fun h ↦ h.app) d.inv_hom_id)
      inv_hom_id := Cover.Hom.ext (congrArg (fun h ↦ h.app) d.hom_inv_id) }
  let e := R.preimageIso e₀
  have eh : R.map e.hom = e₀.hom := R.map_preimage _
  have ei : R.map e.inv = e₀.inv := R.map_preimage _
  refine ⟨transportLift e (liftOfDiscrete Y), fun {U Z'} u f h ha hφ ↦ ?_⟩
  let L := discreteLabels a
  let i : Map (Zv (special D)) (Zv (integral D)) := ⟨reduce D, le_rfl⟩
  have hj : i.onArrow (L.forgetLabel f) = (discreteLabels a).forgetLabel h := arrow_eq ha.symm hφ.symm
  have hk : (W.ofLift σ).pull (L.forgetLabel f) = σ.pull u f :=
    pull_congr σ (f := L.liftArrow (L.forgetLabel f)) (h := f) (L.forgetLabel_eq f) rfl rfl
  apply RingHom.ext
  intro x
  have hU := congrArg (fun k ↦ k.app U x) ei
  have hW (y : (Y.alg ((cyclicMap a).onTest Z')).obj) := congrArg (fun k ↦ k.app Z' y) eh
  have h1 : σ.pull u f x = d.inv.app Z' (d.hom.app Z' (σ.pull u f x)) :=
    (congrArg (fun k ↦ k.app Z' (σ.pull u f x)) d.inv_hom_id).symm
  have hh := d.hom.natural (L.forgetLabel f) x
  have hh' := (congrArg (d.hom.app Z') (RingHom.congr_fun hk x)).symm.trans hh
  have h2 := congrArg (d.inv.app Z')
    (hh'.trans (congrArg (fun j ↦ Y.pull j (d.hom.app U x)) hj))
  exact h1.trans (h2.trans ((hW _).symm.trans (congrArg
    (fun y ↦ coverIsoApp e ((cyclicMap a).onTest Z')
      (Y.pull ((discreteLabels a).forgetLabel h) y)) hU.symm)))

private theorem discrete_restriction_unique (T : Cover M (cyclic a (integral D)))
    (σ : Lift (((cyclicMap a).restrict M).obj T) (inclusion D))
    {ρ₁ ρ₂ : Lift T (inclusion D)} (h₁ : Restricts ρ₁ σ) (h₂ : Restricts ρ₂ σ) :
    ρ₁ = ρ₂ := by
  let R := (cyclicMap a).restrict M
  let F := IntermediateQuotient.restrict M (reduce D)
  have : R.IsEquivalence := ainter a M
  have : F.IsEquivalence := discrete_germs M D
  let i : Map (Zv (special D)) (Zv (integral D)) := ⟨reduce D, le_rfl⟩
  -- Faithfulness on cyclic covers forces the lifted comparison to be the identity.
  let d : F.obj (W.ofLift ρ₁) ⟶ F.obj (W.ofLift ρ₂) :=
    ⟨fun U ↦ AlgHom.id _ _, fun f x ↦ by
      let j := (discreteLabels a).liftArrow f
      let k := (discreteLabels a).liftArrow (i.onArrow f)
      exact RingHom.congr_fun ((h₂ _ j k rfl rfl).symm.trans (h₁ _ j k rfl rfl)) x⟩
  let e := F.preimage d
  have he := F.map_preimage d
  let eC : T ⟶ T :=
    ⟨e.app, fun f x ↦ by
      have h := e.natural ((discreteLabels a).cyclicArrow f) x
      exact (congrArg (e.app _)
        (RingHom.congr_fun (labelled_cyclic_pull (discreteLabels a) ρ₂ f) x)).symm.trans
        (h.trans (RingHom.congr_fun (labelled_cyclic_pull (discreteLabels a) ρ₁ f) _))⟩
  have hid : R.map eC = 𝟙 (R.obj T) :=
    Cover.Hom.ext (funext fun U ↦ congrArg (fun k ↦ k.app U) he)
  have hid' := R.map_injective (hid.trans (R.map_id T).symm)
  apply lift_ext
  intro U Z' u f
  let L := discreteLabels a
  let j := L.forgetLabel f
  have h₁' : (W.ofLift ρ₁).pull j = ρ₁.pull u f :=
    pull_congr ρ₁ (f := L.liftArrow j) (h := f) (L.forgetLabel_eq f) rfl rfl
  have h₂' : (W.ofLift ρ₂).pull j = ρ₂.pull u f :=
    pull_congr ρ₂ (f := L.liftArrow j) (h := f) (L.forgetLabel_eq f) rfl rfl
  ext x
  have hn := e.natural j x
  rw [h₁', h₂'] at hn
  have hU (y : (T.alg U).obj) : e.app U y = y := congrArg (fun k ↦ k.app U y) hid'
  have hW (y : (T.alg Z').obj) : e.app Z' y = y := congrArg (fun k ↦ k.app Z' y) hid'
  exact ((hW _).symm.trans (hn.trans (congrArg (ρ₁.pull u f) (hU x)))).symm

end

/-- Paper: Complete (IV.1.8.2.2), p. 398. Discrete unit descent on the
restriction lifts uniquely, without any common neighbourhood hypothesis. -/
theorem discrete_lift (T : Cover M (cyclic a (integral D)))
    (σ : Lift (((cyclicMap a).restrict M).obj T) (inclusion D)) :
    ∃! ρ, Restricts ρ σ := by
  obtain ⟨ρ, hρ⟩ := discrete_restriction_exists T σ
  exact ⟨ρ, hρ, fun _ h ↦ discrete_restriction_unique T σ h hρ⟩

section

local notation "E" => D.v.adicCompletion F
local notation "Top" => (⊤ : Subgroup Eˣ)
local notation "full" B => (⟨B, Top⟩ : Presentation D)

private theorem localLabeling (a : Generator D) :
    Nonempty (UnitLabels a (MonoidHom.id D.units) Top) := by
  obtain ⟨e, he, _⟩ := local_decomposition a
  exact ⟨labelsOfDecomposition a (e.toMulEquiv.trans Subgroup.topEquiv.symm) he⟩

private def localLabels (a : Generator D) : UnitLabels a (MonoidHom.id D.units) Top :=
  (localLabeling a).some

private def unitIncl (D : Place g) : D.units →* (⊤ : Subgroup (D.v.adicCompletion F)ˣ) :=
  Subgroup.topEquiv.symm.toMonoidHom.comp D.units.subtype

private theorem unitIncl_openEmbedding (D : Place g) : Topology.IsOpenEmbedding (unitIncl D) := by
  have ht : IsOpen ((⊤ : Subgroup (D.v.adicCompletion F)ˣ) : Set (D.v.adicCompletion F)ˣ) :=
    Subgroup.coe_top (G := (D.v.adicCompletion F)ˣ) ▸ isOpen_univ
  exact Topology.IsOpenEmbedding.of_comp _ ht.isOpenEmbedding_subtypeVal
    D.density.2.2.1.isOpenEmbedding_subtypeVal

private theorem labelled_continuous {T : Cover M (cyclic a B)}
    (ρ : Lift T (MonoidHom.id D.units)) (hρ : ρ.ContinuousAction) :
    (labelledFamily (localLabels a) ρ).ContinuousAction := by
  intro U S x
  -- Restrict the action on this test to the open subgroup of unit scalars.
  let A := labelledFamily (B := B) (localLabels a) ρ
  let := moduleTopology U.test.carrier (T.alg U).obj
  let op (v : S.group) : (T.alg U).obj →+* (T.alg U).obj := A.pull (S.act v)
  show Continuous (fun v : S.group ↦ op v x)
  let I : OpenSubgroup Top := ⟨S.group, S.isOpen⟩
  let K := I.comap (unitIncl D) (unitIncl_openEmbedding D).continuous
  let V : Set S.group := (fun v : S.group ↦ v.val.val) ⁻¹' (D.units : Set Eˣ)
  have hV : IsOpen V := D.density.2.2.1.preimage (continuous_subtypeVal.comp continuous_subtypeVal)
  let k : V → K := fun v ↦ ⟨⟨v.val.val.val, v.property⟩, v.val.property⟩
  let l : K →* S.group :=
    (unitIncl D).comp K.toSubgroup.subtype |>.codRestrict S.group (fun u ↦ u.property)
  have hl : Continuous l :=
    ((unitIncl_openEmbedding D).continuous.comp continuous_subtypeVal).subtype_mk _
  have hk : Continuous k := by
    have h : Continuous (fun v : V ↦ v.val.val.val) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    have h' : Continuous (fun v : V ↦ (⟨v.val.val.val, v.property⟩ : D.units)) :=
      h.subtype_mk (fun v ↦ v.property)
    exact h'.subtype_mk (fun v ↦ v.val.property)
  let f (u : K) : LiftArrow a (MonoidHom.id D.units) u.val U U :=
    ⟨S.act (l u), by
      have hs : (S.act (l u)).a = u.val.val := S.scalar (l u)
      change (S.act (l u)).a * u.val.val⁻¹ ∈ (cyclic a B).scalars
      rw [hs, mul_inv_cancel]
      exact (cyclic a B).scalars.one_mem⟩
  have hrestr (y : (T.alg U).obj) : ContinuousOn (fun v : S.group ↦ op v y) V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := hρ U K f (fun u ↦ S.scalar (l u))
      ((congrArg (fun v ↦ (S.act v).φ) (map_one l)).trans S.one)
      (fun u v ↦ (congrArg (fun t ↦ (S.act t).φ) (map_mul l u v)).trans (S.mul _ _))
      (fun b ↦ (S.continuous b).comp hl) y
    refine (h.comp hk).congr ?_
    intro v
    have hs : l (k v) = v.val := Subtype.ext (Subtype.ext rfl)
    have hv : A.pull (S.act v.val) = ρ.pull (k v).val (f (k v)) := by
      let L := localLabels a
      have he := ((L.mem_iff _ _).mp (f (k v)).allowed).choose_spec
      have he' := congrArg (fun t ↦ L.label ⟨(S.act t).a, (S.act t).allowed⟩) hs.symm
      exact pull_congr ρ (f := L.liftArrow (S.act v.val)) (h := f (k v)) (he'.trans he)
        (congrArg (fun t ↦ (S.act t).a) hs.symm) (congrArg (fun t ↦ (S.act t).φ) hs.symm)
    exact (RingHom.congr_fun hv y).symm
  -- The composition law transports continuity on this subgroup to each coset.
  apply continuous_iff_continuousAt.mpr
  intro s
  let Tₛ : S.group → S.group := fun v ↦ s⁻¹ * v
  have ht : Continuous Tₛ := continuous_const.mul continuous_id
  have hop : IsOpen (Tₛ ⁻¹' V) := hV.preimage ht
  have hmem : s ∈ Tₛ ⁻¹' V := by
    show (s⁻¹ * s).val.val ∈ D.units
    rw [inv_mul_cancel]
    exact D.units.one_mem
  apply ContinuousOn.continuousAt _ (hop.mem_nhds hmem)
  refine ((hrestr (op s x)).comp ht.continuousOn (fun _ h ↦ h)).congr ?_
  intro v _
  have he : s * Tₛ v = v := by
    show s * (s⁻¹ * v) = v
    exact mul_inv_cancel_left _ _
  have hs := congrArg (fun t ↦ (S.act t).a) he.symm
  have hφ := (congrArg (fun t ↦ (S.act t).φ) he.symm).trans (S.mul _ _)
  have hs' : (S.act v).a = (S.act s).a * (S.act (Tₛ v)).a :=
    hs.trans ((S.scalar _).trans (congrArg₂ (· * ·) (S.scalar s).symm (S.scalar (Tₛ v)).symm))
  exact RingHom.congr_fun (labelled_composition (localLabels a) ρ _ _ _ hs' hφ) x

private def fullOfLift {T : Cover M (cyclic a B)}
    (ρ : Lift T (MonoidHom.id D.units)) (hρ : ρ.ContinuousAction) : Cover M (full B) where
  toFamily := labelledFamily (localLabels a) ρ
  descent :=
    { cartesian := fun f ↦ ρ.cartesian _ ((localLabels a).liftArrow f)
      identity := labelled_identity (localLabels a) ρ
      composition := labelled_composition (localLabels a) ρ
      continuous := labelled_continuous ρ hρ }

private def fullToCyclic (a : Generator D) (Y : Cover M (full B)) : Cover M (cyclic a B) where
  alg := Y.alg
  pull f := Y.pull ((localLabels a).cyclicArrow f)
  descent :=
    { cartesian := fun f ↦ Y.descent.cartesian ((localLabels a).cyclicArrow f)
      identity := fun f ↦ Y.descent.identity ((localLabels a).cyclicArrow f)
      composition := fun f h j ↦ Y.descent.composition ((localLabels a).cyclicArrow f)
        ((localLabels a).cyclicArrow h) ((localLabels a).cyclicArrow j)
      continuous := cyclicContinuous _ }

private def liftOfFull {Y : Cover M (full B)} :
    Lift (fullToCyclic a Y) (MonoidHom.id D.units) where
  pull _ f := Y.pull f.arrow
  cartesian _ f := Y.descent.cartesian f.arrow
  mul _ _ f h j := Y.descent.composition f.arrow h.arrow j.arrow
  cyclicPull _f _h ha hφ := congrArg Y.pull (arrow_eq (Q := full B) ha hφ)

private theorem liftOfFull_continuous (Y : Cover M (full B)) :
    (liftOfFull (a := a) (Y := Y)).ContinuousAction := by
  intro U S f ha h₁ hmul hcont x
  let i : S →* Top := (unitIncl D).comp S.toSubgroup.subtype
  have hi : Topology.IsOpenEmbedding i :=
    (unitIncl_openEmbedding D).comp S.isOpen.isOpenEmbedding_subtypeVal
  let e := MonoidHom.ofInjective hi.injective
  have hf : Continuous e := hi.continuous.subtype_mk _
  have hg : Continuous e.symm := hi.isEmbedding.continuous_iff.mpr
    (continuous_subtypeVal.congr (fun v ↦ (congrArg Subtype.val (e.apply_symm_apply v)).symm))
  have hopen : IsOpen (i.range : Set Top) := by
    rw [MonoidHom.coe_range, ← Set.image_univ]
    exact hi.isOpenMap _ isOpen_univ
  let A : Stable (full B) U :=
    { group := i.range
      isOpen := hopen
      act := fun u ↦ (f (e.symm u)).arrow
      scalar := fun u ↦ (ha (e.symm u)).trans
        (show (i (e.symm u)).val = u.val.val from
          congrArg (fun t : i.range ↦ t.val.val) (e.apply_symm_apply u))
      one := by rw [map_one]; exact h₁
      mul := fun u v ↦ by rw [map_mul]; exact hmul _ _
      continuous := fun b ↦ (hcont b).comp hg }
  let := moduleTopology U.test.carrier (Y.alg U).obj
  have h := Y.descent.continuous U A x
  refine (h.comp hf).congr ?_
  intro u
  exact congrArg (fun v ↦ Y.pull (f v).arrow x) (e.symm_apply_apply u)

private theorem transportLift_continuous [TopologicalSpace G]
    {T R : Cover M (cyclic a B)} (e : T ≅ R) (σ : Lift R q) (hσ : σ.ContinuousAction) :
    (transportLift e σ).ContinuousAction := by
  intro U S f ha h₁ hm hc x
  let := moduleTopology U.test.carrier (T.alg U).obj
  let := moduleTopology U.test.carrier (R.alg U).obj
  have : ContinuousAdd (T.alg U).obj := IsModuleTopology.toContinuousAdd U.test.carrier _
  have : ContinuousSMul U.test.carrier (T.alg U).obj :=
    IsModuleTopology.toContinuousSMul U.test.carrier _
  have he : Continuous (e.hom.app U) :=
    IsModuleTopology.continuous_of_linearMap (e.hom.app U).toLinearMap
  exact he.comp (hσ U S f ha h₁ hm hc ((coverIsoApp e U).symm x))

private theorem continuous_restriction_exists (T : Cover M (cyclic a (integral D)))
    (σ : Lift (((cyclicMap a).restrict M).obj T) (MonoidHom.id D.units))
    (hσ : σ.ContinuousAction) : ∃ ρ, Restricts ρ σ ∧ ρ.ContinuousAction := by
  let R := (cyclicMap a).restrict M
  let F := (sToV D).restrict M
  have : R.IsEquivalence := ainter a M
  have : F.IsEquivalence := germs D M
  -- The continuous scalar equivalence lifts the action and its continuity together.
  let Y := F.objPreimage (fullOfLift σ hσ)
  let d := F.objObjPreimageIso (fullOfLift σ hσ)
  let e₀ : R.obj T ≅ R.obj (fullToCyclic a Y) :=
    { hom := ⟨d.inv.app, fun f x ↦
        (d.inv.natural ((localLabels a).cyclicArrow f) x).trans
          (RingHom.congr_fun (labelled_cyclic_pull (localLabels a) σ f) _)⟩
      inv := ⟨d.hom.app, fun f x ↦
        (congrArg (d.hom.app _) (RingHom.congr_fun (labelled_cyclic_pull (localLabels a) σ f) x)).symm.trans
          (d.hom.natural ((localLabels a).cyclicArrow f) x)⟩
      hom_inv_id := Cover.Hom.ext (congrArg (fun h ↦ h.app) d.inv_hom_id)
      inv_hom_id := Cover.Hom.ext (congrArg (fun h ↦ h.app) d.hom_inv_id) }
  let e := R.preimageIso e₀
  have eh : R.map e.hom = e₀.hom := R.map_preimage _
  have ei : R.map e.inv = e₀.inv := R.map_preimage _
  refine ⟨transportLift e liftOfFull, (fun {U Z'} u f h ha hφ ↦ ?_),
    transportLift_continuous e liftOfFull (liftOfFull_continuous Y)⟩
  let L := localLabels a
  let i := sToV D
  have hj : i.onArrow (f.arrow) = h.arrow := arrow_eq ha.symm hφ.symm
  have hk : (fullOfLift σ hσ).pull (f.arrow) = σ.pull u f :=
    pull_congr σ (f := L.liftArrow (f.arrow)) (h := f) (L.forgetLabel_eq f) rfl rfl
  apply RingHom.ext
  intro x
  have hU := congrArg (fun k ↦ k.app U x) ei
  have hW (y : (Y.alg ((cyclicMap a).onTest Z')).obj) := congrArg (fun k ↦ k.app Z' y) eh
  have h1 : σ.pull u f x = d.inv.app Z' (d.hom.app Z' (σ.pull u f x)) :=
    (congrArg (fun k ↦ k.app Z' (σ.pull u f x)) d.inv_hom_id).symm
  have hh := d.hom.natural (f.arrow) x
  have hh' := (congrArg (d.hom.app Z') (RingHom.congr_fun hk x)).symm.trans hh
  have h2 := congrArg (d.inv.app Z')
    (hh'.trans (congrArg (fun j ↦ Y.pull j (d.hom.app U x)) hj))
  exact h1.trans (h2.trans ((hW _).symm.trans (congrArg
    (fun y ↦ coverIsoApp e ((cyclicMap a).onTest Z')
      (Y.pull (h.arrow) y)) hU.symm)))

private theorem continuous_restriction_unique (T : Cover M (cyclic a (integral D)))
    (σ : Lift (((cyclicMap a).restrict M).obj T) (MonoidHom.id D.units))
    {ρ₁ ρ₂ : Lift T (MonoidHom.id D.units)} (h₁ : Restricts ρ₁ σ) (h₂ : Restricts ρ₂ σ)
    (hc₁ : ρ₁.ContinuousAction) (hc₂ : ρ₂.ContinuousAction) : ρ₁ = ρ₂ := by
  let R := (cyclicMap a).restrict M
  let F := (sToV D).restrict M
  have : R.IsEquivalence := ainter a M
  have : F.IsEquivalence := germs D M
  let i := sToV D
  let d : F.obj (fullOfLift ρ₁ hc₁) ⟶ F.obj (fullOfLift ρ₂ hc₂) :=
    ⟨fun U ↦ AlgHom.id _ _, fun f x ↦ by
      let j := (localLabels a).liftArrow f
      let k := (localLabels a).liftArrow (i.onArrow f)
      exact RingHom.congr_fun ((h₂ _ j k rfl rfl).symm.trans (h₁ _ j k rfl rfl)) x⟩
  let e := F.preimage d
  have he := F.map_preimage d
  let eC : T ⟶ T :=
    ⟨e.app, fun f x ↦ by
      have h := e.natural ((localLabels a).cyclicArrow f) x
      exact (congrArg (e.app _) (RingHom.congr_fun (labelled_cyclic_pull (localLabels a) ρ₂ f) x)).symm.trans
        (h.trans (RingHom.congr_fun (labelled_cyclic_pull (localLabels a) ρ₁ f) _))⟩
  have hid : R.map eC = 𝟙 (R.obj T) :=
    Cover.Hom.ext (funext fun U ↦ congrArg (fun k ↦ k.app U) he)
  have hid' := R.map_injective (hid.trans (R.map_id T).symm)
  apply lift_ext
  intro U Z' u f
  let L := localLabels a
  let j := (localLabels a).forgetLabel f
  have h₁' : (fullOfLift ρ₁ hc₁).pull j = ρ₁.pull u f :=
    pull_congr ρ₁ (f := L.liftArrow j) (h := f) (L.forgetLabel_eq f) rfl rfl
  have h₂' : (fullOfLift ρ₂ hc₂).pull j = ρ₂.pull u f :=
    pull_congr ρ₂ (f := L.liftArrow j) (h := f) (L.forgetLabel_eq f) rfl rfl
  ext x
  have hn := e.natural j x
  rw [h₁', h₂'] at hn
  have hU (y : (T.alg U).obj) : e.app U y = y := congrArg (fun k ↦ k.app U y) hid'
  have hW (y : (T.alg Z').obj) : e.app Z' y = y := congrArg (fun k ↦ k.app Z' y) hid'
  exact ((hW _).symm.trans (hn.trans (congrArg (ρ₁.pull u f) (hU x)))).symm

end

/-- Paper: Complete (IV.1.8.2.2), p. 398. Continuous unit descent on the
restriction lifts uniquely as continuous descent. -/
theorem continuous_lift (T : Cover M (cyclic a (integral D)))
    (σ : Lift (((cyclicMap a).restrict M).obj T) (MonoidHom.id D.units))
    (hσ : σ.ContinuousAction) : ∃! ρ, Restricts ρ σ ∧ ρ.ContinuousAction := by
  obtain ⟨ρ, hρ, hcρ⟩ := continuous_restriction_exists T σ hσ
  exact ⟨ρ, ⟨hρ, hcρ⟩, fun _ h ↦ continuous_restriction_unique T σ h.1 hρ h.2 hcρ⟩

/-- Paper: Complete (IV.1.8.3.1), p. 399. Γ_Δ acts on M by the first projection. -/
@[expose] def first (Δ : Level D) : unitGroup Δ →* D.units :=
  (MonoidHom.fst D.units (J Δ)).comp (unitGroup Δ).subtype

variable {T : Cover M (cyclic a B)} (ρ : Lift T (inclusion D)) {Δ : Level D}

/-- Paper: Complete Lemma IV.1.8.3.1, p. 399. Agreement on the diagonal
on every test and every descent arrow. -/
@[expose] def ExtendsAction (ρ : Lift T (inclusion D)) (σ : Lift T (first Δ)) : Prop :=
  ∀ {U Z' : X M B} (u : gamma0 D) (f : LiftArrow a (inclusion D) u U Z'),
    σ.pull (unitDiagonal Δ u) ⟨f.arrow, f.allowed⟩ = ρ.pull u f

section

open scoped TensorProduct
open Algebra.FormallyUnramified TauCeti.ValuationSpectrum

-- Over a field the target is a finite product of fields. We will use one
-- such fibre to detect equality of arbitrary maps between two covers.
private theorem finite_field_homs {k A C : Type*} [Field k] [CommRing A] [CommRing C]
    [Algebra k A] [Algebra k C] [Module.Finite k A] [Module.Finite k C] [Algebra.Etale k C] :
    Finite (A →ₐ[k] C) := by
  have : IsArtinianRing C := IsArtinianRing.of_finite k _
  have : IsReduced C := Algebra.FormallyUnramified.isReduced_of_field k _
  let e := (IsArtinianRing.equivPi C).restrictScalars k
  let p (m : MaximalSpectrum C) := (Pi.evalAlgHom k _ m).comp e.toAlgHom
  have : ∀ m : MaximalSpectrum C, Finite (A →ₐ[k] C ⧸ m.asIdeal) := fun m ↦ by
    let := Ideal.Quotient.field m.asIdeal
    infer_instance
  exact Finite.of_injective (fun f : A →ₐ[k] C ↦ fun m ↦ (p m).comp f)
    fun _ _ h ↦ AlgHom.ext fun x ↦ e.injective
      (funext fun m ↦ AlgHom.congr_fun (congrFun h m) x)

private theorem cartesian_detection {T Y : Cover M (cyclic a B)} (f h : T ⟶ Y)
    {U Z' : X M B} (j : LocalCompletion.Arrow (cyclic a B) U Z')
    (he : f.app U = h.app U) : f.app Z' = h.app Z' := by
  let := j.φ.toRingHom.toAlgebra
  obtain ⟨e, e_spec⟩ := Y.descent.cartesian j
  apply AlgHom.ext
  intro z
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.inductionOn with
  | tmul s x =>
    have hs : e (s ⊗ₜ x) = s • Y.pull j x := by
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, e_spec]
    have hd : f.app Z' (Y.pull j x) = h.app Z' (Y.pull j x) :=
      (f.natural j x).trans ((congrArg (T.pull j) (AlgHom.congr_fun he x)).trans (h.natural j x).symm)
    rw [hs, map_smul, map_smul, hd]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem hom_finite_special (T Y : Cover M (cyclic a (special D))) :
    Finite (T ⟶ Y) := by
  obtain ⟨t⟩ := towerParameter_nonempty D.w M
  obtain ⟨_, U, _, hfield, _, _, _, hinit, _⟩ := special_point t
  let := hfield.toField
  have : Finite ((Y.alg U).obj →ₐ[U.test.carrier] (T.alg U).obj) := finite_field_homs
  refine Finite.of_injective (fun f : T ⟶ Y ↦ f.app U) fun f h he ↦ ?_
  apply Cover.Hom.ext
  funext Z'
  obtain ⟨j, _, _⟩ := hinit Z'
  let j' : LocalCompletion.Arrow (cyclic a (special D)) U Z' :=
    ⟨j.a, bot_le (α := Subgroup _) j.allowed, j.φ, j.coeff, j.point⟩
  exact cartesian_detection f h j' he

-- Cutting out the equalizer idempotent leaves exactly the summand on which
-- the two maps disagree. Its rank is locally constant and commutes with base change.
private def disagreementIdeal {R A P : Type*} [CommRing R] [CommRing A] [CommRing P]
    [Algebra R A] [Algebra R P]
    [Algebra.FormallyUnramified R P] [Algebra.EssFiniteType R P] (f h : P →ₐ[R] A) : Ideal A :=
  Ideal.span {equalizerIdempotent f h}

local notation "Diff[" f "," h "]" => _ ⧸ disagreementIdeal f h

private theorem disagreement_etale {R A P : Type*} [CommRing R] [CommRing A] [CommRing P]
    [Algebra R A] [Algebra R P]
    [Algebra.Etale R P] [Algebra.Etale R A] (f h : P →ₐ[R] A) : Algebra.Etale R Diff[f, h] := by
  let d := equalizerIdempotent f h
  have hd : IsIdempotentElem d := isIdempotentElem_equalizerIdempotent f h
  have : IsLocalization.Away (1 - d) Diff[f, h] :=
    IsLocalization.away_of_isIdempotentElem hd.one_sub
      (by
        change RingHom.ker (Ideal.Quotient.mk (Ideal.span {d})) = Ideal.span {1 - (1 - d)}
        rw [sub_sub_cancel]
        exact Ideal.mk_ker)
      Ideal.Quotient.mk_surjective
  have : Algebra.Etale A Diff[f, h] := Algebra.Etale.of_isLocalizationAway (1 - d)
  exact Algebra.Etale.comp R A Diff[f, h]

private theorem disagreement_eq_zero_iff {R A P : Type*} [CommRing R] [CommRing A] [CommRing P]
    [Algebra R A] [Algebra R P]
    [Algebra.Etale R P] [Algebra.Etale R A] (f h : P →ₐ[R] A) :
    Subsingleton Diff[f, h] ↔ f = h := by
  rw [← equalizerIdempotent_eq_one_iff]
  let d := equalizerIdempotent f h
  have hd : IsIdempotentElem d := isIdempotentElem_equalizerIdempotent f h
  constructor
  · intro hs
    have h₀ : (Ideal.Quotient.mk (disagreementIdeal f h)) 1 = 0 := Subsingleton.elim _ _
    have h₁ : 1 ∈ Ideal.span {d} := Ideal.Quotient.eq_zero_iff_mem.mp h₀
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h₁
    have h := congrArg (d * ·) hz
    rw [← mul_assoc, hd.eq, mul_one] at h
    exact h.trans hz.symm
  · intro he
    have h₁ : (1 : Diff[f, h]) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (show 1 ∈ Ideal.span {d} from
        (show d = 1 from he) ▸ Ideal.mem_span_singleton_self d)
    exact subsingleton_of_zero_eq_one h₁.symm

private theorem equalizer_baseChange {R S A C P Q : Type*} [CommRing R] [CommRing S] [CommRing A]
    [CommRing C] [Algebra R S] [Algebra R A] [Algebra S C]
    [Algebra.Etale R A] [Algebra.Etale S C]
    [CommRing P] [CommRing Q] [Algebra R P] [Algebra S Q]
    [Algebra.Etale R P] [Algebra.Etale S Q]
    (b : S ⊗[R] P ≃ₐ[S] Q) (e : S ⊗[R] A ≃ₐ[S] C) {f h : P →ₐ[R] A} {f' h' : Q →ₐ[S] C}
    (hf : ∀ x, f' (b (1 ⊗ₜ x)) = e (1 ⊗ₜ f x))
    (hh : ∀ x, h' (b (1 ⊗ₜ x)) = e (1 ⊗ₜ h x)) :
    e (1 ⊗ₜ equalizerIdempotent f h) = equalizerIdempotent f' h' := by
  let := ((algebraMap S C).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq' rfl
  let ψ : A →ₐ[R] C := (e.restrictScalars R).toAlgHom.comp Algebra.TensorProduct.includeRight
  let d := equalizerIdempotent f h
  let d' := equalizerIdempotent f' h'
  have hle : ψ d * d' = d' := by
    rw [show d = equalizerIdempotent f h from rfl, map_equalizerIdempotent]
    apply equalizerIdempotent_mul_eq_iff.mpr
    intro x
    exact congrArg (· * d') (hf x).symm |>.trans
      ((apply_mul_equalizerIdempotent f' h' (b (1 ⊗ₜ x))).trans (congrArg (· * d') (hh x)))
  have hge : d' * ψ d = ψ d := by
    apply equalizerIdempotent_mul_eq_iff.mpr
    intro x
    obtain ⟨y, rfl⟩ := b.surjective x
    induction y using TensorProduct.inductionOn with
    | tmul s y =>
      have hs : b (s ⊗ₜ y) = s • b (1 ⊗ₜ y) := by
        rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
      have hy := congrArg ψ (apply_mul_equalizerIdempotent f h y)
      rw [map_mul, map_mul] at hy
      rw [hs, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc]
      exact congrArg (s • ·) ((congrArg (· * ψ d) (hf y)).trans
        (hy.trans (congrArg (· * ψ d) (hh y).symm)))
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  exact hge.symm.trans ((mul_comm d' (ψ d)).trans hle)

private theorem disagreement_rank_baseChange {R S A C P Q : Type*} [CommRing R] [CommRing S]
    [CommRing A] [CommRing C] [Algebra R S] [Algebra R A] [Algebra S C]
    [Module.Finite R A] [Module.Finite S C] [Algebra.Etale R A] [Algebra.Etale S C]
    [CommRing P] [CommRing Q] [Algebra R P] [Algebra S Q]
    [Algebra.Etale R P] [Algebra.Etale S Q]
    (b : S ⊗[R] P ≃ₐ[S] Q) (e : S ⊗[R] A ≃ₐ[S] C) {f h : P →ₐ[R] A} {f' h' : Q →ₐ[S] C}
    (hf : ∀ x, f' (b (1 ⊗ₜ x)) = e (1 ⊗ₜ f x))
    (hh : ∀ x, h' (b (1 ⊗ₜ x)) = e (1 ⊗ₜ h x)) (p : PrimeSpectrum S) :
    Module.rankAtStalk Diff[f', h'] p =
      Module.rankAtStalk Diff[f, h] (p.comap (algebraMap R S)) := by
  let d := equalizerIdempotent f h
  let d' := equalizerIdempotent f' h'
  let e' : S ⊗[R] Diff[f, h] ≃ₐ[S] Diff[f', h'] :=
    (Algebra.TensorProduct.tensorQuotientEquiv S A S (Ideal.span {d})).trans <|
      Ideal.quotientEquivAlg _ _ e (by
        change Ideal.span {d'} = ((Ideal.span {d}).map _).map _
        rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
        exact congrArg (fun x ↦ Ideal.span {x}) (equalizer_baseChange b e hf hh).symm)
  have : Module.Finite R Diff[f, h] := inferInstance
  have : Module.Finite S Diff[f', h'] := inferInstance
  have := disagreement_etale f h
  have := disagreement_etale f' h'
  rw [Module.rankAtStalk_eq_of_equiv e'.symm.toLinearEquiv, Module.rankAtStalk_baseChange]

private def agreementAt {T Y : Cover M (cyclic a B)} (f h : T ⟶ Y) (U : X M B)
    (x : spa U.test.plus) : Prop :=
  Module.rankAtStalk Diff[(f.app U), (h.app U)] (suppFun x.val) = 0

private theorem agreementAt_clopen {T Y : Cover M (cyclic a B)} (f h : T ⟶ Y) (U : X M B) :
    IsClopen {x : spa U.test.plus | agreementAt f h U x} := by
  have := disagreement_etale (f.app U) (h.app U)
  have : Module.FinitePresentation U.test.carrier Diff[(f.app U), (h.app U)] :=
    Module.FinitePresentation.of_finite_of_finitePresentation U.test.carrier _
  have hc := (Module.isLocallyConstant_rankAtStalk (R := U.test.carrier)
    (M := Diff[(f.app U), (h.app U)])).isClopen_fiber 0
  exact hc.preimage (continuous_suppFun.comp continuous_subtypeVal)

private theorem agreementAt_pullback {T Y : Cover M (cyclic a B)} (f h : T ⟶ Y)
    {U Z' : X M B} (j : LocalCompletion.Arrow (cyclic a B) U Z')
    (z : spa Z'.test.plus) (x : spa U.test.plus) (hz : comap j.φ.toRingHom z.val = x.val) :
    agreementAt f h Z' z ↔ agreementAt f h U x := by
  let := j.φ.toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := Y.descent.cartesian j
  obtain ⟨e, he⟩ := T.descent.cartesian j
  have hf (x : (Y.alg U).obj) : f.app Z' (b (1 ⊗ₜ x)) = e (1 ⊗ₜ f.app U x) :=
    (congrArg (f.app Z') (hb x)).trans ((f.natural j x).trans (he _).symm)
  have hh (x : (Y.alg U).obj) : h.app Z' (b (1 ⊗ₜ x)) = e (1 ⊗ₜ h.app U x) :=
    (congrArg (h.app Z') (hb x)).trans ((h.natural j x).trans (he _).symm)
  have hp : (suppFun z.val).comap (algebraMap U.test.carrier Z'.test.carrier) =
      suppFun x.val := (suppFun_comap _ _).symm.trans (congrArg suppFun hz)
  exact Iff.of_eq (congrArg (· = 0) ((disagreement_rank_baseChange b e hf hh (suppFun z.val)).trans
    (congrArg (Module.rankAtStalk Diff[(f.app U), (h.app U)]) hp)))

-- A nonzero idempotent survives at a valuation of the corresponding closed summand.
private theorem idempotent_visible {U : X M B} {e : U.test.carrier}
    (he : IsIdempotentElem e) (hne : e ≠ 0) : ∃ x : spa U.test.plus, e ∉ supp x.val := by
  let I : Ideal U.test.carrier := Ideal.span {1 - e}
  have hI : ∀ r, r ∈ I ↔ e * r = 0 := by
    intro r
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      rw [← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]
    · intro hz
      exact ⟨r, by rw [sub_mul, one_mul, hz, sub_zero]⟩
  have hc : IsClosed (I : Set U.test.carrier) := by
    have heq : (I : Set U.test.carrier) = (fun r ↦ e * r) ⁻¹' {0} :=
      Set.ext hI
    rw [heq]
    exact isClosed_singleton.preimage (continuous_const.mul continuous_id)
  have hp : TauCeti.Huber.IsRingOfIntegralElements U.test.plus :=
    ⟨U.test.isOpen_plus, U.test.isIntegrallyClosedIn_plus, U.test.le_powerBounded⟩
  have hq : (spa (U.test.plus.map (Ideal.Quotient.mk I))).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hempty
    have hh := (spa_eq_empty_iff_one_mem_closure_zero (TauCeti.Huber.Pair.quotient ⟨_, hp⟩ I).plus
      (TauCeti.Huber.Pair.quotient ⟨_, hp⟩ I).isRingOfIntegralElements).mp
      (by rwa [TauCeti.Huber.Pair.quotient_plus, spa_integralClosure])
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.mk_mem_closure_zero_iff,
      hc.closure_eq] at hh
    exact hne ((mul_one e).symm.trans ((hI 1).mp hh))
  obtain ⟨x, hx⟩ := hq
  have hmap (r : U.test.carrier) (hr : r ∈ U.test.plus) :
      Ideal.Quotient.mk I r ∈ U.test.plus.map (Ideal.Quotient.mk I) :=
    Subring.mem_map.mpr ⟨r, hr, rfl⟩
  let j := spaComap (Ideal.Quotient.mk I) continuous_quotient_mk' U.test.plus
    (U.test.plus.map (Ideal.Quotient.mk I)) hmap
  let z := j ⟨x, hx⟩
  have hz : z ∈ Subtype.val ⁻¹' {v : TauCeti.ValuationSpectrum U.test.carrier | I ≤ v.supp} :=
    range_spaComap_quotientMk I U.test.plus ▸ Set.mem_range_self (f := j) ⟨x, hx⟩
  refine ⟨z, fun h ↦ ?_⟩
  have hm : 1 - e ∈ supp z.val := hz (Ideal.mem_span_singleton_self (1 - e))
  have h' := (supp z.val).add_mem hm h
  rw [sub_add_cancel] at h'
  exact (inferInstance : (supp z.val).IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h')

private theorem agreementAt_detects {T Y : Cover M (cyclic a B)} (f h : T ⟶ Y)
    (U : X M B) (hu : ∀ x : spa U.test.plus, agreementAt f h U x) : f.app U = h.app U := by
  let C := Diff[(f.app U), (h.app U)]
  have : Algebra.Etale U.test.carrier C := disagreement_etale (f.app U) (h.app U)
  have : Module.FinitePresentation U.test.carrier C :=
    Module.FinitePresentation.of_finite_of_finitePresentation U.test.carrier C
  apply (disagreement_eq_zero_iff _ _).mp
  apply (Module.rankAtStalk_eq_zero_iff_subsingleton (R := U.test.carrier)).mp
  funext p
  by_contra hp
  have hc := (Module.isLocallyConstant_rankAtStalk (R := U.test.carrier) (M := C)).isClopen_fiber 0
  obtain ⟨e, he, hU⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hc.compl
  have hne : e ≠ 0 := fun h ↦ (show p ∈ (PrimeSpectrum.basicOpen e : Set _) from hU ▸ hp)
    (h.symm ▸ p.asIdeal.zero_mem)
  obtain ⟨x, hx⟩ := idempotent_visible (U := U) he hne
  have hx' : suppFun x.val ∈ (PrimeSpectrum.basicOpen e : Set _) := by
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, suppFun_asIdeal]
    exact hx
  rw [← hU] at hx'
  exact hx' (hu x)

-- Common refinements make agreement independent of the chart. The resulting
-- clopen set on the connected quotient is determined by any one of its points.
private theorem agreementAt_atlas {T Y : Cover M (cyclic a B)} {t : TowerParameter D.w M}
    (Q : OrbitAtlas a t B) (f h : T ⟶ Y) [ConnectedSpace Q.space] {U : X M B}
    {x : spa U.test.plus} (hx : agreementAt f h U x) : f = h := by
  let s : Set Q.space := {y | ∃ (W : X M B) (w : spa W.test.plus),
    Q.proj W w = y ∧ agreementAt f h W w}
  have hs (W : X M B) (w : spa W.test.plus) :
      Q.proj W w ∈ s ↔ agreementAt f h W w := by
    constructor
    · rintro ⟨V, v, he, hv⟩
      obtain ⟨Z', j, k, z, hj, hk⟩ := (Q.orbit V W v w).mp he
      exact (agreementAt_pullback f h k z w hk).mp ((agreementAt_pullback f h j z v hj).mpr hv)
    · intro h
      exact ⟨W, w, rfl, h⟩
  have hopen : IsOpen s := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨A, w, rfl⟩ := Q.cover y
    refine ⟨Q.proj A.chart '' {v | agreementAt f h A.chart v},
      fun _ ⟨v, hv, he⟩ ↦ he ▸ (hs A.chart v).mpr hv,
      (Q.charts A).isOpenMap _ (agreementAt_clopen f h A.chart).2, ⟨w, (hs _ _).mp hy, rfl⟩⟩
  have hclosed : IsClosed s := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨A, w, rfl⟩ := Q.cover y
    refine ⟨Q.proj A.chart '' {v | agreementAt f h A.chart v}ᶜ,
      fun _ ⟨v, hv, he⟩ ↦ he ▸ (fun h ↦ hv ((hs _ _).mp h)),
      (Q.charts A).isOpenMap _ (agreementAt_clopen f h A.chart).1.isOpen_compl,
      ⟨w, fun h ↦ hy ((hs _ _).mpr h), rfl⟩⟩
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨Q.proj U x, (hs U x).mpr hx⟩
  exact Cover.Hom.ext (funext fun W ↦ agreementAt_detects f h W (fun w ↦ (hs _ _).mp (hall ▸ Set.mem_univ _)))

private theorem hom_finite_generic (T Y : Cover M (cyclic a B))
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) : Finite (T ⟶ Y) := by
  obtain ⟨t⟩ := towerParameter_nonempty D.w M
  obtain ⟨Q⟩ := orbitAtlas_nonempty a t hB
  have := orbit_connected a t Q hB
  let y : Q.space := Classical.choice inferInstance
  obtain ⟨A, x, _⟩ := Q.cover y
  let U := A.chart
  let p := suppFun x.val
  let k := p.asIdeal.ResidueField
  let C := k ⊗[U.test.carrier] (T.alg U).obj
  let P := k ⊗[U.test.carrier] (Y.alg U).obj
  let eval (f : T ⟶ Y) : P →ₐ[k] C := Algebra.TensorProduct.map (AlgHom.id k k) (f.app U)
  have : Finite (P →ₐ[k] C) := finite_field_homs
  refine Finite.of_injective eval fun f h hfh ↦ ?_
  apply agreementAt_atlas Q f h (x := x)
  let q : PrimeSpectrum k := ⟨⊥, inferInstance⟩
  have hp : q.comap (algebraMap U.test.carrier k) = p := by
    apply PrimeSpectrum.ext
    exact Ideal.ker_algebraMap_residueField _
  have hr := disagreement_rank_baseChange (AlgEquiv.refl : P ≃ₐ[k] P) (AlgEquiv.refl : C ≃ₐ[k] C)
    (f' := eval f) (h' := eval h)
    (fun x ↦ Algebra.TensorProduct.map_tmul _ _ _ x)
    (fun x ↦ Algebra.TensorProduct.map_tmul _ _ _ x) q
  have : Subsingleton Diff[(eval f), (eval h)] := (disagreement_eq_zero_iff _ _).mpr hfh
  have hz := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton
    (R := k) (M := Diff[(eval f), (eval h)])) q
  exact (congrArg (Module.rankAtStalk Diff[(f.app U), (h.app U)])
    hp.symm).trans (hr.symm.trans hz)

private theorem hom_finite (T Y : Cover M (cyclic a B))
    (hB : B = generic D ∨ (∃ A : ClosureData D, B = geometric A) ∨ B = special D) :
    Finite (T ⟶ Y) := by
  rcases hB with h | h | rfl
  · exact hom_finite_generic T Y (Or.inl h)
  · exact hom_finite_generic T Y (Or.inr h)
  · exact hom_finite_special T Y

end

/-- Paper: Complete proof of Lemma IV.1.8.3.1, p. 399. Finiteness of
the group of automorphisms over M, respecting the retained lift on S. -/
theorem deck_finite (T : Cover M (cyclic a B))
    (hB : B = generic D ∨ (∃ A : ClosureData D, B = geometric A) ∨ B = special D) :
    Finite (Aut T) := by
  have := hom_finite T T hB
  exact Finite.of_injective (fun f : Aut T ↦ f.asIso.hom) fun _ _ he ↦ Aut.ext (Iso.ext he)

section

variable {U V W : X M B} {T R : Cover M (cyclic a B)}
open scoped TensorProduct

private def incoming (a : Generator D) (q : G →* D.units) (u : G) (V : X M B) :
    LiftArrow a q u (shift (q u) V) V :=
  ⟨⟨(q u).val, Subgroup.mem_top _, 𝟙 V.test, RingHom.id_comp _,
    PuncturedTowerPoint.map_id _⟩, by
    simp only [mul_inv_cancel, Subgroup.one_mem]⟩

private theorem pt_eq {U V : IntegralLocalTest M D.w.w} (h : U = V) :
    HEq U.pt V.pt := h ▸ HEq.rfl

private def outgoing (a : Generator D) (q : G →* D.units) (u : G) (V : X M B) :
    LiftArrow a q u⁻¹ V (shift (q u) V) := by
  refine ⟨⟨(q u⁻¹).val, Subgroup.mem_top _, 𝟙 V.test, RingHom.id_comp _, ?_⟩, ?_⟩
  · have he : translate D (q u⁻¹).val (translate D (q u).val V.toIntegralLocalTest) =
        V.toIntegralLocalTest := by
      rw [← translate_mul, map_inv, Subgroup.coe_inv, inv_mul_cancel]
      have ho := translate_global D (1 : Fˣ) V.toIntegralLocalTest
      rw [map_one] at ho
      exact ho.trans (congrArg (fun t ↦ { V.toIntegralLocalTest with pt := t }) (one_smul Fˣ V.pt))
    exact (PuncturedTowerPoint.map_id _).trans (eq_of_heq (pt_eq (D := D) he).symm)
  · simp only [mul_inv_cancel, Subgroup.one_mem]

private theorem lift_mul (σ : Lift T q) {u v w : G} (hw : w = u * v)
    (f : LiftArrow a q u U V) (g : LiftArrow a q v V W) (j : LiftArrow a q w U W)
    (ha : j.arrow.a = f.arrow.a * g.arrow.a) (hφ : j.arrow.φ = f.arrow.φ ≫ g.arrow.φ) :
    σ.pull w j = (σ.pull v g).comp (σ.pull u f) := by
  subst w
  exact σ.mul _ _ f g j ha hφ

private theorem lift_over (σ : Lift T q) {u : G} (f : LiftArrow a q u U V) (x : U.test.carrier) :
    σ.pull u f (algebraMap _ _ x) = algebraMap V.test.carrier (T.alg V).obj
      (f.arrow.φ.toRingHom x) := by
  let _ := f.arrow.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := σ.cartesian u f
  rw [← he]
  calc
    _ = e ((x • (1 : V.test.carrier)) ⊗ₜ[U.test.carrier] 1) :=
      congrArg e ((congrArg ((1 : V.test.carrier) ⊗ₜ[U.test.carrier] ·)
        (Algebra.algebraMap_eq_smul_one x)).trans (TensorProduct.tmul_smul _ _ _))
    _ = _ := by
      rw [Algebra.smul_def, mul_one]
      exact e.commutes (f.arrow.φ.toRingHom x)

private def atOne (q : G →* D.units) (f : LocalCompletion.Arrow (cyclic a B) U V) :
    LiftArrow a q 1 U V :=
  ⟨⟨f.a, Subgroup.mem_top _, f.φ, f.coeff, f.point⟩, by
    simp only [map_one, OneMemClass.coe_one, inv_one, mul_one]
    exact f.allowed⟩

private theorem pull_one (σ : Lift T q) (f : LocalCompletion.Arrow (cyclic a B) U V) :
    σ.pull 1 (atOne q f) = T.pull f := σ.cyclicPull _ f rfl rfl

private theorem split_last {u v w : G} (hw : w = u * v) (f : LiftArrow a q w U V) :
    ∃ j : LiftArrow a q u U (shift (q v) V), f.arrow.a = j.arrow.a * (q v).val ∧
      f.arrow.φ = j.arrow.φ := by
  obtain ⟨j, hj, hφ⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) U).2 f.arrow (outgoing a q v V).arrow
  have hj' : j.a = f.arrow.a * (q v).val⁻¹ := by
    rw [hj]
    exact congrArg (f.arrow.a * ·) (congrArg Subtype.val (map_inv q v))
  refine ⟨⟨j, ?_⟩, (hj' ▸ (inv_mul_cancel_right f.arrow.a (q v).val).symm : f.arrow.a = j.a * _),
    hφ.symm⟩
  have hf := f.allowed
  rw [congrArg q hw, map_mul, Subgroup.coe_mul, mul_inv_rev, ← mul_assoc] at hf
  rw [hj']
  exact hf

private theorem pull_cancel (σ : Lift T q) (u : G) (V : X M B) (x : (T.alg V).obj) :
    σ.pull u (incoming a q u V) (σ.pull u⁻¹ (outgoing a q u V) x) = x := by
  obtain ⟨j, ha, hφ⟩ := (arrow_laws (Q := cyclic a B) V).1
  have h := lift_mul σ (inv_mul_cancel u).symm (outgoing a q u V) (incoming a q u V) (atOne q j)
    (ha.trans (by rw [← inv_mul_cancel (q u).val, ← Subgroup.coe_inv, ← map_inv]; rfl)) hφ
  rw [pull_one, T.descent.identity j ha hφ] at h
  exact RingHom.congr_fun h.symm x

end

section

variable {U V W : X M B} {T R : Cover M (cyclic a B)}
  (σ : Lift T q) (τ : Lift R q)

-- Transport a map along a label by composing with the opposite pure pullbacks.
private def conjugateApp (u : G) (h : T ⟶ R) (V : X M B) :
    (R.alg V).obj →ₐ[V.test.carrier] (T.alg V).obj where
  toRingHom := (σ.pull u (incoming a q u V)).comp
    ((h.app (shift (q u) V)).toRingHom.comp (τ.pull u⁻¹ (outgoing a q u V)))
  commutes' x := by
    exact (congrArg (σ.pull u (incoming a q u V))
      ((congrArg (h.app (shift (q u) V)) (lift_over τ (outgoing a q u V) x)).trans
        ((h.app (shift (q u) V)).commutes x))).trans (lift_over σ (incoming a q u V) x)

private theorem conjugateApp_pull (u : G) (h : T ⟶ R) (f : LiftArrow a q u U V)
    (x : (R.alg U).obj) :
    conjugateApp σ τ u h V (τ.pull u f x) = σ.pull u f (h.app U x) := by
  obtain ⟨j, hj, hφ⟩ := split_last (one_mul u).symm f
  have hj' : j.arrow.a ∈ (cyclic a B).scalars := by
    simpa only [map_one, OneMemClass.coe_one, inv_one, mul_one] using j.allowed
  let k : LocalCompletion.Arrow (cyclic a B) U (shift (q u) V) :=
    ⟨j.arrow.a, hj', j.arrow.φ, j.arrow.coeff, j.arrow.point⟩
  have ha : j.arrow.a = f.arrow.a * (q u⁻¹).val := by
    rw [map_inv, Subgroup.coe_inv, hj, mul_inv_cancel_right]
  have h₁ := lift_mul τ (mul_inv_cancel u).symm f (outgoing a q u V) j ha hφ.symm
  have h₂ := lift_mul σ (one_mul u).symm j (incoming a q u V) f hj hφ
  rw [τ.cyclicPull j k rfl rfl] at h₁
  rw [σ.cyclicPull j k rfl rfl] at h₂
  exact (congrArg (σ.pull u (incoming a q u V)) ((congrArg (h.app (shift (q u) V))
    (RingHom.congr_fun h₁.symm x)).trans (h.natural k x))).trans (RingHom.congr_fun h₂.symm _)

private theorem join_label {u v : G} (f : LiftArrow a q u U V) (k : LiftArrow a q v V W) :
    ∃ j : LiftArrow a q (u * v) U W, j.arrow.a = f.arrow.a * k.arrow.a ∧
      j.arrow.φ = f.arrow.φ ≫ k.arrow.φ := by
  obtain ⟨j, hj, hφ⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) U).2 f.arrow k.arrow
  refine ⟨⟨j, ?_⟩, hj, hφ⟩
  rw [hj, map_mul, Subgroup.coe_mul, mul_inv, mul_mul_mul_comm]
  exact (cyclic a B).scalars.mul_mem f.allowed k.allowed

private def conjugate (u : G) (h : T ⟶ R) : T ⟶ R where
  app := conjugateApp σ τ u h
  natural {U V} f x := by
    let i := incoming a q u U
    let k := atOne q f
    obtain ⟨j, hj, hφ⟩ := join_label i k
    let j' : LiftArrow a q u (shift (q u) U) V :=
      ⟨j.arrow, by simpa only [mul_one] using j.allowed⟩
    have h₁ := lift_mul τ (mul_one u).symm i k j' hj hφ
    have h₂ := lift_mul σ (mul_one u).symm i k j' hj hφ
    rw [τ.cyclicPull k f rfl rfl] at h₁
    rw [σ.cyclicPull k f rfl rfl] at h₂
    let y := τ.pull u⁻¹ (outgoing a q u U) x
    have hy : τ.pull u i y = x := pull_cancel τ u U x
    rw [← hy]
    exact (congrArg (conjugateApp σ τ u h V) (RingHom.congr_fun h₁.symm y)).trans
      ((conjugateApp_pull σ τ u h j' y).trans ((RingHom.congr_fun h₂ _).trans
        (congrArg (T.pull f) (conjugateApp_pull σ τ u h i y).symm)))

private theorem conjugate_pull (u : G) (h : T ⟶ R) (f : LiftArrow a q u U V)
    (x : (R.alg U).obj) :
    (conjugate σ τ u h).app V (τ.pull u f x) = σ.pull u f (h.app U x) :=
  conjugateApp_pull σ τ u h f x

private theorem conjugate_unique (u : G) (h h' : T ⟶ R)
    (he : ∀ {U V : X M B} (f : LiftArrow a q u U V) (x : (R.alg U).obj),
      h'.app V (τ.pull u f x) = σ.pull u f (h.app U x)) : conjugate σ τ u h = h' := by
  apply Cover.Hom.ext
  funext V
  apply AlgHom.ext
  intro x
  rw [← pull_cancel τ u V x]
  exact (conjugate_pull σ τ u h (incoming a q u V) _).trans (he _ _).symm

private theorem conjugate_mul (u v : G) (h : T ⟶ R) :
    conjugate σ τ (u * v) h = conjugate σ τ v (conjugate σ τ u h) := by
  apply conjugate_unique
  intro U V f x
  obtain ⟨j, hj, hφ⟩ := split_last (u := u) (v := v) rfl f
  rw [τ.mul u v j (incoming a q v V) f hj hφ, σ.mul u v j (incoming a q v V) f hj hφ,
    RingHom.comp_apply, RingHom.comp_apply, conjugate_pull, conjugate_pull]

private theorem conjugate_one (h : T ⟶ R) : conjugate σ τ 1 h = h := by
  apply conjugate_unique
  intro U V f x
  have hf : f.arrow.a ∈ (cyclic a B).scalars := by
    simpa only [map_one, OneMemClass.coe_one, inv_one, mul_one] using f.allowed
  let k : LocalCompletion.Arrow (cyclic a B) U V :=
    ⟨f.arrow.a, hf, f.arrow.φ, f.arrow.coeff, f.arrow.point⟩
  rw [τ.cyclicPull f k rfl rfl, σ.cyclicPull f k rfl rfl]
  exact h.natural k x

end

section
variable {T R : Cover M (cyclic a B)}

private theorem fixed_subgroup {P : Type} [CommGroup P] {q : P →* D.units}
    (σ : Lift T q) (τ : Lift R q) (h : T ⟶ R) [Finite (T ⟶ R)] :
    ∃ S : Subgroup P, S.FiniteIndex ∧ ∀ u : P, u ∈ S ↔
      ∀ {U V : X M B} (f : LiftArrow a q u U V) (x : (R.alg U).obj),
        h.app V (τ.pull u f x) = σ.pull u f (h.app U x) := by
  let : MulAction P (T ⟶ R) :=
    { smul := conjugate σ τ
      one_smul := conjugate_one σ τ
      mul_smul := fun u v h ↦ (congrArg (fun z ↦ conjugate σ τ z h) (mul_comm u v)).trans
        (conjugate_mul σ τ v u h) }
  let S := MulAction.stabilizer P h
  have : Finite (P ⧸ S) := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer P h)
  refine ⟨S, Subgroup.finiteIndex_of_finite_quotient, fun u ↦ ⟨?_, conjugate_unique σ τ u h h⟩⟩
  intro hu U V f x
  have he : conjugate σ τ u h = h := hu
  exact (congrArg (fun k : T ⟶ R ↦ k.app V (τ.pull u f x)) he.symm).trans
    (conjugate_pull σ τ u h f x)

end

section
open Topology Filter

-- Power maps contain a neighbourhood of 1 by the inverse function theorem.
private theorem pow_neighbourhood {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [CharZero K] {S : Set K} (hs : S ∈ 𝓝 (1 : K)) {n : ℕ} (hn : n ≠ 0) :
    (fun x : K ↦ x ^ n) '' S ∈ 𝓝 (1 : K) := by
  have h := (hasStrictDerivAt_pow n (1 : K)).map_nhds_eq (by
    rw [one_pow, mul_one]
    exact Nat.cast_ne_zero.mpr hn)
  rw [one_pow] at h
  exact h ▸ image_mem_map (m := fun x : K ↦ x ^ n) hs

private theorem unit_powers (D : Place g) (S : Set D.units) (hs : IsOpen S) (h1 : 1 ∈ S)
    {n : ℕ} (hn : n ≠ 0) : (fun x : D.units ↦ x ^ n) '' S ∈ 𝓝 (1 : D.units) := by
  let E := D.v.adicCompletion F
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.v.ne_bot
  have hnt : ∃ y : E, y ≠ 0 ∧ ‖y‖ ≠ 1 :=
    ⟨FinitePlace.embedding D.v (algebraMap (𝓞 F) F x),
      (map_ne_zero_iff _ (FinitePlace.embedding D.v (K := F)).injective).mpr
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr hx0),
      ((FinitePlace.norm_lt_one_iff_mem F D.v x).mpr hx).ne⟩
  let : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne hnt
  let i : D.units → E := fun u ↦ u.val.val
  have hi : IsOpenEmbedding i :=
    IsOpenUnits.isOpenEmbedding_unitsVal.comp D.density.2.2.1.isOpenEmbedding_subtypeVal
  have hiS : i '' S ∈ 𝓝 (1 : E) := (hi.isOpenMap _ hs).mem_nhds ⟨1, h1, rfl⟩
  filter_upwards [hi.continuous.continuousAt (x := 1) (pow_neighbourhood hiS hn)] with u hu
  obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hu
  exact ⟨v, hv, hi.injective he⟩

private theorem level_open (Δ : Level D) (S : Subgroup (unitGroup Δ)) [S.FiniteIndex] :
    IsOpen (S : Set (unitGroup Δ)) := by
  apply S.isOpen_of_mem_nhds (g := 1)
  have hs : Continuous (fun z : unitGroup Δ ↦ z.val.2) :=
    continuous_snd.comp continuous_subtypeVal
  have hf : Continuous (first Δ) := continuous_fst.comp continuous_subtypeVal
  have hp := unit_powers D _ (L_open Δ) (L Δ).one_mem S.index_ne_zero
  filter_upwards [hs.continuousAt (x := 1) ((isOpen_discrete {1}).mem_nhds rfl),
    hf.continuousAt (x := 1) hp] with z hz hz'
  obtain ⟨v, hv, he⟩ := hz'
  let w : unitGroup Δ := ⟨(v, 1), (unitGroup_kernel Δ _).mpr hv⟩
  have hw : w ^ S.index = z := Subtype.ext (Prod.ext he ((one_pow _).trans (Eq.symm hz)))
  exact hw ▸ S.pow_index_mem w

end

section

private theorem initial_lift_special (T : Cover M (cyclic a (special D))) :
    ∃ (U : OpenSubgroup D.units) (τ : Lift T U.toSubgroup.subtype), τ.ContinuousAction := by
  obtain ⟨t⟩ := towerParameter_nonempty D.w M
  obtain ⟨_, W, _, _, _, _, _, hinit, _⟩ := special_point (D := D) t
  let I : InitialTest M (special D) := ⟨W, hinit⟩
  obtain ⟨U, ⟨op⟩⟩ := I.localOperators_nonempty T
  let p {Y Z : X M (special D)} (u : U) (f : LiftArrow a U.toSubgroup.subtype u Y Z) :=
    op.operator u f.arrow.a f.allowed
  let τ : Lift T U.toSubgroup.subtype :=
    { pull := fun u f ↦ I.pull T f.arrow (p u f).toRingHom (op.operator_over u f.arrow.a f.allowed)
      cartesian := fun u f ↦ I.pull_cartesian T f.arrow _ _ (p u f).bijective
      mul := fun u v f h j ha hφ ↦ I.pull_comp T f.arrow h.arrow j.arrow hφ _ _ _ _ _ _
        (congrArg RingEquiv.toRingHom (op.operator_mul u v f.arrow.a h.arrow.a j.arrow.a
          f.allowed h.allowed j.allowed ha))
      cyclicPull := fun f h ha hφ ↦ I.pull_cyclic T h f.arrow hφ _ _
        (op.operator_cyclic f.arrow.a f.allowed ⟨h.a, h.allowed⟩ ha) }
  refine ⟨U, τ, fun V S f ha _ _ hbase y ↦ ?_⟩
  have hc (x : (T.alg I.test).obj) : letI := moduleTopology I.test.test.carrier (T.alg I.test).obj;
      Continuous (fun u : S ↦ p u.val (f u) x) := by
    let := moduleTopology I.test.test.carrier (T.alg I.test).obj
    exact ((op.continuous x).comp continuous_subtypeVal).congr fun u ↦
      congrArg (fun e : RingAut (T.alg I.test).obj ↦ e x)
        (op.operator_pure u.val (f u).arrow.a (f u).allowed (ha u)).symm
  exact I.pull_continuous T (fun u ↦ (f u).arrow) (fun u ↦ (p u.val (f u)).toRingHom)
    (fun u ↦ op.operator_over u.val (f u).arrow.a (f u).allowed) hbase hc y

end

section

open Filter Topology TauCeti TauCeti.ValuationSpectrum

-- One stable test above a point of the connected quotient detects equality of maps.
private theorem unit_comparison_cocycle (T : Cover M (cyclic a B))
    {t : TowerParameter D.w M} (Q : OrbitAtlas a t B) [ConnectedSpace Q.space]
    (U : OpenSubgroup D.units) (C : UnitComparison T U) :
    ∃ (V : OpenSubgroup D.units) (τ : Lift T V.toSubgroup.subtype), τ.ContinuousAction := by
  classical
  obtain ⟨A, x, _⟩ := Q.cover (Classical.choice (inferInstance : Nonempty Q.space))
  obtain ⟨O⟩ := unitOrbit_nonempty (D := D) A.chart
  let W := O.test
  let j : LocalCompletion.Arrow (cyclic a B) W A.chart :=
    ⟨(O.eval 1).a, (O.eval_scalar 1).symm ▸ (cyclic a B).scalars.one_mem,
      (O.eval 1).φ, (O.eval 1).coeff, (O.eval 1).point⟩
  have hdetect (h : T ⟶ T) (hh : h.app W = Cover.Hom.app (𝟙 T) W) : h = 𝟙 T := by
    have he := cartesian_detection h (𝟙 T) j hh
    apply agreementAt_atlas Q h (𝟙 T) (x := x)
    let P := (T.alg A.chart).obj ⧸ disagreementIdeal (h.app A.chart) (Cover.Hom.app (𝟙 T) A.chart)
    have : Subsingleton P := (disagreement_eq_zero_iff _ _).mpr he
    exact congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := A.chart.test.carrier) (M := P)) _
  let : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  have : NonarchimedeanGroup D.units := inferInstance
  have : ZeroDimensionalSpace D.units := inferInstance
  let : CompactSpace U := isCompact_iff_compactSpace.mp U.isClosed.isCompact
  let f (u : U) := O.act u.val
  have hallowed (u : U) : (f u).a * u.val.val⁻¹ ∈ (cyclic a B).scalars := by
    rw [show (f u).a = u.val.val from O.scalar u.val, mul_inv_cancel]
    exact (cyclic a B).scalars.one_mem
  let p (u : U) := comparisonPull (C.iso u) (f u) (hallowed u)
  have hp1 : p 1 = RingHom.id _ := by
    obtain ⟨k, hk, hk'⟩ := (arrow_laws (Q := cyclic a B) W).1
    exact (C.identity (f 1) k (hallowed 1) ((O.scalar 1).trans hk.symm)
      (O.one.trans hk'.symm)).trans (T.descent.identity k hk hk')
  let P := (T.alg W).obj
  have : Module.FinitePresentation W.test.carrier P := Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective W.test.carrier P := Module.Flat.projective_of_finitePresentation
  have hc : letI := moduleTopology W.test.carrier P; ∀ y, Continuous (fun u : U ↦ p u y) := by
    let := moduleTopology W.test.carrier P
    exact C.continuous id continuous_id f (fun u ↦ O.scalar u.val) hallowed
      (fun b ↦ (O.continuous b).comp continuous_subtypeVal)
  have he := affine_cocycle_near W.test P (fun u : U ↦ (f u).φ)
    (fun u v ↦ O.mul u.val v.val) (fun b ↦ (O.continuous b).comp continuous_subtypeVal)
    p hp1 (fun u b ↦ comparisonPull_over (C.iso u) (f u) (hallowed u) b) hc
  rw [nhds_prod_eq] at he
  obtain ⟨s₁, hs₁, s₂, hs₂, hprod⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨V, hVU, hV⟩ := smaller_open_subgroup (inter_mem hs₁ hs₂)
  let i := Subgroup.inclusion hVU
  have hdef (u v : V) : comparisonDiscrepancy (C.iso (i u)) (C.iso (i v))
      (C.iso (i u * i v)) = 𝟙 T := by
    apply hdetect
    apply AlgHom.ext
    intro y
    have hsurj : Function.Surjective (p (i u * i v)) := by
      apply comparisonPull_surjective (C.iso (i u * i v)) (f (i u * i v)) (hallowed (i u * i v))
      intro z
      let b := (i u * i v).val
      refine ⟨(O.act b⁻¹).φ.toRingHom z, ?_⟩
      have hm := O.mul b⁻¹ b
      rw [inv_mul_cancel, O.one] at hm
      exact congrArg (fun k : W.test ⟶ W.test ↦ k.toRingHom z) hm.symm
    obtain ⟨x, rfl⟩ := hsurj y
    have hspec := comparisonDiscrepancy_spec (C.iso (i u)) (C.iso (i v)) (C.iso (i u * i v))
      (f (i u)) (f (i v)) (f (i u * i v)) (hallowed (i u)) (hallowed (i v)) (hallowed (i u * i v))
      (by rw [show (f (i u * i v)).a = (i u * i v).val.val from O.scalar _,
        show (f (i u)).a = (i u).val.val from O.scalar _,
        show (f (i v)).a = (i v).val.val from O.scalar _]; rfl)
      (O.mul (i u).val (i v).val) x
    exact hspec.trans (@hprod (i u, i v) ⟨(hV u).1, (hV v).2⟩ x).symm
  let τ : Lift T V.toSubgroup.subtype :=
    { pull := fun u f ↦ comparisonPull (C.iso (i u)) f.arrow f.allowed
      cartesian := fun u f ↦ comparisonPull_cartesian (C.iso (i u)) f.arrow f.allowed
      mul := fun u v f h j ha hφ ↦ RingHom.ext fun x ↦
        (congrArg (fun k : T ⟶ T ↦ k.app _ (comparisonPull (C.iso (i u * i v)) j.arrow j.allowed x))
          (hdef u v).symm).trans
          (comparisonDiscrepancy_spec (C.iso (i u)) (C.iso (i v)) (C.iso (i u * i v))
            f.arrow h.arrow j.arrow f.allowed h.allowed j.allowed ha hφ x)
      cyclicPull := fun f h ha hφ ↦ C.identity f.arrow h f.allowed ha hφ }
  refine ⟨V, τ, fun Z S g ha _ _ hbase z ↦ ?_⟩
  let : CompactSpace V := isCompact_iff_compactSpace.mp V.isClosed.isCompact
  let : CompactSpace S := isCompact_iff_compactSpace.mp S.isClosed.isCompact
  let θ (s : S) : U := i s.val
  have hθ : Continuous θ := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  exact C.continuous θ hθ (fun s ↦ (g s).arrow) ha (fun s ↦ (g s).allowed) hbase z

end

/-- Paper: Complete (IV.1.8.3.2) (iv:unitformula), p. 399. On every
representative u of the second coordinate use τ(xu⁻¹)ρ(u). Pullbacks of
functions compose in reverse order. The equality applies to all factorizations. -/
@[expose] def UnitFormula (ρ : Lift T (inclusion D)) (σ : Lift T (first Δ))
    (U : OpenSubgroup D.units) (τ : Lift T U.toSubgroup.subtype) : Prop :=
  ∀ (z : unitGroup Δ) (u : gamma0 D), z.val.2 = modDelta Δ u →
    ∃ l : U.toSubgroup, l.val = z.val.1 * (inclusion D u)⁻¹ ∧ l.val ∈ L Δ ∧
      ∀ {X₁ X₂ X₃ : X M B} (f : LiftArrow a U.toSubgroup.subtype l X₁ X₂)
        (h : LiftArrow a (inclusion D) u X₂ X₃) (j : LiftArrow a (first Δ) z X₁ X₃),
        j.arrow.a = f.arrow.a * h.arrow.a → j.arrow.φ = f.arrow.φ ≫ h.arrow.φ →
        σ.pull z j = (ρ.pull u h).comp (τ.pull l f)

section

variable {T : Cover M (cyclic a B)} {U : OpenSubgroup D.units}
  (ρ : Lift T (inclusion D)) (τ : Lift T U.toSubgroup.subtype)

private def reindexLift {P : Type} [Group P] (σ : Lift T q) (v : P →* G)
    (r : P →* D.units) (hv : ∀ x, q (v x) = r x) : Lift T r where
  pull x f := σ.pull (v x) ⟨f.arrow, by rw [hv]; exact f.allowed⟩
  cartesian x f := σ.cartesian _ ⟨f.arrow, by rw [hv]; exact f.allowed⟩
  mul x y f h j ha hφ := lift_mul σ (map_mul v x y) _ _ _ ha hφ
  cyclicPull f h ha hφ := by
    let j : LiftArrow a q 1 _ _ :=
      ⟨f.arrow, by rw [← map_one v, hv]; exact f.allowed⟩
    exact (pull_congr σ (h := j) (map_one v) rfl rfl).trans (σ.cyclicPull j h ha hφ)

private def agrees (u : gamma0 D) : Prop :=
  ∃ l : U.toSubgroup, l.val = inclusion D u ∧
    ∀ {X₁ X₂ : X M B} (f : LiftArrow a U.toSubgroup.subtype l X₁ X₂)
      (h : LiftArrow a (inclusion D) u X₁ X₂),
      f.arrow = h.arrow → τ.pull l f = ρ.pull u h

-- The subgroup of agreement is the stabilizer of the identity map for the
-- two actions restricted to the inverse image of U.
private theorem comparison_level [Finite (T ⟶ T)] :
    ∃ N : Level D, L N ≤ U.toSubgroup ∧ ∀ u, u ∈ N.group ↔ agrees ρ τ u := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let P := U.toSubgroup.comap (inclusion D)
  let r := (inclusion D).comp P.subtype
  let v := r.codRestrict U.toSubgroup fun x ↦ x.property
  let α := reindexLift ρ P.subtype r fun _ ↦ rfl
  let β := reindexLift τ v r fun _ ↦ rfl
  obtain ⟨S, hS, hs⟩ := fixed_subgroup α β (𝟙 T)
  let N : Level D := ⟨S.map P.subtype, ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero S.index_ne_zero P.index_ne_zero⟩⟩
  refine ⟨N, ?_, fun u ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    apply closure_minimal _ U.isClosed ((mem_L N x).mp hx)
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
    exact y.property
  · rintro ⟨x, hx, rfl⟩
    refine ⟨v x, rfl, ?_⟩
    intro Y Z f h he
    apply RingHom.ext
    intro y
    exact ((hs x).mp hx ⟨f.arrow, f.allowed⟩ y).trans
      (RingHom.congr_fun (pull_congr ρ (f := ⟨f.arrow, f.allowed⟩) (h := h) rfl
        (congrArg LocalCompletion.Arrow.a he) (congrArg LocalCompletion.Arrow.φ he)) y)
  · rintro ⟨l, hl, he⟩
    let x : P := ⟨u, show inclusion D u ∈ U.toSubgroup from hl ▸ l.property⟩
    refine ⟨x, (hs x).mpr ?_, rfl⟩
    intro Y Z f y
    have hl' : l = v x := Subtype.ext hl
    rw [hl'] at he
    exact RingHom.congr_fun (he ⟨f.arrow, f.allowed⟩ ⟨f.arrow, f.allowed⟩ rfl) y

private def moveArrow (x : D.units) {Y Z : X M B} {u : G} (f : LiftArrow a q u Y Z) :
    LiftArrow a q u (shift x Y) (shift x Z) := by
  refine ⟨⟨f.arrow.a, f.arrow.allowed, f.arrow.φ, f.arrow.coeff, ?_⟩, f.allowed⟩
  let W := translate D f.arrow.a Z.toIntegralLocalTest
  have hc : f.arrow.φ.toRingHom.comp Y.toV = Z.toV := by
    rw [← Y.comm, ← RingHom.comp_assoc, f.arrow.coeff, Z.comm]
  let h : IntegralLocalTest.Hom Y.toIntegralLocalTest W := ⟨⟨f.arrow.φ, f.arrow.point⟩, hc⟩
  have he : translate D x.val W = translate D f.arrow.a (shift x Z).toIntegralLocalTest :=
    (translate_mul D _ _ _).symm.trans ((congrArg
      (fun b ↦ translate D b Z.toIntegralLocalTest) (mul_comm _ _)).trans (translate_mul D _ _ _))
  exact (translate_natural D x.val h).trans (eq_of_heq (pt_eq (D := D) he))

private def movedLift (σ : Lift T q) (x : D.units) :
    Lift ((unitPull a M B x).obj T) q where
  pull _ f := σ.pull _ (moveArrow x f)
  cartesian _ f := σ.cartesian _ (moveArrow x f)
  mul _ _ f h j := σ.mul _ _ (moveArrow x f) (moveArrow x h) (moveArrow x j)
  cyclicPull f h := σ.cyclicPull (moveArrow x f) (shiftArrow a x h)

private theorem pure_comm {P : Type} [CommGroup P] {p : P →* D.units} (σ : Lift T p)
    (u v : P) {Y Z : X M B} (f : LiftArrow a p v Y Z) :
    (σ.pull v f).comp (σ.pull u (incoming a p u Y)) =
      (σ.pull u (incoming a p u Z)).comp (σ.pull v (moveArrow (p u) f)) := by
  obtain ⟨j, hj, hφ⟩ := join_label (incoming a p u Y) f
  refine (σ.mul u v _ _ j hj hφ).symm.trans (lift_mul σ (mul_comm u v)
    (moveArrow (p u) f) (incoming a p u Z) j (hj.trans (mul_comm _ _)) hφ)

private def pureMap (u : gamma0 D) : T ⟶ (unitPull a M B (inclusion D u)).obj T where
  app V := { toRingHom := ρ.pull u (incoming a (inclusion D) u V)
             commutes' := lift_over ρ (incoming a (inclusion D) u V) }
  natural {Y Z} f x := by
    have e := pure_comm ρ u 1 (atOne (inclusion D) f)
    rw [pull_one ρ f, ρ.cyclicPull (moveArrow (inclusion D u) (atOne (inclusion D) f))
      (shiftArrow a (inclusion D u) f) rfl rfl] at e
    exact RingHom.congr_fun e.symm x

-- View the discrete pullback as a morphism into the translated cover.
-- Its stabilizer in U is open and closed and contains the comparison subgroup.
private theorem commute_closure (N : Level D) (he : ∀ u, u ∈ N.group ↔ agrees ρ τ u)
    (hB : ∀ R : Cover M (cyclic a B), Finite (T ⟶ R))
    (u : gamma0 D) (l : U.toSubgroup) (hl : l.val ∈ L N)
    {Y Z : X M B} (f : LiftArrow a U.toSubgroup.subtype l Y Z) :
    (τ.pull l f).comp (ρ.pull u (incoming a (inclusion D) u Y)) =
      (ρ.pull u (incoming a (inclusion D) u Z)).comp (τ.pull l (moveArrow (inclusion D u) f)) := by
  have := hB ((unitPull a M B (inclusion D u)).obj T)
  obtain ⟨S, hS, hs⟩ := fixed_subgroup τ (movedLift τ (inclusion D u)) (pureMap ρ u)
  have ho : IsOpen (S.map U.toSubgroup.subtype : Set D.units) := by
    apply (S.map U.toSubgroup.subtype).isOpen_of_mem_nhds (g := 1)
    refine Filter.mem_of_superset (unit_powers D U U.isOpen U.one_mem S.index_ne_zero) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, S.pow_index_mem ⟨x, hx⟩, rfl⟩
  have hsub : inclusion D '' (N.group : Set (gamma0 D)) ⊆
      (S.map U.toSubgroup.subtype : Set D.units) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k, hk, h⟩ := (he v).mp hv
    refine ⟨k, (hs k).mpr ?_, hk⟩
    intro A C g x
    let j : LiftArrow a (inclusion D) v A C := ⟨g.arrow, by rw [← hk]; exact g.allowed⟩
    have eq := pure_comm ρ u v j
    rw [← h g j rfl, ← h (moveArrow (inclusion D u) g) _ rfl] at eq
    exact RingHom.congr_fun eq.symm x
  obtain ⟨k, hk, hkl⟩ := closure_minimal hsub ((S.map _).isClosed_of_isOpen ho) ((mem_L N _).mp hl)
  have hmem : l ∈ S := (show k = l from Subtype.ext hkl) ▸ hk
  exact RingHom.ext fun x ↦ ((hs l).mp hmem f x).symm

end

section

variable {T : Cover M (cyclic a B)} {U : OpenSubgroup D.units} {N : Level D}
  (ρ : Lift T (inclusion D)) (τ : Lift T U.toSubgroup.subtype)
  {Y Z W : X M B} {z w : unitGroup N}

private structure Rep (U : OpenSubgroup D.units) (z : unitGroup N) where
  u : gamma0 D
  l : U.toSubgroup
  snd : z.val.2 = modDelta N u
  mem : l.val ∈ L N
  fst : first N z = l.val * inclusion D u

private theorem Rep.exists_of (hU : L N ≤ U.toSubgroup) (z : unitGroup N) (u : gamma0 D)
    (hu : z.val.2 = modDelta N u) : ∃ r : Rep U z, r.u = u := by
  let p := QuotientGroup.mk' (L N)
  have hq : p z.val.1 = p (inclusion D u) :=
    ((mem_unitGroup N z.val).mp z.property).trans ((congrArg (changeLevel N) hu).trans
      (changeLevel_apply N u))
  have hl : z.val.1 * (inclusion D u)⁻¹ ∈ L N := by
    apply (QuotientGroup.eq_one_iff _).mp
    show p (z.val.1 * (inclusion D u)⁻¹) = 1
    rw [map_mul, map_inv, hq, mul_inv_cancel]
  exact ⟨⟨u, ⟨_, hU hl⟩, hu, hl, (inv_mul_cancel_right z.val.1 _).symm⟩, rfl⟩

private def chooseRep (hU : L N ≤ U.toSubgroup) (z : unitGroup N) : Rep U z :=
  let h : ∃ u, modDelta N u = z.val.2 := QuotientGroup.mk_surjective _
  (Rep.exists_of hU z h.choose h.choose_spec.symm).choose

private def Rep.prod (r : Rep U z) (s : Rep U w) : Rep U (z * w) where
  u := r.u * s.u
  l := r.l * s.l
  snd := (congrArg₂ (· * ·) r.snd s.snd).trans (map_mul _ _ _).symm
  mem := (L N).mul_mem r.mem s.mem
  fst := by rw [map_mul, r.fst, s.fst, map_mul, Subgroup.coe_mul, mul_mul_mul_comm]

private theorem Rep.factor (r : Rep U z) (f : LiftArrow a (first N) z Y Z) :
    ∃ j : LiftArrow a U.toSubgroup.subtype r.l Y (shift (inclusion D r.u) Z),
      f.arrow.a = j.arrow.a * (inclusion D r.u).val ∧ f.arrow.φ = j.arrow.φ := by
  obtain ⟨j, hj, hφ⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) Y).2 f.arrow
    (outgoing a (inclusion D) r.u Z).arrow
  have hj' : j.a = f.arrow.a * (inclusion D r.u).val⁻¹ := by
    rw [hj]
    exact congrArg (f.arrow.a * ·) (congrArg Subtype.val (map_inv (inclusion D) r.u))
  refine ⟨⟨j, ?_⟩, ?_, hφ.symm⟩
  · have hf := f.allowed
    rw [r.fst, Subgroup.coe_mul, mul_inv_rev, ← mul_assoc, ← hj'] at hf
    exact hf
  · rw [hj', inv_mul_cancel_right]

-- Factor the arrow through the translate of its target. The first pullback
-- absorbs the entire cyclic component, leaving a pure discrete pullback.
private def mixed (r : Rep U z) (j : LiftArrow a (first N) z Y Z) :
    (T.alg Y).obj →+* (T.alg Z).obj :=
  (ρ.pull r.u (incoming a (inclusion D) r.u Z)).comp (τ.pull r.l (r.factor j).choose)

private theorem mixed_spec (r : Rep U z)
    (f : LiftArrow a U.toSubgroup.subtype r.l Y W) (h : LiftArrow a (inclusion D) r.u W Z)
    (j : LiftArrow a (first N) z Y Z) (ha : j.arrow.a = f.arrow.a * h.arrow.a)
    (hφ : j.arrow.φ = f.arrow.φ ≫ h.arrow.φ) :
    mixed ρ τ r j = (ρ.pull r.u h).comp (τ.pull r.l f) := by
  obtain ⟨b, hb, hψ⟩ := split_last (one_mul r.u).symm h
  have hh : b.arrow.a ∈ (cyclic a B).scalars := by
    simpa only [map_one, OneMemClass.coe_one, inv_one, mul_one] using b.allowed
  let k : LocalCompletion.Arrow (cyclic a B) W (shift (inclusion D r.u) Z) :=
    ⟨b.arrow.a, hh, b.arrow.φ, b.arrow.coeff, b.arrow.point⟩
  let p := (r.factor j).choose
  have hp : p.arrow.a = f.arrow.a * b.arrow.a := by
    apply mul_right_cancel (b := (inclusion D r.u).val)
    rw [← (r.factor j).choose_spec.1, ha, hb, mul_assoc]
  have hp' := lift_mul τ (mul_one r.l).symm f (atOne U.toSubgroup.subtype k) p hp
    ((r.factor j).choose_spec.2.symm.trans (hφ.trans (congrArg (f.arrow.φ ≫ ·) hψ)))
  have hb' := lift_mul ρ (one_mul r.u).symm b (incoming a (inclusion D) r.u Z) h hb hψ
  rw [pull_one τ k] at hp'
  rw [ρ.cyclicPull b k rfl rfl] at hb'
  exact (congrArg (ρ.pull r.u (incoming a (inclusion D) r.u Z)).comp hp').trans
    (congrArg (fun t ↦ RingHom.comp t (τ.pull r.l f)) hb'.symm)

private theorem mixed_indep (he : ∀ u, u ∈ N.group ↔ agrees ρ τ u)
    (r s : Rep U z) (j : LiftArrow a (first N) z Y Z) :
    mixed ρ τ r j = mixed ρ τ s j := by
  let d := r.u⁻¹ * s.u
  have hd : d ∈ N.group := (modDelta_eq N _ _).mp (r.snd.symm.trans s.snd)
  obtain ⟨k, hk, heq⟩ := (he d).mp hd
  have hd' : s.u = d * r.u := (mul_comm d r.u |>.trans (mul_inv_cancel_left _ _)).symm
  have hl : r.l = s.l * k := by
    apply Subtype.ext
    apply mul_right_cancel (b := inclusion D r.u)
    rw [← r.fst, s.fst, hd', map_mul, Subgroup.coe_mul, hk, mul_assoc]
  obtain ⟨b, hb, hφ⟩ := split_last hd' (incoming a (inclusion D) s.u Z)
  let b' : LiftArrow a U.toSubgroup.subtype k _ _ :=
    ⟨b.arrow, by rw [Subgroup.subtype_apply, hk]; exact b.allowed⟩
  let p := (s.factor j).choose
  obtain ⟨f, hf, hψ⟩ := join_label p b'
  let f' : LiftArrow a U.toSubgroup.subtype r.l Y (shift (inclusion D r.u) Z) :=
    ⟨f.arrow, by rw [hl]; exact f.allowed⟩
  have h₁ := lift_mul τ hl p b' f' hf hψ
  have h₂ := lift_mul ρ hd' b (incoming a (inclusion D) r.u Z)
    (incoming a (inclusion D) s.u Z) hb hφ
  have ha : j.arrow.a = f'.arrow.a * (inclusion D r.u).val :=
    (s.factor j).choose_spec.1.trans ((congrArg (p.arrow.a * ·) hb).trans
      ((mul_assoc _ _ _).symm.trans (congrArg (· * (inclusion D r.u).val) hf.symm)))
  have hφ' : j.arrow.φ = f'.arrow.φ :=
    (s.factor j).choose_spec.2.trans ((congrArg (p.arrow.φ ≫ ·) hφ).trans hψ.symm)
  rw [mixed_spec ρ τ r f' (incoming a (inclusion D) r.u Z) j ha hφ', h₁, heq b' b rfl]
  exact congrArg (fun t ↦ RingHom.comp t (τ.pull s.l p)) h₂.symm

end

section

variable {T : Cover M (cyclic a B)} {U : OpenSubgroup D.units} {N : Level D}
  (ρ : Lift T (inclusion D)) (τ : Lift T U.toSubgroup.subtype)
  {Y Z W : X M B} {z w : unitGroup N}

private theorem mixed_mul (he : ∀ u, u ∈ N.group ↔ agrees ρ τ u)
    (hB : ∀ R : Cover M (cyclic a B), Finite (T ⟶ R))
    (r : Rep U z) (s : Rep U w) (f : LiftArrow a (first N) z Y W)
    (h : LiftArrow a (first N) w W Z) (j : LiftArrow a (first N) (z * w) Y Z)
    (ha : j.arrow.a = f.arrow.a * h.arrow.a) (hφ : j.arrow.φ = f.arrow.φ ≫ h.arrow.φ) :
    mixed ρ τ (r.prod s) j = (mixed ρ τ s h).comp (mixed ρ τ r f) := by
  let p := (r.factor f).choose
  let b := (s.factor h).choose
  let c := moveArrow (inclusion D r.u) b
  let i := incoming a (inclusion D) r.u (shift (inclusion D s.u) Z)
  let k := incoming a (inclusion D) s.u Z
  obtain ⟨d, hd, hd'⟩ := join_label p c
  obtain ⟨m, hm, hm'⟩ := join_label i k
  have hj : j.arrow.a = d.arrow.a * m.arrow.a := by
    rw [ha, (r.factor f).choose_spec.1, (s.factor h).choose_spec.1, hd, hm, mul_mul_mul_comm]
    rfl
  have hj' : j.arrow.φ = d.arrow.φ ≫ m.arrow.φ := by
    rw [hφ, (r.factor f).choose_spec.2, (s.factor h).choose_spec.2, hd', hm']
    rfl
  rw [mixed_spec ρ τ (r.prod s) d m j hj hj']
  have hc := commute_closure ρ τ N he hB r.u s.l s.mem b
  exact RingHom.ext fun x ↦
    (congrArg (ρ.pull (r.u * s.u) m) (RingHom.congr_fun (τ.mul _ _ p c d hd hd') x)).trans
      ((RingHom.congr_fun (ρ.mul _ _ i k m hm hm') _).trans
        (congrArg (ρ.pull s.u k) (RingHom.congr_fun hc.symm (τ.pull r.l p x))))

private def incomingEquiv (u : gamma0 D) (V : X M B) :
    (((unitPull a M B (inclusion D u)).obj T).alg V).obj ≃ₐ[V.test.carrier] (T.alg V).obj := by
  let i := incoming a (inclusion D) u V
  let o := outgoing a (inclusion D) u V
  refine { toFun := ρ.pull u i
           invFun := ρ.pull u⁻¹ o
           left_inv := ?_
           right_inv := pull_cancel ρ u V
           map_mul' := map_mul (ρ.pull u i)
           map_add' := map_add (ρ.pull u i)
           map_smul' := map_smul ((pureMap ρ u).app V) }
  obtain ⟨j, ha, hφ⟩ := (arrow_laws (Q := cyclic a B) (shift (inclusion D u) V)).1
  have h := lift_mul ρ (mul_inv_cancel u).symm i o (atOne _ j)
    (ha.trans (by rw [← mul_inv_cancel (inclusion D u).val, ← Subgroup.coe_inv, ← map_inv]; rfl)) hφ
  exact fun x ↦ RingHom.congr_fun (h.symm.trans
    ((pull_one ρ j).trans (T.descent.identity j ha hφ))) x

open scoped TensorProduct

private def cartesianOver {A C : Type} [CommRing A] [CommRing C]
    (R : CommAlgCat.FiniteEtale.{0} A) (S : CommAlgCat.FiniteEtale.{0} C)
    (φ : A →+* C) (ψ : R.obj →+* S.obj) : Prop :=
  letI := φ.toAlgebra
  ∃ e : (C ⊗[A] R.obj) ≃ₐ[C] S.obj, ∀ x, e (1 ⊗ₜ[A] x) = ψ x

private theorem cartesianOver_post {A C : Type} [CommRing A] [CommRing C]
    {R : CommAlgCat.FiniteEtale.{0} A} {S S' : CommAlgCat.FiniteEtale.{0} C}
    {φ : A →+* C} {ψ : R.obj →+* S.obj} (e : S.obj ≃ₐ[C] S'.obj)
    (h : cartesianOver R S φ ψ) : cartesianOver R S' φ (e.toRingHom.comp ψ) := by
  let _ := φ.toAlgebra
  obtain ⟨b, hb⟩ := h
  exact ⟨b.trans e, fun x ↦ congrArg e (hb x)⟩

private theorem mixed_cartesian (r : Rep U z) (j : LiftArrow a (first N) z Y Z) :
    Cartesian (R := T.alg Y) (S := T.alg Z) j.arrow (mixed ρ τ r j) := by
  let p := (r.factor j).choose
  have hφ : j.arrow.φ = p.arrow.φ := (r.factor j).choose_spec.2
  suffices cartesianOver (T.alg Y) (T.alg Z) j.arrow.φ.toRingHom (mixed ρ τ r j) from this
  rw [hφ]
  exact cartesianOver_post (R := T.alg Y) (S := ((unitPull a M B (inclusion D r.u)).obj T).alg Z)
    (S' := T.alg Z) (φ := p.arrow.φ.toRingHom) (ψ := τ.pull r.l p)
    (incomingEquiv ρ r.u Z) (τ.cartesian r.l p)

private theorem mixed_discrete (he : ∀ u, u ∈ N.group ↔ agrees ρ τ u)
    (r : Rep U z) (u : gamma0 D) (hz : z = unitDiagonal N u)
    (j : LiftArrow a (first N) z Y Z) (f : LiftArrow a (inclusion D) u Y Z)
    (hf : f.arrow = j.arrow) : mixed ρ τ r j = ρ.pull u f := by
  subst z
  let s : Rep U (unitDiagonal N u) := ⟨u, 1, rfl, (L N).one_mem, (one_mul _).symm⟩
  obtain ⟨i, hi, hi'⟩ := (arrow_laws (Q := cyclic a B) Y).1
  have hh := mixed_spec ρ τ s (atOne U.toSubgroup.subtype i) f j
    ((congrArg LocalCompletion.Arrow.a hf.symm).trans
      (by rw [show (atOne U.toSubgroup.subtype i).arrow.a = 1 from hi, one_mul]))
    ((congrArg LocalCompletion.Arrow.φ hf.symm).trans
      (by rw [show (atOne U.toSubgroup.subtype i).arrow.φ = 𝟙 Y.test from hi', Category.id_comp]))
  refine (mixed_indep ρ τ he r s j).trans (hh.trans ?_)
  have h : τ.pull s.l (atOne U.toSubgroup.subtype i) = RingHom.id _ :=
    (pull_one τ i).trans (T.descent.identity i hi hi')
  rw [h]
  rfl

private def combined (hU : L N ≤ U.toSubgroup) (he : ∀ u, u ∈ N.group ↔ agrees ρ τ u)
    (hB : ∀ R : Cover M (cyclic a B), Finite (T ⟶ R)) : Lift T (first N) where
  pull z := mixed ρ τ (chooseRep hU z)
  cartesian z := mixed_cartesian ρ τ (chooseRep hU z)
  mul z w f h j ha hφ := (mixed_indep ρ τ he _ ((chooseRep hU z).prod (chooseRep hU w)) j).trans
    (mixed_mul ρ τ he hB _ _ f h j ha hφ)
  cyclicPull f h ha hφ :=
    (mixed_discrete ρ τ he _ 1 (map_one (unitDiagonal N)).symm f (atOne (inclusion D) h)
      (arrow_eq ha.symm hφ.symm)).trans (pull_one ρ h)

end

section

open Topology

variable {T : Cover M (cyclic a B)} {U : OpenSubgroup D.units} {N : Level D}
  (ρ : Lift T (inclusion D)) (τ : Lift T U.toSubgroup.subtype)

private def slice (N : Level D) : L N →* unitGroup N :=
  ((L N).subtype.prod (1 : L N →* J N)).codRestrict _ fun x ↦
    (unitGroup_kernel N x.val).mpr x.prop

private theorem slice_open (N : Level D) : IsOpenEmbedding (slice N) := by
  let f := slice N
  have hf : Continuous f := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
  have he : IsEmbedding f := by
    apply IsEmbedding.of_comp (g := fun z : unitGroup N ↦ z.val.1) hf
      (continuous_fst.comp continuous_subtypeVal)
    exact IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  have hr : Set.range f =
      (Subtype.val : unitGroup N → D.units × J N) ⁻¹'
        ((L N : Set D.units) ×ˢ {(1 : J N)}) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.prop, rfl⟩
    · rintro ⟨hx, hz⟩
      exact ⟨⟨z.val.1, hx⟩, Subtype.ext (Prod.ext rfl (Eq.symm hz))⟩
  rw [hr]
  exact ((L_open N).prod (isOpen_discrete _)).preimage continuous_subtypeVal

private theorem mixed_slice (he : ∀ u, u ∈ N.group ↔ agrees ρ τ u)
    (hU : L N ≤ U.toSubgroup) (x : L N) {Y Z : X M B}
    (j : LiftArrow a (first N) (slice N x) Y Z)
    (f : LiftArrow a U.toSubgroup.subtype (Subgroup.inclusion hU x) Y Z)
    (hf : j.arrow = f.arrow) :
    mixed ρ τ (chooseRep hU _) j = τ.pull _ f := by
  let s : Rep U (slice N x) :=
    ⟨1, Subgroup.inclusion hU x, (map_one _).symm, x.property,
      (mul_one x.val).symm.trans (congrArg (x.val * ·) (map_one _).symm)⟩
  obtain ⟨i, hi, hi'⟩ := (arrow_laws (Q := cyclic a B) Z).1
  let b := atOne (inclusion D) i
  have hh := mixed_spec ρ τ s f b j
    ((congrArg LocalCompletion.Arrow.a hf).trans
      (by rw [show b.arrow.a = 1 from hi, mul_one]))
    ((congrArg LocalCompletion.Arrow.φ hf).trans
      (by rw [show b.arrow.φ = 𝟙 Z.test from hi', Category.comp_id]))
  refine (mixed_indep ρ τ he _ s j).trans (hh.trans ?_)
  have h : ρ.pull s.u b = RingHom.id _ :=
    (pull_one ρ i).trans (T.descent.identity i hi hi')
  rw [h]
  rfl

-- Continuity on an open subgroup gives continuity on each left coset by the cocycle law.
private theorem continuous_of_open_orbits {G K V : Type} [Group G] [Group K]
    [TopologicalSpace G] [TopologicalSpace K] [TopologicalSpace V] [SeparatelyContinuousMul G]
    (j : K →* G) (hj : IsOpenEmbedding j) (act : G → V → V)
    (hm : ∀ x k y, act (x * j k) y = act (j k) (act x y))
    (hc : ∀ y, Continuous (fun k ↦ act (j k) y)) (y : V) :
    Continuous (fun x ↦ act x y) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hEmb := (Homeomorph.mulLeft x).isOpenEmbedding.comp hj
  have h := (hc (act x y)).continuousAt (x := (1 : K))
  have hp : ContinuousAt ((fun u ↦ act u y) ∘ (Homeomorph.mulLeft x ∘ j)) (1 : K) := by
    convert h using 1
    exact funext fun k ↦ hm x k y
  simpa only [Function.comp_apply, Homeomorph.coe_mulLeft, map_one, mul_one] using
    hEmb.continuousAt_iff.mp hp

-- Continuity transfers across a common open subgroup, using the action law on each coset.
private theorem continuous_via_open {P₀ K J₀ : Type} [Group P₀] [Group K] [Group J₀]
    [TopologicalSpace P₀] [TopologicalSpace K] [TopologicalSpace J₀] [IsTopologicalGroup P₀]
    {q : J₀ →* D.units} (τ : Lift T q) (hc : τ.ContinuousAction)
    (ι : K →* P₀) (v : K →* J₀) (hι : IsOpenEmbedding ι) (hv : IsOpenEmbedding v)
    {r : P₀ →* D.units} (σ : Lift T r) (he : ∀ k, r (ι k) = q (v k))
    (hsame : ∀ k {Y Z : X M B} (f : LiftArrow a r (ι k) Y Z) (g : LiftArrow a q (v k) Y Z),
      f.arrow = g.arrow → σ.pull _ f = τ.pull _ g) : σ.ContinuousAction := by
  intro V S f ha hf hmul hbase y
  let _ := moduleTopology V.test.carrier (T.alg V).obj
  let S' := S.comap ι hι.continuous
  let j : S' →* S := (ι.comp S'.toSubgroup.subtype).codRestrict _ fun x ↦ x.prop
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j S.isOpen.isOpenEmbedding_subtypeVal
      (hι.comp S'.isOpen.isOpenEmbedding_subtypeVal)
  let w := v.comp S'.toSubgroup.subtype
  have hw : IsOpenEmbedding w := hv.comp S'.isOpen.isOpenEmbedding_subtypeVal
  let P : OpenSubgroup J₀ := ⟨w.range, hw.isOpen_range⟩
  let b : S' ≃* P := MonoidHom.ofInjective hw.injective
  have hb : Continuous b.symm := by
    apply hw.isEmbedding.continuous_iff.mpr
    exact continuous_subtypeVal.congr fun p ↦ (MonoidHom.apply_ofInjective_symm hw.injective p).symm
  have hq (p : P) : w (b.symm p) = p.val := MonoidHom.apply_ofInjective_symm hw.injective p
  let f' (p : P) : LiftArrow a q p.val V V :=
    ⟨(f (j (b.symm p))).arrow, by
      rw [← hq p, show q (w (b.symm p)) = r (j (b.symm p)).val from (he _).symm]
      exact (f _).allowed⟩
  have hs (t : (T.alg V).obj) : Continuous (fun k : S' ↦ σ.pull (j k).val (f (j k)) t) := by
    have ht := hc V P f'
      (fun p ↦ (ha (j (b.symm p))).trans (congrArg Subtype.val ((he _).trans (congrArg q (hq p)))))
      (by
        have h₁ : j (b.symm (1 : P)) = 1 := (congrArg j (map_one b.symm)).trans (map_one j)
        exact (congrArg (fun k ↦ (f k).arrow.φ) h₁).trans hf)
      (fun p r ↦ by
        have hₘ : j (b.symm (p * r)) = j (b.symm p) * j (b.symm r) :=
          (congrArg j (map_mul b.symm p r)).trans (map_mul j _ _)
        exact (congrArg (fun k ↦ (f k).arrow.φ) hₘ).trans (hmul _ _))
      (fun c ↦ (hbase c).comp (hj.continuous.comp hb)) t
    have hbc : Continuous b := hw.continuous.subtype_mk _
    refine (ht.comp hbc).congr fun k ↦ ?_
    have hk : (f (j k)).arrow = (f' (b k)).arrow :=
      congrArg (fun s ↦ (f (j s)).arrow) (b.symm_apply_apply k).symm
    exact RingHom.congr_fun (hsame k.val (f (j k)) (f' (b k)) hk).symm t
  refine continuous_of_open_orbits j hj (fun u t ↦ σ.pull u.val (f u) t)
    (fun x k t ↦ ?_) hs y
  have hScalar : (f (x * j k)).arrow.a = (f x).arrow.a * (f (j k)).arrow.a := by
    rw [ha, ha, ha]
    exact congrArg Subtype.val (map_mul r x.val (j k).val)
  exact RingHom.congr_fun (σ.mul x.val (j k).val (f x) (f (j k))
    (f (x * j k)) hScalar (hmul x (j k))) t

private theorem combined_continuous (hU : L N ≤ U.toSubgroup)
    (he : ∀ u, u ∈ N.group ↔ agrees ρ τ u)
    (hB : ∀ R : Cover M (cyclic a B), Finite (T ⟶ R)) (hc : τ.ContinuousAction) :
    (combined ρ τ hU he hB).ContinuousAction := by
  have hv : IsOpenEmbedding (Subgroup.inclusion hU) :=
    IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
      (L_open N).isOpenEmbedding_subtypeVal
  exact continuous_via_open τ hc (slice N) (Subgroup.inclusion hU) (slice_open N) hv
    _ (fun _ ↦ rfl) (mixed_slice ρ τ he hU)

end

section

open Topology Filter

private theorem centralize_lift [Finite (T ⟶ T)]
    (U : OpenSubgroup D.units) (τ : Lift T U.toSubgroup.subtype) (hc : τ.ContinuousAction) :
    ∃ (V : OpenSubgroup D.units) (σ : Lift T V.toSubgroup.subtype),
      σ.ContinuousAction ∧ ∀ h : Aut T, Intertwines σ σ h.asIso.hom := by
  classical
  choose S hS hfix using fun h : T ⟶ T ↦ fixed_subgroup τ τ h
  let P : Subgroup U := ⨅ h : T ⟶ T, S h
  have : P.FiniteIndex := Subgroup.finiteIndex_iInf hS
  let V₀ := P.map U.toSubgroup.subtype
  have hp := unit_powers D (U : Set D.units) U.isOpen U.one_mem P.index_ne_zero
  have hv : IsOpen (V₀ : Set D.units) := by
    apply V₀.isOpen_of_mem_nhds (g := 1)
    apply Filter.mem_of_superset hp
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(⟨u, hu⟩ : U) ^ P.index, P.pow_index_mem _, rfl⟩
  let V : OpenSubgroup D.units := ⟨V₀, hv⟩
  have hVU : V.toSubgroup ≤ U.toSubgroup := by
    rintro _ ⟨u, _, rfl⟩
    exact u.prop
  let i := Subgroup.inclusion hVU
  let σ := reindexLift τ i V.toSubgroup.subtype fun _ ↦ rfl
  have hi : IsOpenEmbedding i := IsOpenEmbedding.of_comp i
    U.isOpen.isOpenEmbedding_subtypeVal V.isOpen.isOpenEmbedding_subtypeVal
  refine ⟨V, σ, ?_, ?_⟩
  · exact continuous_via_open τ hc (MonoidHom.id V) i IsOpenEmbedding.id hi σ
      (fun _ ↦ rfl) (by
        intro k Y Z f g he
        exact pull_congr τ rfl (congrArg LocalCompletion.Arrow.a he)
          (congrArg LocalCompletion.Arrow.φ he))
  · intro h X Y u f x
    have hu : i u ∈ P := by
      obtain ⟨v, hv, he⟩ := u.prop
      exact (Subtype.ext he : v = i u) ▸ hv
    have hu' : i u ∈ S h.asIso.hom := (Subgroup.mem_iInf.mp hu) _
    exact (hfix _ _).mp hu' ⟨f.arrow, f.allowed⟩ x

end

section

/-- The special-fibre case, with its prescribed cyclic lift and deck transformations. -/
private theorem open_lift_special (T : Cover M (cyclic a (special D))) :
    ∃ (U : OpenSubgroup D.units) (τ : Lift T U.toSubgroup.subtype),
      τ.ContinuousAction ∧ ∀ h : Aut T, Intertwines τ τ h.asIso.hom := by
  have := hom_finite_special T T
  obtain ⟨U, τ, hc⟩ := initial_lift_special T
  exact centralize_lift U τ hc

end

/-- Paper: Complete proof of Lemma IV.1.8.3.1, p. 399. Even before
specifying a discrete action one can lift an open subgroup continuously
and arrange that this lift centralizes the deck transformations. -/
theorem open_lift (T : Cover M (cyclic a B))
    (hB : B = generic D ∨ (∃ A : ClosureData D, B = geometric A) ∨ B = special D) :
    ∃ (U : OpenSubgroup D.units) (τ : Lift T U.toSubgroup.subtype),
      τ.ContinuousAction ∧ ∀ h : Aut T, Intertwines τ τ h.asIso.hom := by
  by_cases h : B = special D
  · subst B
    exact open_lift_special T
  · have hg : B = generic D ∨ ∃ A : ClosureData D, B = geometric A :=
      hB.elim Or.inl (fun hr ↦ Or.inr (hr.resolve_right h))
    have := hom_finite_generic T T hg
    obtain ⟨t⟩ := towerParameter_nonempty D.w M
    obtain ⟨Q⟩ := orbitAtlas_nonempty a t hg
    have := orbit_connected a t Q hg
    have := orbit_compact a t Q hg
    have := orbit_separated a t Q hg
    let : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
    obtain ⟨U, hC⟩ := product_comparison_generic T hg Q (productComparisonAt_nonempty T)
    let : CompactSpace U := isCompact_iff_compactSpace.mp U.isClosed.isCompact
    obtain ⟨C⟩ := hC
    obtain ⟨P⟩ := naturalProduct_to_comparison C
    obtain ⟨V, τ, hc⟩ := unit_comparison_cocycle T Q U P
    exact centralize_lift V τ hc

/-- Paper: Complete proof of Lemma IV.1.8.3.1, p. 399. The comparison
action can centralize every deck transformation. The subgroup is exactly
the locus of agreement over U, and its closure is contained in U. -/
theorem unitformula (ρ : Lift T (inclusion D))
    (hB : B = generic D ∨ (∃ A : ClosureData D, B = geometric A) ∨ B = special D) :
    ∃ (U : OpenSubgroup D.units) (τ : Lift T U.toSubgroup.subtype)
      (N : Level D) (σ : Lift T (first N)),
      τ.ContinuousAction ∧ (∀ h : Aut T, Intertwines τ τ h.asIso.hom) ∧
      L N ≤ U.toSubgroup ∧
      (∀ u : gamma0 D, u ∈ N.group ↔ ∃ l : U.toSubgroup, l.val = inclusion D u ∧
        ∀ {X₁ X₂ : X M B} (f : LiftArrow a U.toSubgroup.subtype l X₁ X₂)
          (h : LiftArrow a (inclusion D) u X₁ X₂),
          f.arrow = h.arrow → τ.pull l f = ρ.pull u h) ∧
      σ.ContinuousAction ∧ ExtendsAction ρ σ ∧ UnitFormula ρ σ U τ := by
  obtain ⟨U, τ, hc, hcent⟩ := open_lift T hB
  have hf (R : Cover M (cyclic a B)) := hom_finite T R hB
  have := hf T
  obtain ⟨N, hU, he⟩ := comparison_level ρ τ
  refine ⟨U, τ, N, combined ρ τ hU he hf, hc, hcent, hU, he,
    combined_continuous ρ τ hU he hf hc, ?_, ?_⟩
  · intro Y Z u f
    exact mixed_discrete ρ τ he (chooseRep hU _) u rfl ⟨f.arrow, f.allowed⟩ f rfl
  · intro z u hu
    obtain ⟨r, rfl⟩ := Rep.exists_of hU z u hu
    refine ⟨r.l, ?_, r.mem, ?_⟩
    · exact (congrArg (· * (inclusion D r.u)⁻¹) r.fst).trans
        (mul_inv_cancel_right _ _) |>.symm
    · intro Y W Z f h j ha hφ
      exact (mixed_indep ρ τ he (chooseRep hU z) r j).trans (mixed_spec ρ τ r f h j ha hφ)

/-- Paper: Complete Lemma IV.1.8.3.1 (iv:unitlemma), p. 399. Extension
for an arbitrary cover and arbitrary discrete lift, with Δ allowed to
depend on both. In the integral case use (IV.1.8.2.2) and take B = k. -/
theorem unitlemma (ρ : Lift T (inclusion D))
    (hB : B = generic D ∨ (∃ A : ClosureData D, B = geometric A) ∨ B = special D) :
    ∃ (N : Level D) (σ : Lift T (first N)), σ.ContinuousAction ∧ ExtendsAction ρ σ := by
  obtain ⟨_, _, N, σ, _, _, _, _, hσ, hExt, _⟩ := unitformula ρ hB
  exact ⟨N, σ, hσ, hExt⟩

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 400. At a common
stage, equivariance of maps is detected on the dense diagonal. -/
theorem maps_by_density {R : Cover M (cyclic a B)} (ρ' : Lift R (inclusion D))
    (σ : Lift T (first Δ)) (σ' : Lift R (first Δ)) (hσ : σ.ContinuousAction)
    (hσ' : σ'.ContinuousAction) (he : ExtendsAction ρ σ) (he' : ExtendsAction ρ' σ')
    (h : T ⟶ R) (hB : B = generic D ∨ (∃ A : ClosureData D, B = geometric A) ∨ B = special D) :
    Intertwines ρ ρ' h ↔ Intertwines σ σ' h := by
  -- Power maps are open near 1 in the local field. The induced action on the finite
  -- Hom set therefore has open stabilizers even without the continuity hypotheses.
  constructor
  · intro hd
    have := hom_finite T R hB
    obtain ⟨S, hS, hs⟩ := fixed_subgroup σ σ' h
    have hsub : Set.range (unitDiagonal Δ) ⊆ (S : Set (unitGroup Δ)) := by
      rintro _ ⟨u, rfl⟩
      apply (hs _).mpr
      intro U V f x
      let j : LiftArrow a (inclusion D) u U V := ⟨f.arrow, f.allowed⟩
      exact (congrArg (h.app V) (RingHom.congr_fun (he' u j) x)).trans
        ((hd u j x).trans (RingHom.congr_fun (he u j) (h.app U x)).symm)
    intro U V z f x
    have hz := closure_minimal hsub (S.isClosed_of_isOpen (level_open Δ S)) (unitDiagonal_dense Δ z)
    exact (hs z).mp hz f x
  · intro hh U V u f x
    have heq := hh (unitDiagonal Δ u) ⟨f.arrow, f.allowed⟩ x
    exact (congrArg (h.app V) (RingHom.congr_fun (he' u f) x)).symm.trans
      (heq.trans (RingHom.congr_fun (he u f) (h.app U x)))

end Masullo.PartIV.Chapter1.IntermediateQuotient
