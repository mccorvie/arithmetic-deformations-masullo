module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Rigid
public import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Induction

/-! Complete IV.1.8.3, pp. 398–400. Extend pullback from the common
charts to all tests by base change, retaining the discrete action of a
global valuation generator. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.Spread

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory LocalCompletion
open Filter Topology
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {B : Base D}

local notation "E" => D.v.adicCompletion F
local notation "Test" => X M B
local notation "Full" => LocalCompletion.Arrow (Presentation.mk B ⊤)
local notation "Disc" => LocalCompletion.Arrow (Zv B)
local notation "Γ₀" => D.denseScalars.comap D.units.subtype

local notation "incl" => (Units.map (algebraMap F E) : Fˣ →* Eˣ)
local notation "Index" => FiniteIndexNormalSubgroup (GrpCat.of Fˣ)
local notation "Loc" => {N : OpenNormalSubgroup (D.v.adicCompletion F)ˣ // N.toSubgroup.FiniteIndex}

section

/-- Projection to the unit factor using a global element of valuation one. -/
private structure UnitSplit (D : Place g) where
  unit : (D.v.adicCompletion F)ˣ →* D.units
  globalPart : ∀ a, (unit a).val⁻¹ * a ∈ D.denseScalars
  fixed : ∀ a : D.units, unit a.val = a

private theorem unitSplit_nonempty (D : Place g) : Nonempty (UnitSplit D) := by
  obtain ⟨d, hd, _, hj⟩ := D.generator
  choose z hz using hj.surjective
  have hm (a b : (D.v.adicCompletion F)ˣ) : z (a * b) = ((z a).1 + (z b).1, (z a).2 * (z b).2) := by
    apply hj.injective
    rw [hz]
    simp only [Subgroup.coe_mul, zpow_add]
    rw [mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) (hz a) (hz b)).symm
  have hu (a : D.units) : z a.val = (0, a) := by
    apply hj.injective
    rw [hz]
    simp only [zpow_zero, one_mul]
  let j : (D.v.adicCompletion F)ˣ →* D.units :=
    { toFun := fun a ↦ (z a).2
      map_one' := congrArg Prod.snd (hu 1)
      map_mul' := fun a b ↦ congrArg Prod.snd (hm a b) }
  refine ⟨⟨j, ?_, fun a ↦ congrArg Prod.snd (hu a)⟩⟩
  intro a
  have he : d ^ (z a).1 * (z a).2.val = a := hz a
  have ht : (z a).2.val⁻¹ * a = d ^ (z a).1 := by
    conv_lhs => rhs; rw [← he]
    rw [mul_comm (d ^ _), inv_mul_cancel_left]
  exact (congrArg (· ∈ D.denseScalars) ht).mpr (D.denseScalars.zpow_mem hd _)

-- The tensor product universal property, with the pullback algebra specified by descent.
private theorem factor_evaluation {R S A C Z : Type} [CommRing R] [CommRing S]
    [CommRing A] [CommRing C] [CommRing Z] [Algebra R A] [Algebra S C]
    (r : R →+* S) (s : S →+* Z) (p : A →+* C) (q : A →+* Z)
    (hc : letI := r.toAlgebra
          ∃ e : (S ⊗[R] A) ≃ₐ[S] C, ∀ x, e (1 ⊗ₜ[R] x) = p x)
    (hq : ∀ b, q (algebraMap R A b) = s (r b)) :
    ∃ l : C →+* Z, (∀ x, l (p x) = q x) ∧ ∀ b, l (algebraMap S C b) = s b := by
  let := r.toAlgebra
  let := s.toAlgebra
  let := (s.comp r).toAlgebra
  have : IsScalarTower R S Z := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨e, he⟩ := hc
  let l := (AlgHom.liftEquiv R S A Z { toRingHom := q, commutes' := hq }).comp e.symm.toAlgHom
  refine ⟨l.toRingHom, fun x ↦ ?_, l.commutes⟩
  rw [← he]
  exact (congrArg (AlgHom.liftEquiv R S A Z { toRingHom := q, commutes' := hq })
    (e.symm_apply_apply _)).trans (one_smul S (q x))

private theorem UnitSplit.cont (s : UnitSplit D) : Continuous s.unit := by
  apply continuous_of_continuousAt_one
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  refine continuousAt_id.congr_of_eventuallyEq ?_
  filter_upwards [D.density.2.2.1.mem_nhds D.units.one_mem] with a ha
  exact congrArg Subtype.val (s.fixed ⟨a, ha⟩)

private def UnitSplit.proj (s : UnitSplit D) : Fˣ →* Γ₀ :=
  (s.unit.comp incl).codRestrict _ fun b ↦ by
    have hb : incl b ∈ D.denseScalars := ⟨b, rfl⟩
    exact D.denseScalars.inv_mem_iff.mp
      ((D.denseScalars.mul_mem_cancel_right hb).mp (s.globalPart _))

private theorem pull_ext {U V : X M B} {Y : W M B} (f : Disc U V) {Z : Type} [CommRing Z]
    {u v : (Y.alg V).obj →+* Z} (hb : ∀ b : V.test.carrier,
      u (algebraMap V.test.carrier (Y.alg V).obj b) = v (algebraMap V.test.carrier (Y.alg V).obj b))
    (he : u.comp (Y.pull f) = v.comp (Y.pull f)) : u = v := by
  apply RingHom.ext
  exact pull_induction Y f (p := fun x ↦ u x = v x)
    (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun b x ↦ by
      rw [Algebra.smul_def, map_mul, map_mul, hb,
        show u (Y.pull f x) = v (Y.pull f x) from RingHom.congr_fun he x])

end

/-- The local level L projects to the closure of Δ. Any two tests have
a common chart carrying an extension of the Δ-action. -/
private structure Plan (Y : W M B) (L : Subgroup Eˣ) where
  s : UnitSplit D
  Δ : Subgroup Γ₀
  mem : ∀ a ∈ L, s.unit a ∈ localUnits Δ
  common : ∀ (U V : X M B) (a : Eˣ), a ∈ D.denseScalars →
    ∃ (C : Chart M B) (_ : Action Δ C Y) (j : Disc C.U U) (k : Disc C.U V), j.a = k.a * a

namespace Plan

variable {Y : W M B} {L : Subgroup (D.v.adicCompletion F)ˣ}
  {U V Z : X M B} {C : Chart M B}

local notation "Local" => LocalCompletion.Arrow (Presentation.mk B L)

private def unit (ctx : Plan Y L) (f : Local U V) : localUnits ctx.Δ :=
  ⟨ctx.s.unit f.a, ctx.mem _ f.allowed⟩

private def part (ctx : Plan Y L) (f : Local U V) : Eˣ := (ctx.s.unit f.a).val⁻¹ * f.a

private theorem start (ctx : Plan Y L) (U : X M B) :
    ∃ (C : Chart M B) (_ : Action ctx.Δ C Y), Nonempty (Disc C.U U) := by
  obtain ⟨C, p, j, -⟩ := ctx.common U U 1 D.denseScalars.one_mem
  exact ⟨C, p, ⟨j⟩⟩

-- Move the unit part to the chart. The remaining scalar is global,
-- so the given discrete cover already has pullback along k.
private theorem step (ctx : Plan Y L) (f : Local U V) (j : Disc C.U U) :
    ∃ k : Disc C.U V, k.a = j.a * ctx.part f := by
  let g : Full U V := ⟨f.a, Subgroup.mem_top _, f.φ, f.coeff, f.point⟩
  obtain ⟨b, hb, _⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 ((denseMap B).onArrow j) g
  obtain ⟨k, hk, _⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 (C.act (ctx.s.unit f.a)⁻¹) b
  have he : k.a = j.a * ctx.part f := by
    rw [hk, hb, C.label]
    exact mul_left_comm _ _ _
  have ha : k.a ∈ D.denseScalars := he.symm ▸
    D.denseScalars.mul_mem (show j.a ∈ D.denseScalars from j.allowed) (ctx.s.globalPart f.a)
  exact ⟨⟨k.a, ha, k.φ, k.coeff, k.point⟩, he⟩

private theorem square (ctx : Plan Y L) (f : Local U V) (j : Disc C.U U) (k : Disc C.U V)
    (hk : k.a = j.a * ctx.part f) :
    (C.act (ctx.unit f).val).φ ≫ k.φ = j.φ ≫ f.φ := by
  let g : Full U V := ⟨f.a, Subgroup.mem_top _, f.φ, f.coeff, f.point⟩
  obtain ⟨b, hb, h⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 ((denseMap B).onArrow j) g
  obtain ⟨d, hd, h'⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) _).2 (C.act (ctx.unit f).val)
    ((denseMap B).onArrow k)
  refine h'.symm.trans ((C.uniq d b ?_).trans h)
  rw [hd, hb, C.label]
  show (ctx.s.unit f.a).val * k.a = j.a * f.a
  rw [hk, part, mul_left_comm, mul_inv_cancel_left]

private theorem base_square (ctx : Plan Y L) (f : Local U V) (p : Action ctx.Δ C Y)
    (j : Disc C.U U) (k : Disc C.U V)
    (hk : k.a = j.a * ctx.part f) (r : C.U.test.carrier) :
    Y.pull k (p.op (ctx.unit f) (algebraMap C.U.test.carrier (Y.alg C.U).obj r)) =
      algebraMap V.test.carrier (Y.alg V).obj (f.φ.toRingHom (j.φ.toRingHom r)) := by
  rw [p.base, pull_base]
  exact congrArg (algebraMap V.test.carrier (Y.alg V).obj)
    (congrArg (fun l : C.U.test ⟶ V.test ↦ l.toRingHom r) (ctx.square f j k hk))

private def OnBase (f : Local U V) (l : (Y.alg U).obj →+* (Y.alg V).obj) : Prop :=
  ∀ r, l (algebraMap U.test.carrier (Y.alg U).obj r) =
    algebraMap V.test.carrier (Y.alg V).obj (f.φ.toRingHom r)

private theorem extend (ctx : Plan Y L) (f : Local U V) (p : Action ctx.Δ C Y)
    (j : Disc C.U U) (k : Disc C.U V)
    (hk : k.a = j.a * ctx.part f) :
    ∃ l : (Y.alg U).obj →+* (Y.alg V).obj, OnBase f l ∧
      l.comp (Y.pull j) = (Y.pull k).comp (p.op (ctx.unit f)) := by
  obtain ⟨l, h, hb⟩ := factor_evaluation j.φ.toRingHom
    ((algebraMap V.test.carrier (Y.alg V).obj).comp f.φ.toRingHom) (Y.pull j)
    ((Y.pull k).comp (p.op (ctx.unit f))) (Y.cartesian j) (ctx.base_square f p j k hk)
  exact ⟨l, hb, RingHom.ext h⟩

/-- The pullback formula on one chart implies the same formula on
any other. Choose the ratio so that both pairs of composites have matching
labels, then use the naturality of the continuous unit operators. -/
private theorem formula (ctx : Plan Y L) (f : Local U V) (p : Action ctx.Δ C Y)
    (j : Disc C.U U) (k : Disc C.U V) (hk : k.a = j.a * ctx.part f)
    (l : (Y.alg U).obj →+* (Y.alg V).obj) (hb : OnBase f l)
    (hl : l.comp (Y.pull j) = (Y.pull k).comp (p.op (ctx.unit f)))
    {T : Chart M B} (q : Action ctx.Δ T Y)
    (i : Disc T.U U) (w : Disc T.U V) (hw : w.a = i.a * ctx.part f) :
    l.comp (Y.pull i) = (Y.pull w).comp (q.op (ctx.unit f)) := by
  obtain ⟨A, r, m, n, hm⟩ := ctx.common C.U T.U (i.a / j.a)
    (D.denseScalars.div_mem i.allowed j.allowed)
  have same : m.a * j.a = n.a * i.a := by rw [hm, mul_assoc, div_mul_cancel]
  have same' : m.a * k.a = n.a * w.a := by rw [hk, hw, ← mul_assoc, same, mul_assoc]
  obtain ⟨u, hu, _⟩ := (arrow_laws (Q := Zv B) _).2 m j
  obtain ⟨v, hv, _⟩ := (arrow_laws (Q := Zv B) _).2 m k
  apply pull_ext (Y := Y) n
  · intro b
    rw [RingHom.comp_apply, pull_base, hb, RingHom.comp_apply, ctx.base_square f q i w hw]
  rw [RingHom.comp_assoc, ← A.comp Y n i u (hu.trans same), A.comp Y m j u hu,
    ← RingHom.comp_assoc, hl, RingHom.comp_assoc, ← r.natural p m,
    ← RingHom.comp_assoc, ← A.comp Y m k v hv, A.comp Y n w v (hv.trans same'),
    RingHom.comp_assoc, r.natural q n, ← RingHom.comp_assoc]

private theorem exists_pull (ctx : Plan Y L) (f : Local U V) :
    ∃ l : (Y.alg U).obj →+* (Y.alg V).obj, OnBase f l ∧
      ∀ {C : Chart M B} (p : Action ctx.Δ C Y) (j : Disc C.U U) (k : Disc C.U V),
        k.a = j.a * ctx.part f → l.comp (Y.pull j) = (Y.pull k).comp (p.op (ctx.unit f)) := by
  obtain ⟨C, p, ⟨j⟩⟩ := ctx.start U
  obtain ⟨k, hk⟩ := ctx.step (C := C) f j
  obtain ⟨l, hb, hl⟩ := ctx.extend f p j k hk
  exact ⟨l, hb, fun {_} ↦ ctx.formula f p j k hk l hb hl⟩

private def pull (ctx : Plan Y L) (f : Local U V) : (Y.alg U).obj →+* (Y.alg V).obj :=
  (ctx.exists_pull f).choose

private theorem base (ctx : Plan Y L) (f : Local U V) : OnBase f (ctx.pull f) :=
  (ctx.exists_pull f).choose_spec.1

private theorem chart (ctx : Plan Y L) (f : Local U V) (p : Action ctx.Δ C Y)
    (j : Disc C.U U) (k : Disc C.U V) (hk : k.a = j.a * ctx.part f) :
    (ctx.pull f).comp (Y.pull j) = (Y.pull k).comp (p.op (ctx.unit f)) :=
  (ctx.exists_pull f).choose_spec.2 p j k hk

private theorem comp (ctx : Plan Y L) (f : Local U V) (h : Local V Z) (g : Local U Z)
    (ha : g.a = f.a * h.a) (he : g.φ = f.φ ≫ h.φ) :
    ctx.pull g = (ctx.pull h).comp (ctx.pull f) := by
  obtain ⟨C, p, ⟨j⟩⟩ := ctx.start U
  obtain ⟨k, hk⟩ := ctx.step (C := C) f j
  obtain ⟨v, hv⟩ := ctx.step (C := C) h k
  have hu : ctx.unit g = ctx.unit f * ctx.unit h := Subtype.ext
    ((congrArg ctx.s.unit ha).trans (map_mul _ _ _))
  have hd : ctx.part g = ctx.part f * ctx.part h := by
    rw [part, ha, map_mul, Subgroup.coe_mul, mul_inv, mul_mul_mul_comm]
    rfl
  have hh : v.a = j.a * ctx.part g := by rw [hv, hk, hd, mul_assoc]
  apply pull_ext (Y := Y) j
  · intro b
    rw [RingHom.comp_apply, ctx.base f, ctx.base h, ctx.base g, he]
    rfl
  rw [ctx.chart g p j v hh, hu, p.mul, RingHom.comp_assoc,
    ctx.chart f p j k hk, ← RingHom.comp_assoc _ _ (ctx.pull h), ctx.chart h p k v hv,
    RingHom.comp_assoc]

private theorem agree (ctx : Plan Y L) (f : Local U V) (h : Disc U V)
    (b : Fˣ) (hb : ctx.s.proj b ∈ ctx.Δ) (hf : f.a = incl b) (hh : h.a = incl b)
    (he : f.φ = h.φ) : ctx.pull f = Y.pull h := by
  obtain ⟨C, p, ⟨j⟩⟩ := ctx.start U
  obtain ⟨k, hk⟩ := ctx.step (C := C) f j
  let u : ctx.Δ := ⟨ctx.s.proj b, hb⟩
  have hu : ctx.unit f = into ctx.Δ u := Subtype.ext (congrArg ctx.s.unit hf)
  apply pull_ext (Y := Y) j
  · intro r
    rw [ctx.base f, pull_base, he]
  rw [ctx.chart f p j k hk, hu, p.agrees]
  obtain ⟨v, hv, _⟩ := (arrow_laws (Q := Zv B) _).2 j h
  rw [← C.comp Y j h v hv]
  apply Eq.symm
  apply C.comp
  show v.a = (ctx.s.unit (incl b)).val * k.a
  rw [hv, hh, hk, part, hf, mul_left_comm, mul_inv_cancel_left]

private theorem identity (ctx : Plan Y L) (f : Local U U) (ha : f.a = 1) (he : f.φ = 𝟙 U.test) :
    ctx.pull f = RingHom.id _ := by
  obtain ⟨d, hd, hd'⟩ := (arrow_laws (Q := Zv B) U).1
  exact (ctx.agree f d 1 (by rw [map_one]; exact ctx.Δ.one_mem)
    (ha.trans (map_one _).symm) (hd.trans (map_one _).symm) (he.trans hd'.symm)).trans
    (Y.identity d hd hd')

private theorem orbit_coord_congr {W W' : IntegralLocalTest M D.w.w} (h : W = W') (n : ℕ+) :
    HEq (W.pt.coord n) (W'.pt.coord n) := by
  cases h
  rfl

private theorem point_one {Q : Presentation D} (W : X M Q.base) :
    (translate D 1 W.toIntegralLocalTest).pt = W.pt := by
  obtain ⟨f, ha, hφ⟩ := (arrow_laws (Q := Q) W).1
  have he := f.point.symm
  rw [ha, hφ, PuncturedTowerPoint.map_id] at he
  exact he

private theorem cartesian_post {R : Presentation D} {X₁ X₂ : X M R.base}
    (f : Arrow R X₁ X₂) (A : CommAlgCat.FiniteEtale.{0} X₁.test.carrier)
    (C C' : CommAlgCat.FiniteEtale.{0} X₂.test.carrier) (p : A.obj →+* C.obj)
    (q : C.obj →+* C'.obj) (r : A.obj →+* C'.obj)
    (hp : Cartesian (R := A) (S := C) f p)
    (hq : ∀ b, q (algebraMap X₂.test.carrier C.obj b) = algebraMap X₂.test.carrier C'.obj b)
    (hb : Function.Bijective q) (hr : r = q.comp p) :
    Cartesian (R := A) (S := C') f r := by
  let := f.φ.toRingHom.toAlgebra
  let l : C.obj →ₐ[X₂.test.carrier] C'.obj := { toRingHom := q, commutes' := hq }
  obtain ⟨e, he⟩ := hp
  exact ⟨e.trans (AlgEquiv.ofBijective l hb), fun x ↦
    (congrArg q (he x)).trans (RingHom.congr_fun hr x).symm⟩

private theorem cancel (ctx : Plan Y L) (f : Local U V) (h : Local V U)
    (ha : f.a * h.a = 1) (he : f.φ ≫ h.φ = 𝟙 U.test) :
    Function.LeftInverse (ctx.pull h) (ctx.pull f) := by
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := ⟨B, L⟩) _).2 f h
  exact fun x ↦ RingHom.congr_fun ((ctx.comp f h j hj hj').symm.trans
    (ctx.identity j (hj.trans ha) (hj'.trans he))) x

private def translatedTest (W : X M B) (a : Eˣ) : X M B :=
  ⟨translate D a W.toIntegralLocalTest, W.coeff, W.cont, W.bounded, W.comm⟩

-- Factor through a test translated by the scalar of f. The first map
-- has label one and the second has an inverse over the identity of rings.
private theorem cartesian (ctx : Plan Y L) (f : Local U V) :
    Cartesian (R := Y.alg U) (S := Y.alg V) f (ctx.pull f) := by
  let V' := translatedTest V f.a
  let j : Local U V' := ⟨1, L.one_mem, f.φ, f.coeff,
    f.point.trans (point_one (Q := ⟨B, L⟩) V').symm⟩
  let d : Disc U V' := ⟨1, D.denseScalars.one_mem, j.φ, j.coeff, j.point⟩
  have hd : ctx.pull j = Y.pull d := ctx.agree j d 1 (by rw [map_one]; exact ctx.Δ.one_mem)
    (map_one _).symm (map_one _).symm rfl
  let v : Local V' V := ⟨f.a, f.allowed, 𝟙 V.test, RingHom.id_comp _, PuncturedTowerPoint.map_id _⟩
  let h : Local V V' := ⟨f.a⁻¹, L.inv_mem f.allowed, 𝟙 V.test, RingHom.id_comp _, by
    refine (PuncturedTowerPoint.map_id V.pt).trans ?_
    have e : translate D 1 V.toIntegralLocalTest =
        translate D f.a⁻¹ (translate D f.a V.toIntegralLocalTest) := by
      rw [← translate_mul, inv_mul_cancel]
    apply PuncturedTowerPoint.ext
    funext n
    exact (congrArg (fun p ↦ p.coord n) (point_one (Q := ⟨B, L⟩) V)).symm.trans
      (eq_of_heq (orbit_coord_congr e n))⟩
  have hc := ctx.comp j v f (one_mul _).symm rfl
  rw [hd] at hc
  exact cartesian_post f (Y.alg U) (Y.alg V') (Y.alg V) (Y.pull d)
    (ctx.pull v) (ctx.pull f) (Y.cartesian d) (ctx.base v)
    ⟨(ctx.cancel v h (mul_inv_cancel f.a) rfl).injective,
      (ctx.cancel h v (inv_mul_cancel f.a) rfl).surjective⟩ hc

private theorem continuous (ctx : Plan Y L) (U : X M B) (S : Stable ⟨B, L⟩ U)
    (x : (Y.alg U).obj) :
    letI := moduleTopology U.test.carrier (Y.alg U).obj
    Continuous (fun a ↦ ctx.pull (S.act a) x) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  have := IsModuleTopology.toContinuousAdd U.test.carrier (Y.alg U).obj
  have ht : Continuous (fun a : S.group ↦ (S.act a).a) := by
    simp only [S.scalar]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hu : Continuous (fun a ↦ ctx.unit (S.act a)) := (ctx.s.cont.comp ht).subtype_mk _
  have h1 : (S.act 1).a ∈ D.units := by rw [S.scalar]; exact D.units.one_mem
  obtain ⟨C, p, ⟨j⟩⟩ := ctx.start U
  let := moduleTopology C.U.test.carrier (Y.alg C.U).obj
  -- Near the identity all labels are units, so the chart arrow j can
  -- be used at both ends of the pullback formula.
  have near (y : (Y.alg U).obj) : ContinuousAt (fun a ↦ ctx.pull (S.act a) y) 1 := by
    apply pull_induction Y j (p := fun z ↦ ContinuousAt (fun a ↦ ctx.pull (S.act a) z) 1)
    · intro z w hz hw
      simp only [map_add]
      exact hz.add hw
    intro r z
    have hc := (S.continuous r).smul ((pull_continuous Y j).comp ((p.cont z).comp hu))
    refine hc.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [ht.continuousAt.preimage_mem_nhds (D.density.2.2.1.mem_nhds h1)] with a ha
    have he : j.a = j.a * ctx.part (S.act a) := by
      rw [part, ctx.s.fixed ⟨_, ha⟩]
      simp
    have hh := RingHom.congr_fun (ctx.chart (S.act a) p j j he) z
    show ctx.pull (S.act a) (r • Y.pull j z) =
      (S.act a).φ.toRingHom r • Y.pull j (p.op (ctx.unit (S.act a)) z)
    simp only [RingHom.comp_apply] at hh
    rw [Algebra.smul_def, map_mul, ctx.base, Algebra.smul_def, ← hh]
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc : Continuous (fun b : S.group ↦ a⁻¹ * b) :=
    ((continuous_const (y := a.val.val⁻¹)).mul
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _ |>.subtype_mk _
  have h := near (ctx.pull (S.act a) x)
  rw [← inv_mul_cancel a] at h
  refine (h.comp (hc.continuousAt (x := a))).congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ ?_)
  have he := ctx.comp (S.act a) (S.act (a⁻¹ * b)) (S.act b)
    (by
      simp only [S.scalar]
      exact congrArg (fun t : S.group ↦ t.val.val) (mul_inv_cancel_left a b).symm)
    (by
      have he := S.mul a (a⁻¹ * b)
      rw [mul_inv_cancel_left] at he
      exact he)
  exact RingHom.congr_fun he x

private def cover (ctx : Plan Y L) : Cover M ⟨B, L⟩ where
  alg := Y.alg
  pull := ctx.pull
  descent := ⟨ctx.cartesian, ctx.identity, ctx.comp, ctx.continuous⟩

end Plan

/-- Paper: Complete IV.1.8.3.1, p. 399. Continuous descent at the closure of
a finite global level, assuming a cofinal supply of connected charts. -/
theorem finite_lift (Y : W M B) (T : Chart M B) (h : Cofinal M B)
    (levels : ∀ N : Index, ∃ L : Loc, L.val.toSubgroup = (N.toSubgroup.map incl).topologicalClosure) :
    ∃ (N : Index) (L : Loc), N.toSubgroup ≤ L.val.toSubgroup.comap incl ∧
      ∃ (Z : Cover M ⟨B, L.val.toSubgroup⟩)
        (e : ∀ U : Test, (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj),
        Induction.Agrees Z Y e N.toSubgroup := by
  obtain ⟨s⟩ := unitSplit_nonempty D
  obtain ⟨Δ, hΔ, hact⟩ := actions T Y
  let N : Index := ⟨Δ.comap s.proj, inferInstance, inferInstance⟩
  obtain ⟨L, hL⟩ := levels N
  have hN : N.toSubgroup ≤ L.val.toSubgroup.comap incl := by
    rw [hL]
    exact fun b hb ↦ (N.toSubgroup.map incl).le_topologicalClosure (Subgroup.mem_map_of_mem _ hb)
  have hm : ∀ a ∈ L.val.toSubgroup, s.unit a ∈ localUnits Δ := by
    rw [hL]
    apply closure_minimal (t := s.unit ⁻¹' (localUnits Δ : Set D.units)) _
      ((Δ.map (Γ₀).subtype).isClosed_topologicalClosure.preimage s.cont)
    rintro _ ⟨b, hb, rfl⟩
    exact (into Δ ⟨s.proj b, hb⟩).property
  have common : ∀ (U V : X M B) (a : Eˣ), a ∈ D.denseScalars →
      ∃ (C : Chart M B) (_ : Action Δ C Y) (j : Disc C.U U) (k : Disc C.U V),
        j.a = k.a * a := by
    intro U V a ha
    obtain ⟨C, j, k, hk⟩ := h U V a ha
    obtain ⟨S, f, t, _⟩ := h C.U T.U 1 D.denseScalars.one_mem
    obtain ⟨u, hu, _⟩ := (arrow_laws (Q := Zv B) _).2 f j
    obtain ⟨v, hv, _⟩ := (arrow_laws (Q := Zv B) _).2 f k
    exact ⟨S, (hact S ⟨t⟩).some, u, v, by rw [hu, hv, hk, mul_assoc]⟩
  let ctx : Plan Y L.val.toSubgroup := ⟨s, Δ, hm, common⟩
  refine ⟨N, L, hN, ctx.cover, fun _ ↦ AlgEquiv.refl, ?_⟩
  intro U V f k b hb hf hk he x
  exact RingHom.congr_fun (ctx.agree f k b hb hf hk he) x

end Masullo.PartIV.Chapter1.IntermediateQuotient.Spread
