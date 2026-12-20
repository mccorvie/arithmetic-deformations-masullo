module

public import Masullo.PartIV.Chapter1.IntermediateQuotientCovers
import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Induction_Imports

/-! Complete §IV.1.8 (2026-12-13), pp. 399–400. Induction from an open
scalar subgroup on the actual test algebras, retaining inverse translation
in the identification of the sheets. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.Induction

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {B : Base D}

local notation "E" => D.v.adicCompletion F
local notation "ιv" => Units.map (RingHom.toMonoidHom (algebraMap F E))
local notation "Test" => X M B
local notation "Full" => LocalCompletion.Arrow (Presentation.mk B ⊤)

section

private def translateTest (t : Fˣ) (U : Test) : Test :=
  ⟨translate D (ιv t) U.toIntegralLocalTest, U.coeff, U.cont, U.bounded, U.comm⟩

private theorem point_heq {U W : IntegralLocalTest M D.w.w} (h : U = W) :
    HEq U.pt W.pt := h ▸ HEq.rfl

-- Conjugate the base arrow by translations at its two endpoints.
private def translated {P : Subgroup Eˣ} {U W : Test} (f : Full U W)
    (t u : Fˣ) (h : ιv t * f.a / ιv u ∈ P) :
    LocalCompletion.Arrow ⟨B, P⟩ (translateTest t U) (translateTest u W) where
  a := ιv t * f.a / ιv u
  allowed := h
  φ := f.φ
  coeff := f.coeff
  point := by
    have hV : f.φ.toRingHom.comp U.toV = (translate D f.a W.toIntegralLocalTest).toV := by
      rw [← U.comm, ← RingHom.comp_assoc, f.coeff]
      exact W.comm
    let k : IntegralLocalTest.Hom U.toIntegralLocalTest (translate D f.a W.toIntegralLocalTest) :=
      ⟨⟨f.φ, f.point⟩, hV⟩
    have he : translate D (ιv t) (translate D f.a W.toIntegralLocalTest) =
        translate D (ιv t * f.a / ιv u) (translate D (ιv u) W.toIntegralLocalTest) := by
      rw [← translate_mul, ← translate_mul, div_mul_cancel]
    exact (translate_natural D (ιv t) k).trans (eq_of_heq (point_heq he))

private def adjust {P : Subgroup Eˣ} (U : Test) (t u : Fˣ) (h : ιv t / ιv u ∈ P) :
    LocalCompletion.Arrow ⟨B, P⟩ (translateTest t U) (translateTest u U) where
  a := ιv t / ιv u
  allowed := h
  φ := 𝟙 U.test
  coeff := RingHom.id_comp _
  point := by
    have he : translate D (ιv t) U.toIntegralLocalTest =
        translate D (ιv t / ιv u) (translate D (ιv u) U.toIntegralLocalTest) := by
      rw [← translate_mul, div_mul_cancel]
    exact (PuncturedTowerPoint.map_id _).trans (eq_of_heq (point_heq he))

private def forget (U : Test) (t : Fˣ) :
    LocalCompletion.Arrow (Zv B) (translateTest t U) U :=
  ⟨ιv t, ⟨t, rfl⟩, 𝟙 U.test, RingHom.id_comp _, PuncturedTowerPoint.map_id _⟩

private theorem over_id {R : Type} [CommRing R] {A C : CommAlgCat.FiniteEtale.{0} R}
    (p : A.obj →+* C.obj) (hp : ∃ e : (R ⊗[R] A.obj) ≃ₐ[R] C.obj,
      ∀ x, e (1 ⊗ₜ[R] x) = p x) :
    ∃ e : A.obj ≃ₐ[R] C.obj, ∀ x, e x = p x := by
  obtain ⟨e, he⟩ := hp
  exact ⟨(Algebra.TensorProduct.lid R A.obj).symm.trans e, he⟩

end

variable {L : OpenNormalSubgroup (D.v.adicCompletion F)ˣ} [L.toSubgroup.FiniteIndex]
local notation "I" => (Eˣ ⧸ (OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup L)))
local notation "Local" => LocalCompletion.Arrow
  (Presentation.mk B (OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup L)))

section

variable (Z : Cover M ⟨B, L.toSubgroup⟩) (s : ((D.v.adicCompletion F)ˣ ⧸ L.toSubgroup) → Fˣ)

-- Choose s(r) representing r⁻¹. A pullback over a then uses the arrow
-- from the translate at a r to the translate at r, whose scalar lies in L.
private def entry (U : Test) (r : I) : CommAlgCat.FiniteEtale U.test.carrier :=
  Z.alg (translateTest (s r) U)

private theorem entry_allowed (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹)
    {U W : Test} (f : Full U W) (r : I) :
    ιv (s (QuotientGroup.mk f.a * r)) * f.a / ιv (s r) ∈ L.toSubgroup := by
  rw [← QuotientGroup.eq_iff_div_mem, QuotientGroup.mk_mul, hs, hs, mul_inv_rev,
    inv_mul_cancel_right]

private def component (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹)
    {U W : Test} (f : Full U W) (r : I) :
    Local (translateTest (s (QuotientGroup.mk f.a * r)) U) (translateTest (s r) W) :=
  translated f _ _ (entry_allowed s hs f r)

private def family (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹) :
    Family M ⟨B, ⊤⟩ where
  alg U := CommAlgCat.FiniteEtale.of U.test.carrier (∀ r : I, (entry Z s U r).obj)
  pull f := RingHom.pi fun r ↦ (Z.pull (component s hs f r)).comp
    (Pi.evalRingHom _ (QuotientGroup.mk f.a * r))

private theorem cartesian (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹)
    {U W : Test} (f : Full U W) :
    Cartesian (R := (family Z s hs).alg U) (S := (family Z s hs).alg W)
      f ((family Z s hs).pull f) := by
  classical
  let := f.φ.toRingHom.toAlgebra
  let := Fintype.ofFinite (I)
  let shift : I ≃ I := Equiv.mulLeft (QuotientGroup.mk f.a)
  let A (r : I) : Type := (entry Z s U r).obj
  choose e he using fun r : I ↦ Z.descent.cartesian (component s hs f r)
  refine ⟨((Algebra.TensorProduct.piRight U.test.carrier W.test.carrier W.test.carrier
    A).trans (AlgEquiv.piCongrLeft' _ _ shift.symm)).trans (AlgEquiv.piCongrRight e), ?_⟩
  intro x
  exact funext fun r ↦ he r (x (shift r))

private theorem pull_at (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹)
    {U W : Test} (f : Full U W) (r t : I)
    (k : Local (translateTest (s t) U) (translateTest (s r) W))
    (ha : k.a = ιv (s t) * f.a / ιv (s r)) (hφ : k.φ = f.φ)
    (x : ((family Z s hs).alg U).obj) :
    (family Z s hs).pull f x r = Z.pull k (x t) := by
  have ht : t = QuotientGroup.mk f.a * r := by
    have h := k.allowed
    rw [ha, ← QuotientGroup.eq_iff_div_mem, QuotientGroup.mk_mul, hs, hs] at h
    exact inv_injective (by rw [mul_inv_rev, ← h, mul_inv_cancel_right])
  subst t
  have he : k = component s hs f r := by
    cases k
    cases ha
    cases hφ
    rfl
  rw [he]
  rfl

private theorem identity (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹)
    {U : Test} (f : Full U U) (ha : f.a = 1) (hφ : f.φ = 𝟙 U.test) :
    (family Z s hs).pull f = RingHom.id _ := by
  apply RingHom.ext
  intro x
  funext r
  obtain ⟨k, hk, hk'⟩ := (arrow_laws (Q := ⟨B, L.toSubgroup⟩) (translateTest (s r) U)).1
  rw [pull_at Z s hs f r r k (by rw [ha, mul_one, div_self', hk]) (hk'.trans hφ.symm),
    Z.descent.identity k hk hk']
  rfl

private theorem composition (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹)
    {U W T : Test} (f : Full U W) (h : Full W T) (j : Full U T)
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    (family Z s hs).pull j = ((family Z s hs).pull h).comp ((family Z s hs).pull f) := by
  apply RingHom.ext
  intro x
  funext r
  let t := QuotientGroup.mk h.a * r
  let u := QuotientGroup.mk f.a * t
  let f' := component s hs f t
  let h' := component s hs h r
  obtain ⟨k, hk, hk'⟩ := (arrow_laws (Q := ⟨B, L.toSubgroup⟩) _).2 f' h'
  have hka : k.a = ιv (s u) * j.a / ιv (s r) := by
    rw [hk, ha]
    show ιv (s u) * f.a / ιv (s t) * (ιv (s t) * h.a / ιv (s r)) = _
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel, mul_assoc]
  rw [pull_at Z s hs j r u k hka (hk'.trans hφ.symm), Z.descent.composition f' h' k hk hk']
  rfl

open Topology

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

-- Restrict to a neighbourhood of 1 on which every sheet is fixed.
private theorem continuity (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹) :
    (family Z s hs).ContinuousAction := by
  intro U S x
  let i := Subgroup.inclusion (le_top : L.toSubgroup ≤ ⊤)
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.of_comp _ isOpen_univ.isOpenEmbedding_subtypeVal
      L.isOpen'.isOpenEmbedding_subtypeVal
  let K := S.group.comap i
  have hK : IsOpen (K : Set L.toSubgroup) := S.isOpen.preimage hi.continuous
  let j : K →* S.group := (i.comp K.subtype).codRestrict S.group fun a ↦ a.prop
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp _ S.isOpen.isOpenEmbedding_subtypeVal
      (hi.comp hK.isOpenEmbedding_subtypeVal)
  let T (r : I) : Stable ⟨B, L.toSubgroup⟩ (translateTest (s r) U) :=
    { group := K
      isOpen := hK
      act := fun a ↦ translated (S.act (j a)) (s r) (s r) (by
        rw [mul_div_cancel_left, S.scalar]
        exact a.val.property)
      scalar := fun a ↦ (mul_div_cancel_left _ _).trans (S.scalar (j a))
      one := (congrArg (fun u ↦ (S.act u).φ) (map_one j)).trans S.one
      mul := fun a b ↦ (congrArg (fun u ↦ (S.act u).φ) (map_mul j a b)).trans (S.mul _ _)
      continuous := fun y ↦ (S.continuous y).comp hj.continuous }
  let := moduleTopology U.test.carrier ((family Z s hs).alg U).obj
  refine continuous_of_open_orbits j hj (fun a y ↦ (family Z s hs).pull (S.act a) y)
    (fun a k y ↦ RingHom.congr_fun (composition Z s hs _ _ _ (by
      rw [S.scalar, S.scalar, S.scalar]; rfl) (S.mul a (j k))) y) ?_ x
  intro y
  let A (r : I) : Type := (entry Z s U r).obj
  let (r : I) : TopologicalSpace (A r) := moduleTopology U.test.carrier (A r)
  let op (a : K) : ∀ r, A r := fun r ↦ Z.pull ((T r).act a) (y r)
  have hc : Continuous op :=
    continuous_pi fun r ↦ Z.descent.continuous _ (T r) _
  have ht := eq_moduleTopology U.test.carrier (∀ r, A r)
  have hOp : op = fun a : K ↦ (family Z s hs).pull (S.act (j a)) y :=
    funext fun a ↦ funext fun r ↦
      (pull_at Z s hs (S.act (j a)) r r ((T r).act a) rfl rfl y).symm
  have hc' : @Continuous K (∀ r, A r) _ (moduleTopology U.test.carrier (∀ r, A r)) op := ht ▸ hc
  rw [hOp] at hc'
  exact hc'

private def inducedCover (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹) :
    Cover M ⟨B, ⊤⟩ where
  toFamily := family Z s hs
  descent :=
    { cartesian := cartesian Z s hs
      identity := identity Z s hs
      composition := composition Z s hs
      continuous := continuity Z s hs }

section Comparison

variable (Y : W M B) (e : (U : X M B) → (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj)

private def part (U : Test) (v : Fˣ) : CommAlgCat.FiniteEtale U.test.carrier :=
  Z.alg (translateTest v U)

private def discretePart (U : Test) (t : Fˣ) : CommAlgCat.FiniteEtale U.test.carrier :=
  Y.alg (translateTest t U)

-- Change the translate from v to t using Z, change the cover using e,
-- and return from the translate at t using the global action on Y.
private def toOriginal (U : Test) (v t : Fˣ) (h : ιv v / ιv t ∈ L.toSubgroup) :
    (part Z U v).obj ≃ₐ[U.test.carrier] (Y.alg U).obj :=
  let e₁ := (over_id (R := U.test.carrier) (A := part Z U v)
    (C := part Z U t) _ (Z.descent.cartesian (adjust U v t h))).choose
  let e₂ := (over_id (R := U.test.carrier) (A := discretePart Y U t)
    (C := Y.alg U) _ (Y.cartesian (forget U t))).choose
  let e₀ : (part Z U t).obj ≃ₐ[U.test.carrier] (discretePart Y U t).obj := e (translateTest t U)
  (e₁.trans e₀).trans e₂

private theorem toOriginal_apply (U : Test) (v t : Fˣ) (h : ιv v / ιv t ∈ L.toSubgroup)
    (x : (Z.alg (translateTest v U)).obj) :
    toOriginal Z Y e U v t h x =
      Y.pull (forget U t) (e _ (Z.pull (adjust U v t h) x)) := by
  have he₁ := (over_id (R := U.test.carrier) (A := part Z U v)
    (C := part Z U t) _ (Z.descent.cartesian (adjust U v t h))).choose_spec
  have he₂ := (over_id (R := U.test.carrier) (A := discretePart Y U t)
    (C := Y.alg U) _ (Y.cartesian (forget U t))).choose_spec
  exact (he₂ _).trans (congrArg (fun z ↦ Y.pull (forget U t) (e _ z)) (he₁ x))

private theorem adjust_square {U W : Test} (f : Full U W)
    {v w t u : Fˣ} (hv : ιv v / ιv t ∈ L.toSubgroup) (hw : ιv w / ιv u ∈ L.toSubgroup)
    (k : Local (translateTest v U) (translateTest w W))
    (ha : k.a = ιv v * f.a / ιv w) (hφ : k.φ = f.φ)
    (hk : ιv t * f.a / ιv u ∈ L.toSubgroup) (x : (Z.alg (translateTest v U)).obj) :
    Z.pull (adjust W w u hw) (Z.pull k x) =
      Z.pull (translated f t u hk) (Z.pull (adjust U v t hv) x) := by
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := ⟨B, L.toSubgroup⟩) _).2 k (adjust W w u hw)
  have he := Z.descent.composition (adjust U v t hv) (translated f t u hk) j
    (by
      rw [hj, ha]
      show ιv v * f.a / ιv w * (ιv w / ιv u) =
        ιv v / ιv t * (ιv t * f.a / ιv u)
      rw [← mul_div_assoc, div_mul_cancel, ← mul_div_assoc, ← mul_assoc, div_mul_cancel])
    (by rw [hj', hφ]; rfl)
  exact RingHom.congr_fun ((Z.descent.composition _ _ j hj hj').symm.trans he) x

private theorem forget_square {U W : Test} (f : LocalCompletion.Arrow (Zv B) U W)
    {t u : Fˣ} (k : LocalCompletion.Arrow (Zv B) (translateTest t U) (translateTest u W))
    (ha : k.a = ιv t * f.a / ιv u) (hφ : k.φ = f.φ)
    (x : (Y.alg (translateTest t U)).obj) :
    Y.pull (forget W u) (Y.pull k x) = Y.pull f (Y.pull (forget U t) x) := by
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := Zv B) _).2 k (forget W u)
  have he := Y.composition (forget U t) f j
    (by rw [hj, ha]; exact div_mul_cancel _ _) (by rw [hj', hφ]; rfl)
  exact RingHom.congr_fun ((Y.composition _ _ j hj hj').symm.trans he) x

end Comparison

variable (Y : W M B) (e : (U : X M B) → (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj)
    (N : Subgroup Fˣ)

/-- Paper: Complete proof of Lemma IV.1.8.3.1, p. 399. The two actions agree
on N, including on all test morphisms over scalars in this subgroup. -/
@[expose] def Agrees : Prop :=
  ∀ {U W : Test} (f : Local U W) (h : LocalCompletion.Arrow (Zv B) U W)
    (b : Fˣ), b ∈ N → f.a = ιv b → h.a = ιv b → f.φ = h.φ →
      ∀ x, e W (Z.pull f x) = Y.pull h (e U x)

private theorem change_sheet (hN : N ≤ L.toSubgroup.comap ιv) (he : Agrees Z Y e N)
    {U W : Test} (f : LocalCompletion.Arrow (Zv B) U W) (b : Fˣ) (hb : f.a = ιv b)
    {v w t u : Fˣ} (hv : ιv v / ιv t ∈ L.toSubgroup) (hw : ιv w / ιv u ∈ L.toSubgroup)
    (k : Local (translateTest v U) (translateTest w W))
    (ha : k.a = ιv v * f.a / ιv w) (hφ : k.φ = f.φ) (ht : t * b / u ∈ N)
    (x : (Z.alg (translateTest v U)).obj) :
    toOriginal Z Y e W w u hw (Z.pull k x) =
      Y.pull f (toOriginal Z Y e U v t hv x) := by
  let f' : Full U W := ⟨f.a, Subgroup.mem_top _, f.φ, f.coeff, f.point⟩
  have hk : ιv t * f'.a / ιv u = ιv (t * b / u) := by
    rw [map_div, map_mul, ← hb]
  have hL : ιv t * f'.a / ιv u ∈ L.toSubgroup := hk.symm ▸ hN ht
  let a := translated f' t u hL
  let d : LocalCompletion.Arrow (Zv B) (translateTest t U) (translateTest u W) :=
    translated f' t u (show ιv t * f'.a / ιv u ∈ D.denseScalars from ⟨_, hk.symm⟩)
  rw [toOriginal_apply, toOriginal_apply, adjust_square Z f' hv hw k ha hφ hL]
  exact (congrArg (Y.pull (forget W u)) (he a d _ ht hk hk rfl _)).trans
    (forget_square Y f d rfl rfl _)

-- Choose a discrete representative of the parameter and compensate for it
-- on each sheet. For an arrow of label b the discrepancy is in N.
private def representative (N : Subgroup Fˣ) (d : Fˣ ⧸ N) : Fˣ :=
  (QuotientGroup.mk_surjective d).choose

private theorem rep_mk (N : Subgroup Fˣ) (d : Fˣ ⧸ N) :
    QuotientGroup.mk (representative N d) = d :=
  (QuotientGroup.mk_surjective d).choose_spec

private theorem correction_mem (d : Fˣ ⧸ N) (r b : Fˣ) :
    (representative N (QuotientGroup.mk b * d))⁻¹ * r * b /
      ((representative N d)⁻¹ * r) ∈ N := by
  rw [← QuotientGroup.eq_iff_div_mem, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, rep_mk, rep_mk,
    mul_inv_rev, mul_right_comm _ _ (QuotientGroup.mk b), inv_mul_cancel_right]

private theorem adjust_mem (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹)
    (q : (Fˣ ⧸ N) →* I) (hq : ∀ b, q (QuotientGroup.mk b) = QuotientGroup.mk (ιv b))
    (d : Fˣ ⧸ N) (r : I) :
    ιv (s (q d * r)) / ιv ((representative N d)⁻¹ * s r) ∈ L.toSubgroup := by
  rw [← QuotientGroup.eq_iff_div_mem, hs, map_mul, map_inv, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, hs, ← hq (representative N d), rep_mk, mul_inv]

private def identify (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹)
    (q : (Fˣ ⧸ N) →* I) (hq : ∀ b, q (QuotientGroup.mk b) = QuotientGroup.mk (ιv b))
    (d : Fˣ ⧸ N) (U : Test) :
    ((inducedCover Z s hs).alg U).obj ≃ₐ[U.test.carrier] (I → (Y.alg U).obj) :=
  (AlgEquiv.piCongrLeft' U.test.carrier (fun r : I ↦ (entry Z s U r).obj)
    (Equiv.mulLeft (q d)).symm).trans <| AlgEquiv.piCongrRight fun r ↦
      toOriginal Z Y e U (s (q d * r)) _ (adjust_mem s N hs q hq d r)

private theorem identify_pull (hs : ∀ r, (QuotientGroup.mk (ιv (s r)) : I) = r⁻¹)
    (q : (Fˣ ⧸ N) →* I) (hq : ∀ b, q (QuotientGroup.mk b) = QuotientGroup.mk (ιv b))
    (hN : N ≤ L.toSubgroup.comap ιv) (he : Agrees Z Y e N)
    {U W : Test} (f : LocalCompletion.Arrow (Zv B) U W) (b : Fˣ) (hb : f.a = ιv b)
    (d : Fˣ ⧸ N) (x : ((inducedCover Z s hs).alg U).obj) (r : I) :
    identify Z s Y e N hs q hq d W ((inducedCover Z s hs).pull ((denseMap B).onArrow f) x) r =
      Y.pull f (identify Z s Y e N hs q hq (QuotientGroup.mk b * d) U x r) := by
  let f' := (denseMap B).onArrow f
  let t := q (QuotientGroup.mk b * d) * r
  let u := q d * r
  have hk : ιv (s t) * f'.a / ιv (s u) ∈ L.toSubgroup := by
    have ht : t = QuotientGroup.mk f'.a * u := by
      dsimp only [t, u, f', Map.onArrow]
      rw [map_mul, hq, hb, mul_assoc]
    rw [ht]
    exact entry_allowed s hs f' u
  let k := translated f' (s t) (s u) hk
  have hp := pull_at Z s hs f' u t k rfl rfl x
  exact (congrArg (toOriginal Z Y e W _ _ (adjust_mem s N hs q hq d r)) hp).trans
    (change_sheet Z Y e N hN he f b hb (adjust_mem s N hs q hq _ r)
      (adjust_mem s N hs q hq d r) k rfl rfl (correction_mem N d (s r) b) (x t))

/-- Paper: Complete proof of Theorem IV.1.8.1.1, pp. 399–400. Induce an
equivariant cover for L to a continuous cover for all scalars. After
restriction to global arrows, changing the sheet numbering by a finite
global parameter identifies pullback with componentwise pullback on Y. -/
theorem exists_induced (hN : N ≤ L.toSubgroup.comap ιv) (he : Agrees Z Y e N) :
    ∃ (T : Cover M ⟨B, ⊤⟩) (w : (Fˣ ⧸ N) → ∀ U : Test,
        (T.alg U).obj ≃ₐ[U.test.carrier] (I → (Y.alg U).obj)),
      ∀ {U W : Test} (f : LocalCompletion.Arrow (Zv B) U W) (b : Fˣ), f.a = ιv b →
        ∀ d x r, w d W (T.pull ((denseMap B).onArrow f) x) r =
          Y.pull f (w (QuotientGroup.mk b * d) U x r) := by
  have : DiscreteTopology (I) := QuotientGroup.discreteTopology L.isOpen'
  have hd : DenseRange (QuotientGroup.mk ∘ ιv : Fˣ → I) :=
    QuotientGroup.mk_surjective.denseRange.comp D.density.1 QuotientGroup.continuous_mk
  have hs (r : I) : ∃ t, QuotientGroup.mk (ιv t) = r⁻¹ := by
    have ht : r⁻¹ ∈ closure (Set.range (QuotientGroup.mk ∘ ιv : Fˣ → I)) := hd _
    rw [closure_discrete] at ht
    exact ht
  choose s hs using hs
  let q := QuotientGroup.map N L.toSubgroup ιv hN
  have hq (b : Fˣ) : q (QuotientGroup.mk b) = QuotientGroup.mk (ιv b) := rfl
  exact ⟨inducedCover Z s hs, identify Z s Y e N hs q hq,
    fun f b hb ↦ identify_pull Z s Y e N hs q hq hN he f b hb⟩

end

end Masullo.PartIV.Chapter1.IntermediateQuotient.Induction
