module

public import Masullo.GeneralBases.Sec5
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Independence

/-!
# The affine crystalline nerve of a mixed chart

Complete II.3.5.2.1–2, pp. 187–189, and GB Proposition 5.2.1, pp. 28–29.
The base order is fixed. The second order at GB index `m` is `m + 1`.
The base ideal maps to zero on the closed chart, so the compatible envelope
of the tensor presentation agrees with the ordinary relative envelope.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisNerve

open CategoryTheory Limits Opposite Crystalline DividedPowers AffineCris
open Masullo.PartII.Chapter2 SpecialDiagonal

universe u

local notation "Idx" => SimplexCategory × ℕᵒᵖ

section Envelopes

variable {B : DividedPowerRing.{u}} {P T : Type u} [CommRing P] [CommRing T]
  {c : B →+* P} {J : Ideal P}

private theorem extPD {hJ : B.ideal.map c ≤ J}
    (E : DividedPowerEnvelope B c J hJ) {D : DividedPowerRing.{u}}
    {p q : E.object →+* D}
    (hp : E.object.dividedPowers.IsDPMorphism D.dividedPowers p)
    (hq : E.object.dividedPowers.IsDPMorphism D.dividedPowers q)
    (h : p.comp E.algebraMap.toRingHom = q.comp E.algebraMap.toRingHom) : p = q := by
  refine congrArg DPMorphism.toRingHom (envelopeHom_ext E D (.mk' hp) (.mk' hq) ?_ h)
  have hs : p.comp E.structureMap.toRingHom = q.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  exact DPMorphism.ext (funext (RingHom.congr_fun hs))

private theorem compatiblePD {D : DividedPowerRing.{u}} {f : B →+* D}
    (h : B.dividedPowers.IsDPMorphism D.dividedPowers f) :
    DividedPowerRing.IsCompatible B D f := by
  have he : D.ideal + B.ideal.map f = D.ideal := by
    rw [Ideal.add_eq_sup, sup_eq_left.mpr h.ideal_comp]
  unfold DividedPowerRing.IsCompatible
  rw [he]
  exact ⟨D.dividedPowers, h, (DPMorphism.id _).isDPMorphism⟩

private theorem liftPD {hJ : B.ideal.map c ≤ J}
    (E : DividedPowerEnvelope B c J hJ) {D : DividedPowerRing.{u}} (b : P →+* D)
    (hb : J.map b ≤ D.ideal) (hc : DividedPowerRing.IsCompatible B D (b.comp c)) :
    ∃ f : DPMorphism E.object.dividedPowers D.dividedPowers,
      f.toRingHom.comp E.algebraMap.toRingHom = b := by
  have hi : B.ideal.map (b.comp c) ≤ D.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono hJ).trans hb
  obtain ⟨δ, hd, hD⟩ := hc
  let a : DPMorphism B.dividedPowers D.dividedPowers :=
    ⟨b.comp c, hi, fun x hx => (hD.dpow_comp (b (c x))
      (hi (Ideal.mem_map_of_mem _ hx))).symm.trans (hd.dpow_comp x hx)⟩
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom c hJ) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  refine ⟨((E.homEquiv D a).symm t).val, ?_⟩
  have h := congrArg Subtype.val ((E.homEquiv D a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem comparePD {hJ : B.ideal.map c ≤ J}
    (E : DividedPowerEnvelope B c J hJ) {d : B →+* T} {K : Ideal T} (e : P ≃+* T)
    (he : e.toRingHom.comp c = d) (hk : ∀ x, e x ∈ K ↔ x ∈ J) (k : ℕ) :
    let F := compatibleEnvelope B d K
    ∃ r : E.object ≃+* F.object,
      E.object.dividedPowers.IsDPMorphism F.object.dividedPowers r.toRingHom ∧
      (∀ x, r (E.algebraMap.toRingHom x) = F.map (e x)) ∧
      order F.object k = (order E.object k).map r.toRingHom := by
  intro F
  have h₁ : J.map (F.map.comp e.toRingHom) ≤ F.object.ideal :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => F.carries (Ideal.mem_map_of_mem _ ((hk x).mpr hx))
  obtain ⟨p, hp⟩ := liftPD E _ h₁ (by rw [RingHom.comp_assoc, he]; exact F.compat)
  let b := E.algebraMap.toRingHom.comp e.symm.toRingHom
  have h₂ : K.map b ≤ E.object.ideal := Ideal.map_le_iff_le_comap.mpr fun y hy =>
    E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ ((hk (e.symm y)).mp
      (by rw [e.apply_symm_apply]; exact hy)))
  have hb : b.comp d = E.structureMap.toRingHom := by
    rw [← he, ← E.algebraMap_comp]
    exact RingHom.ext fun x => congrArg E.algebraMap.toRingHom (e.symm_apply_apply (c x))
  let U : CompatibleTarget B d K :=
    ⟨E.object, b, h₂, by rw [hb]; exact compatiblePD E.structureMap.isDPMorphism⟩
  obtain ⟨q, ⟨hq, hqd⟩, _⟩ := compatibleEnvelope_isCompatibleEnvelope B d K U
  have pq : p.toRingHom.comp q = RingHom.id F.object := by
    apply (compatibleEnvelope_isCompatibleEnvelope B d K F).unique
    · refine ⟨?_, p.isDPMorphism.comp _ hqd⟩
      rw [RingHom.comp_assoc, hq]
      exact RingHom.ext fun x => (RingHom.congr_fun hp (e.symm x)).trans
        (congrArg F.map (e.apply_symm_apply x))
    · exact ⟨rfl, (DPMorphism.id _).isDPMorphism⟩
  have qp : q.comp p.toRingHom = RingHom.id E.object := by
    refine extPD E (hqd.comp _ p.isDPMorphism) (DPMorphism.id _).isDPMorphism ?_
    rw [RingHom.comp_assoc, hp]
    exact RingHom.ext fun x => (RingHom.congr_fun hq (e x)).trans
      (congrArg E.algebraMap.toRingHom (e.symm_apply_apply x))
  refine ⟨RingEquiv.ofRingHom _ _ pq qp, p.isDPMorphism, RingHom.congr_fun hp,
    le_antisymm ?_ (order_map_le p k)⟩
  have h := Ideal.map_mono (f := p.toRingHom) (order_map_le (.mk' hqd) k)
  change ((order F.object k).map q).map p.toRingHom ≤ _ at h
  rwa [Ideal.map_map, pq, Ideal.map_id] at h

end Envelopes

section Powers

open scoped PiTensorProduct

variable {B : DividedPowerRing.{u}} (S : CrisBase B) {σ : Type u}
  (π : MvPolynomial σ B →ₐ[B] S.R)

local notation "Pow(" k ")" => PiTensorProduct B (fun _ : Fin (k+1) => MvPolynomial σ B)
local notation "single(" j ")" => PiTensorProduct.singleAlgHom (R := B)
  (A := fun _ => MvPolynomial σ B) j

private theorem blocks (k : ℕ) :
    ∃ e : MvPolynomial (Fin (k+1) × σ) B ≃ₐ[B] Pow(k),
      ∀ j v, e (MvPolynomial.X (j, v)) = single(j) (MvPolynomial.X v) := by
  let R := MvPolynomial (Fin (k+1) × σ) B
  let f (j : Fin (k+1)) : MvPolynomial σ B →ₐ[B] R := MvPolynomial.rename (Prod.mk j)
  let m := (MultilinearMap.mkPiAlgebra B (Fin (k+1)) R).compLinearMap
    (fun j => (f j).toLinearMap)
  have hm (x : Fin (k+1) → MvPolynomial σ B) : m x = ∏ j, f j (x j) := rfl
  let a := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y => by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  have ha (j : Fin (k+1)) : a.comp single(j) = f j := by
    apply AlgHom.ext
    intro x
    change PiTensorProduct.lift m (PiTensorProduct.tprod B (MonoidHom.mulSingle _ j x)) = f j x
    rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single j]
    · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    · intro l _ hl
      rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hl, map_one]
    · exact fun h => (h (Finset.mem_univ j)).elim
  let b : R →ₐ[B] Pow(k) := MvPolynomial.aeval fun z => single(z.1) (MvPolynomial.X z.2)
  have hb (j : Fin (k+1)) (v : σ) : b (MvPolynomial.X (j,v)) = single(j) (MvPolynomial.X v) :=
    MvPolynomial.aeval_X _ _
  have h (j : Fin (k+1)) : b.comp (f j) = single(j) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    exact (congrArg b (MvPolynomial.rename_X (Prod.mk j) v)).trans (hb j v)
  refine ⟨AlgEquiv.ofAlgHom b a ?_ ?_, hb⟩
  · refine PiTensorProduct.algHom_ext fun j => ?_
    rw [AlgHom.comp_assoc, ha, h]
    rfl
  · refine MvPolynomial.algHom_ext fun ⟨j,v⟩ => ?_
    exact (congrArg a (hb j v)).trans ((AlgHom.congr_fun (ha j) _).trans
      (MvPolynomial.rename_X _ _))

variable [Finite σ] [Algebra.FiniteType B S.R]

private theorem comparePower (hπ : Function.Surjective π) (i : Idx)
    (v : MvPolynomial (Fin (i.1.len+1) × σ) B →+* S.R)
    (hc : ∀ x, v (MvPolynomial.C x) = algebraMap B S.R x)
    (hx : ∀ j w, v (MvPolynomial.X (j,w)) = π (MvPolynomial.X w))
    {hJ : B.ideal.map MvPolynomial.C ≤ RingHom.ker v}
    (E : DividedPowerEnvelope B MvPolynomial.C (RingHom.ker v) hJ) :
    let N := ((nerve S π hπ).obj i).unop.thickening
    let q := Ideal.Quotient.mk (order E.object (i.2.unop+1))
    ∃ e : (E.object ⧸ order E.object (i.2.unop+1)) ≃+* N.B,
      E.object.dividedPowers.IsDPMorphism N.B.dividedPowers (e.toRingHom.comp q) ∧
      (∀ x, e (q (E.structureMap.toRingHom x)) = algebraMap B N.B x) ∧
      ∀ j w, e (q (E.algebraMap.toRingHom (MvPolynomial.X (j,w)))) =
        nerveFactor S π hπ i j (MvPolynomial.X w) := by
  intro N q
  obtain ⟨a, ha⟩ := blocks (B := B) (σ := σ) i.1.len
  let t := tensorAugmentation S π i.1.len
  have ht : t.toRingHom.comp a.toAlgHom.toRingHom = v := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun ⟨j,w⟩ => ?_)
    · exact ((t.comp a.toAlgHom).commutes r).trans (hc r).symm
    · exact (congrArg t (ha j w)).trans ((AlgHom.congr_fun
        ((exists_tensorAugmentation S π i.1.len).exists.choose_spec j) _).trans (hx j w).symm)
  let d := algebraMap B Pow(i.1.len)
  let J := RingHom.ker t.toRingHom
  let F := compatibleEnvelope B d J
  obtain ⟨r, hr, hrp, hro⟩ := comparePD E (d := d) (K := J) a.toRingEquiv
    (RingHom.ext a.commutes) (fun x => by
      exact (show t (a x) = 0 ↔ v x = 0 from iff_of_eq (congrArg (· = 0)
        (RingHom.congr_fun ht x)))) (i.2.unop+1)
  let l := nerveIsoLevel S π hπ i
  let s := RingEquiv.ofRingHom l.inv.hom.toRingHom l.hom.hom.toRingHom
    (congrArg (fun f => Cris.Hom.hom f |>.toRingHom) l.hom_inv_id)
    (congrArg (fun f => Cris.Hom.hom f |>.toRingHom) l.inv_hom_id)
  let p := Ideal.Quotient.mk (order F.object (i.2.unop+1))
  let e := (Ideal.quotientEquiv _ _ r hro).trans s
  have he (x : E.object) : e (q x) = l.inv.hom (p (r x)) := rfl
  refine ⟨e, ?_, fun x => ?_, fun j w => ?_⟩
  · have h := truncatedCompatibleEnvelope_isDPMorphism B d J
      ⟨(i.2.unop+1).factorial, Nat.factorial_pos _⟩ ⟨i.2.unop+1, Nat.zero_lt_succ _⟩
    exact l.inv.pd.comp _ (h.comp _ hr)
  · rw [he, ← E.algebraMap_comp, RingHom.comp_apply, hrp]
    exact (congrArg (fun z => l.inv.hom (p (F.map z))) (a.commutes x)).trans
      (l.inv.hom.commutes x)
  · rw [he, hrp]
    exact congrArg (fun z => l.inv.hom (p (F.map z))) (ha j w)

end Powers

open AlgebraicGeometry

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+)

local notation "Dn" => truncation (baseEnvelope M.base a.len) n
local notation "Poly" => MvPolynomial M.fibre.V Dn

section Base

private theorem extendsZero {B : DividedPowerRing.{u}} {R : Type u} [CommRing R]
    (v : B →+* R) (h : B.ideal ≤ RingHom.ker v) : B.dividedPowers.Extends v := by
  change ∃ δ : DividedPowers (B.ideal.map v), B.dividedPowers.IsDPMorphism δ v
  rw [(Ideal.map_eq_bot_iff_le_ker v).mpr h]
  exact ⟨_, (dpMorphismToBot B.dividedPowers v h).isDPMorphism⟩

/-- Paper: Complete II.3.5.2.2, p. 189. The affine crystalline base of the chart,
with scalars through the reduction to the functions of the base chart. -/
@[expose] def base : CrisBase Dn where
  R := M.functions
  alg := ((fibreFunctions M).comp (truncReduction M.base a.len n)).toAlgebra
  extends_pd := by
    exact extendsZero (B := Dn) ((fibreFunctions M).comp (truncReduction M.base a.len n))
      fun _ hx => RingHom.mem_ker.mpr ((congrArg (fibreFunctions M) (RingHom.mem_ker.mp
      ((ker_chartReduction M.base a.len n).ge hx))).trans (map_zero _))

/-- Paper: Complete II.3.5.2.2, p. 189. The presentation by one copy of the labels of W. -/
@[expose] def present : Poly →ₐ[Dn] (base M a n).R :=
  MvPolynomial.aeval (fun w => w.val)

theorem present_X (w : M.fibre.V) : present M a n (MvPolynomial.X w) = w.val :=
  MvPolynomial.aeval_X _ _

theorem present_surjective : Function.Surjective (present M a n) := by
  have h : (present M a n).toRingHom.comp
      (MvPolynomial.rename (R := Dn) (fun z : M.fibre.Variables 0 => z.2)).toRingHom =
      chartEvaluation M a.len 0 n := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun z => ?_)
    · exact (congrArg (present M a n) (MvPolynomial.rename_C _ c)).trans
        (((present M a n).commutes c).trans (chartEvaluation_base M a.len 0 n c).symm)
    · exact (congrArg (present M a n) (MvPolynomial.rename_X _ z)).trans
        ((present_X M a n z.2).trans (chartEvaluation_X M a.len 0 n z).symm)
  intro x
  obtain ⟨y, hy⟩ := chartEvaluation_surjective M a.len 0 n x
  exact ⟨_, (RingHom.congr_fun h y).trans hy⟩

theorem finiteType : Algebra.FiniteType Dn (base M a n).R :=
  Algebra.FiniteType.of_surjective (present M a n) (present_surjective M a n)

end Base

attribute [local instance] finiteType

/-- The affine crystalline presentation nerve, including its tower of precisions. -/
@[expose] def site : Idx ⥤ (AffineCris (base M a n))ᵒᵖ :=
  nerve (base M a n) (present M a n) (present_surjective M a n)

local notation "rel(" i ")" => chartRelativeEnvelope M a.len (SimplexCategory.len (Prod.fst i)) n
local notation "target(" i ")" => AffineCris.thickening (Opposite.unop (Functor.obj (site M a n) i))
local notation "prec(" i ")" => (Subtype.mk ((Opposite.unop (Prod.snd i))+1) (Nat.zero_lt_succ _) : ℕ+)
local notation "φ(" i ")" => baseToMixedEnvelope M a.len (SimplexCategory.len (Prod.fst i))
local notation "joint(" i ")" =>
  mixedEnvelope M a.len (SimplexCategory.len (Prod.fst i)) ⧸ mixedOrderIdeal φ(i) n prec(i)
local notation "mk(" i ")" =>
  Ideal.Quotient.mk (order (DividedPowerEnvelope.object rel(i)) ((Opposite.unop (Prod.snd i))+1))
local notation "vertex(" i ")" => nerveFactor (base M a n) (present M a n)
  (present_surjective M a n) i

section Finite

private theorem power (i : Idx) :
    ∃ e : ((rel(i)).object ⧸ order (rel(i)).object (i.2.unop+1)) ≃+* (target(i)).B,
      (rel(i)).object.dividedPowers.IsDPMorphism (target(i)).B.dividedPowers
        (e.toRingHom.comp mk(i)) ∧
      (∀ x, e (mk(i) ((rel(i)).structureMap.toRingHom x)) = algebraMap Dn (target(i)).B x) ∧
      ∀ j w, e (mk(i) ((rel(i)).algebraMap.toRingHom (MvPolynomial.X (j,w)))) =
        vertex(i) j (MvPolynomial.X w) :=
  comparePower (base M a n) (present M a n) (present_surjective M a n) i
    (chartEvaluation M a.len i.1.len n) (chartEvaluation_base M a.len i.1.len n)
    (fun j w => (chartEvaluation_X M a.len i.1.len n (j,w)).trans (present_X M a n w).symm)
    (rel(i))

/-- Paper: Complete II.3.5.2.2, p. 189. The two-order quotient is the ambient ring
of the corresponding object in the GB nerve. -/
def levelEquiv (i : Idx) : joint(i) ≃+* (target(i)).B :=
  (doubleQuotient φ(i) n prec(i)).symm.trans (power M a n i).choose

/-- Projection from the relative envelope to the two-order quotient. -/
@[expose] def project (i : Idx) : (rel(i)).object →+* joint(i) :=
  (doubleQuotient φ(i) n prec(i)).toRingHom.comp mk(i)

theorem project_mk (i : Idx) (x : mixedEnvelope M a.len i.1.len) :
    project M a n i (Ideal.Quotient.mk (baseIdeal φ(i) n) x) =
      Ideal.Quotient.mk (mixedOrderIdeal φ(i) n prec(i)) x := by rfl

private theorem level_project (i : Idx) (x : (rel(i)).object) :
    levelEquiv M a n i (project M a n i x) = (power M a n i).choose (mk(i) x) :=
  congrArg (power M a n i).choose ((doubleQuotient φ(i) n prec(i)).symm_apply_apply (mk(i) x))

theorem levelEquiv_base (i : Idx) (x : Dn) :
    levelEquiv M a n i (project M a n i ((rel(i)).structureMap.toRingHom x)) =
      algebraMap Dn (target(i)).B x :=
  (level_project M a n i _).trans ((power M a n i).choose_spec.2.1 x)

theorem levelEquiv_X (i : Idx) (j : Fin (i.1.len+1)) (w : M.fibre.V) :
    levelEquiv M a n i (project M a n i
        ((rel(i)).algebraMap.toRingHom (MvPolynomial.X (j,w)))) =
      vertex(i) j (MvPolynomial.X w) :=
  (level_project M a n i _).trans ((power M a n i).choose_spec.2.2 j w)

theorem levelEquiv_pd (i : Idx) :
    (rel(i)).object.dividedPowers.IsDPMorphism (target(i)).B.dividedPowers
      ((levelEquiv M a n i).toRingHom.comp (project M a n i)) := by
  have h : (levelEquiv M a n i).toRingHom.comp (project M a n i) =
      (power M a n i).choose.toRingHom.comp mk(i) := RingHom.ext (level_project M a n i)
  rw [h]
  exact (power M a n i).choose_spec.1

end Finite

section Naturality

variable {M} {M₁ : MixedChart g f} {i j : Idx}

/-- The comparison commutes with an arbitrary substitution and decrease in
precision whenever the map on thickenings respects scalars and labelled factors. -/
theorem levelEquiv_change (s : M ⟶ M₁) (θ : i.1 ⟶ j.1) (hk : prec(j) ≤ prec(i))
    (p : (target(i)).B →+* ((site M₁ a n).obj j).unop.thickening.B)
    (hp : (target(i)).B.dividedPowers.IsDPMorphism
      ((site M₁ a n).obj j).unop.thickening.B.dividedPowers p)
    (hc : ∀ x : Dn, p (algebraMap Dn (target(i)).B x) =
      algebraMap (truncation (baseEnvelope M₁.base a.len) n)
        ((site M₁ a n).obj j).unop.thickening.B
        (((chartChange s (𝟙 a) θ).truncationMap (le_refl n)).toRingHom x))
    (hx : ∀ l (w : M.fibre.V), p (vertex(i) l (MvPolynomial.X w)) =
      nerveFactor (base M₁ a n) (present M₁ a n) (present_surjective M₁ a n) j
        (θ.toOrderHom l) (MvPolynomial.X ⟨s.pull w.val, s.labels _ w.property⟩))
    (x : joint(i)) :
    p (levelEquiv M a n i x) =
      levelEquiv M₁ a n j ((chartChange s (𝟙 a) θ).twoOrderMap (le_refl n) hk x) := by
  let c := chartChange s (𝟙 a) θ
  let E := rel(i)
  let F := chartRelativeEnvelope M₁ a.len j.1.len n
  let u := (levelEquiv M a n i).toRingHom.comp (project M a n i)
  let v := (levelEquiv M₁ a n j).toRingHom.comp (project M₁ a n j)
  let r := c.relativeMap (le_refl n)
  have h : p.comp u = v.comp r.toRingHom := by
    refine extPD E (hp.comp _ (levelEquiv_pd M a n i))
      ((levelEquiv_pd M₁ a n j).comp _ r.isDPMorphism) ?_
    refine MvPolynomial.ringHom_ext (fun y => ?_) (fun ⟨l,w⟩ => ?_)
    · have hs : r.toRingHom (E.structureMap.toRingHom y) =
          F.structureMap.toRingHom ((c.truncationMap (le_refl n)).toRingHom y) := by
        dsimp only [E, F]
        rw [chartRelativeEnvelope_structureMap, chartRelativeEnvelope_structureMap]
        exact RingHom.congr_fun (congrArg DPMorphism.toRingHom (c.relativeMap_structure
          (le_refl n))) y
      have hy := RingHom.congr_fun E.algebraMap_comp y
      exact (congrArg (p.comp u) hy).trans ((congrArg p (levelEquiv_base M a n i y)).trans
        ((hc y).trans (((congrArg (v.comp r.toRingHom) hy).trans
          ((congrArg v hs).trans (levelEquiv_base M₁ a n j _))).symm)))
    · have hz := chartRelativeEnvelope_natural s (𝟙 a) θ (le_refl n)
        (MvPolynomial.X (l,w))
      erw [MvPolynomial.map_X, MvPolynomial.rename_X] at hz
      exact (congrArg p (levelEquiv_X M a n i l w)).trans ((hx l w).trans
        ((congrArg v hz).trans (levelEquiv_X M₁ a n j _ _)).symm)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun h (Ideal.Quotient.mk (baseIdeal φ(i) n) y)

end Naturality

section Diagram

/-- Hold the base chart, base simplex and base order fixed in the joint diagram. -/
@[expose] def indices :
    Idx ⥤ ((MixedChart g f × SimplexCategory) × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ where
  obj i := (((M,a), i.1), OrderDual.toDual (n, prec(i)))
  map {i j} t := (((𝟙 M, 𝟙 a), t.1), homOfLE
    (show (n, prec(j)) ≤ (n, prec(i)) from
      ⟨le_rfl, Nat.succPNat_le_succPNat.mpr (leOfHom t.2.unop)⟩))
  map_id _ := Prod.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := Prod.hom_ext
    (Prod.hom_ext (Prod.hom_ext (Category.id_comp _).symm (Category.id_comp _).symm) rfl)
    (Subsingleton.elim _ _)

/-- The actual diagram of two-order quotient rings on a chart. -/
@[expose] def rings : Idx ⥤ CommRingCat.{u} :=
  indices M a n ⋙ chartTwoOrders g f

theorem levelEquiv_natural {i j : Idx} (t : i ⟶ j) (x : joint(i)) :
    ((site M a n).map t).unop.ring (levelEquiv M a n i x) =
      levelEquiv M a n j (((rings M a n).map t).hom x) := by
  refine levelEquiv_change (i := i) (j := j) a n (𝟙 M) t.1
    (Nat.succPNat_le_succPNat.mpr (leOfHom t.2.unop)) _
    ((site M a n).map t).unop.pd (fun c => ?_) (fun l w => ?_) x
  · rw [chartChange_truncationMap, show MixedChart.Hom.base (𝟙 M) = 𝟙 M.base from rfl, baseTruncationMap_id]
    exact ((site M a n).map t).unop.ring.commutes c
  · exact RingHom.congr_fun (nerveFactor_map (base M a n) (present M a n)
      (present_surjective M a n) t l) (MvPolynomial.X w)

/-- Paper: Complete II.3.5.2.2, p. 189, GB Proposition 5.2.1, p. 28.
The identification with the structure presheaf includes all simplex operators
and every transition in the factorial order. -/
@[expose] def ringsIso : rings M a n ≅ site M a n ⋙ structurePresheaf (base M a n) :=
  NatIso.ofComponents (fun i => (levelEquiv M a n i).toCommRingCatIso)
    (fun t => CommRingCat.hom_ext (RingHom.ext fun x => (levelEquiv_natural M a n t x).symm))

end Diagram

section Modules

attribute [local instance] ModuleCat.hasLimitsOfShape

/-- Scalar action on the joint quotient, induced by the original map D → L. -/
@[expose] def scalars (i : Idx) : Dn →+* (rings M a n).obj i :=
  (project M a n i).comp (rel(i)).structureMap.toRingHom

theorem scalars_mk (i : Idx) (x : baseEnvelope M.base a.len) :
    scalars M a n i (Ideal.Quotient.mk (order (baseEnvelope M.base a.len) n) x) =
      Ideal.Quotient.mk (mixedOrderIdeal φ(i) n prec(i)) ((φ(i)).toRingHom x) := by
  unfold scalars
  rw [chartRelativeEnvelope_structureMap]
  rfl

theorem scalars_natural {i j : Idx} (t : i ⟶ j) (x : Dn) :
    ((rings M a n).map t).hom (scalars M a n i x) = scalars M a n j x := by
  apply (levelEquiv M a n j).injective
  exact (levelEquiv_natural M a n t _).symm.trans
    ((congrArg ((site M a n).map t).unop.ring (levelEquiv_base M a n i x)).trans
      ((((site M a n).map t).unop.ring.commutes x).trans (levelEquiv_base M a n j x).symm))

/-- The joint quotient diagram in the coefficient universe of GB §5. -/
@[expose] def modules : Idx ⥤ ModuleCat.{u+1} Dn where
  obj i :=
    letI := (scalars M a n i).toAlgebra
    ModuleCat.of Dn (ULift.{u+1} ((rings M a n).obj i))
  map {i j} t :=
    letI := (scalars M a n i).toAlgebra
    letI := (scalars M a n j).toAlgebra
    let h : (rings M a n).obj i →ₐ[Dn] (rings M a n).obj j :=
      { __ := ((rings M a n).map t).hom
        commutes' := scalars_natural M a n t }
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
      (h.toLinearMap.comp ULift.moduleEquiv.toLinearMap))
  map_id i :=
    letI := (scalars M a n i).toAlgebra
    ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext
    (ConcreteCategory.congr_hom ((rings M a n).map_id i) x.down))
  map_comp {i _j k} t s :=
    letI := (scalars M a n i).toAlgebra
    letI := (scalars M a n k).toAlgebra
    ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext
    (ConcreteCategory.congr_hom ((rings M a n).map_comp t s) x.down))

/-- Structure crystal sections on all finite nerve objects. -/
@[expose] def sections : Idx ⥤ ModuleCat.{u+1} Dn :=
  (evaluate (site M a n)).obj (structureModule (base M a n)).sheaf

private def component (i : Idx) : (modules M a n).obj i ≅ (sections M a n).obj i := by
  letI := (scalars M a n i).toAlgebra
  let e : (rings M a n).obj i ≃ₐ[Dn] (target(i)).B :=
    AlgEquiv.ofCommutes (levelEquiv M a n i) (levelEquiv_base M a n i)
  let l : ULift.{u+1} ((rings M a n).obj i) ≃ₗ[Dn] ULift.{u+1} (target(i)).B :=
    ULift.moduleEquiv ≪≫ₗ e.toLinearEquiv ≪≫ₗ ULift.moduleEquiv.symm
  exact l.toModuleIso

/-- Paper: Complete II.3.5.2.2, p. 189. The two-order diagram as modules
over the truncated base identifies with evaluation of the structure crystal. -/
def sectionsIso : modules M a n ≅ sections M a n :=
  NatIso.ofComponents (component M a n) fun t =>
    ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext (levelEquiv_natural M a n t x.down).symm)

/-- In the larger coefficient universe the comparison acts by the ring
equivalence on the underlying quotient classes. -/
theorem sectionsIso_apply (i : Idx) (x : joint(i)) :
    ((sectionsIso M a n).hom.app i (ULift.up x)).down = levelEquiv M a n i x := by rfl

/-- Paper: GB Proposition 5.2.1, pp. 28–29. The cosimplicial comparison after
taking the inverse limit over all positive mixed orders. -/
@[expose] def completedIso :
    Functor.curry.obj (modules M a n) ⋙ lim ≅ Functor.curry.obj (sections M a n) ⋙ lim :=
  Functor.isoWhiskerRight (Functor.curry.mapIso (sectionsIso M a n)) _

/-- The comparison of the actual alternating coface complexes. -/
@[expose] def complexIso :
    (cechAlexander (ModuleCat.{u+1} Dn)).obj (modules M a n) ≅
      (cechAlexander (ModuleCat.{u+1} Dn)).obj (sections M a n) :=
  (cechAlexander (ModuleCat.{u+1} Dn)).mapIso (sectionsIso M a n)

end Modules

section Derived

attribute [local instance] ModuleCat.hasLimitsOfShape

private theorem transfer {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D)
    {U V W T : C} (α : V ≅ W) (c : W ⟶ T) (r : U ⟶ T)
    (h : ∃! e : Q.obj U ≅ Q.obj W, e.hom ≫ Q.map c = Q.map r) :
    ∃! e : Q.obj U ≅ Q.obj V, e.hom ≫ Q.map (α.hom ≫ c) = Q.map r := by
  obtain ⟨e, he, hu⟩ := h
  refine ⟨e ≪≫ (Q.mapIso α).symm, ?_, fun z hz => ?_⟩
  · dsimp only
    rw [Iso.trans_hom, Q.map_comp, Category.assoc, ← Category.assoc (Q.mapIso α).symm.hom]
    simpa only [Iso.symm_hom, Functor.mapIso_inv, ← Q.map_comp, Iso.inv_hom_id,
      Q.map_id, Category.id_comp] using he
  · have hz₁ : z ≪≫ Q.mapIso α = e := hu _ (by
      dsimp only
      rw [Iso.trans_hom, Category.assoc]
      exact (congrArg (z.hom ≫ ·) (Q.map_comp _ _).symm).trans hz)
    rw [← hz₁, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- Paper: Complete II.3.5.2.2, p. 189, GB Proposition 5.2.1, pp. 28–29.
On each chart the completed mixed Čech–Alexander complex computes crystalline
sections over the truncated base. The equation characterizes the comparison
by the resolution augmentation and the restriction of crystalline sections. -/
theorem comparison (I : InjectiveResolution (structureModule (base M a n)).sheaf) :
    letI := HasDerivedCategory.standard (ModuleCat.{u+1} Dn)
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u+1} Dn) ⋙ DerivedCategory.Q
    let E := evaluate (site M a n)
    let K := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let c := ordinaryEdge (site M a n) I
    let r := sectionEdge (derivedSections I) K (restriction (site M a n) I)
    ∃! e : Q.obj (derivedSections I) ≅ Q.obj ((cechAlexander _).obj (modules M a n)),
      e.hom ≫ Q.map ((complexIso M a n).hom ≫ c) = Q.map r := by
  intro Q _ _ c r
  let := HasDerivedCategory.standard (ModuleCat.{u+1} Dn)
  have h := structure_isCrystal (base M a n)
  exact transfer Q (complexIso M a n) c r (chaoticH (present M a n)
    (present_surjective M a n) (structureModule (base M a n)) (fun _ _ t _ => h t)
    (crystal_vanishingLimOne _ _ _ h) I)

end Derived

section Changes

variable {C : Chart g} {W W₁ : Chart (fibreStructure f C)} (τ : W ⟶ W₁)

local notation "pair(" Z ")" => (MixedChart.mk C Z : MixedChart g f)
local notation "B₀" => truncation (baseEnvelope C a.len) n

/-- Restrict the closed chart over the fixed truncated base. -/
@[expose] def closedMap : (base pair(W) a n).R →ₐ[B₀] (base pair(W₁) a n).R :=
  { __ := fibrePull C τ
    commutes' := fun x => RingHom.congr_fun (fibrePull_functions C τ) (truncReduction C a.len n x) }

/-- The substitution on one copy of the polynomial presentation. -/
@[expose] def rename : MvPolynomial W.V B₀ →ₐ[B₀] MvPolynomial W₁.V B₀ :=
  MvPolynomial.rename fun w => ⟨τ.base.left.unop w.val, τ.labels _ w.property⟩

theorem present_rename :
    (present pair(W₁) a n).comp (rename a n τ) =
      (closedMap a n τ).comp (present pair(W) a n) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  exact (congrArg (present pair(W₁) a n) (MvPolynomial.rename_X
    (fun z : W.V => (⟨τ.base.left.unop z.val, τ.labels _ z.property⟩ : W₁.V)) w)).trans
      ((present_X pair(W₁) a n _).trans (congrArg (closedMap a n τ)
        (present_X pair(W) a n w)).symm)

/-- Restriction and enlargement on the joint ring diagram, with no openness
condition on the arrow between étale charts. -/
@[expose] def ringMap : rings pair(W) a n ⟶ rings pair(W₁) a n :=
  Functor.whiskerRight (show indices pair(W) a n ⟶ indices pair(W₁) a n from
    { app := fun i => ((((fibreInclusion f C).map τ, 𝟙 a), 𝟙 i.1), 𝟙 _)
      naturality := by
        intro i j t
        refine Prod.hom_ext (Prod.hom_ext (Prod.hom_ext ?_ rfl) ?_) (Subsingleton.elim _ _)
        · exact (Category.id_comp ((fibreInclusion f C).map τ)).trans (Category.comp_id _).symm
        · exact (Category.comp_id t.1).trans (Category.id_comp t.1).symm })
    (chartTwoOrders g f)

theorem ringMap_scalars (i : Idx) (x : B₀) :
    ((ringMap a n τ).app i).hom (scalars pair(W) a n i x) = scalars pair(W₁) a n i x := by
  let c := chartChange ((fibreInclusion f C).map τ) (𝟙 a) (𝟙 i.1)
  have ht : c.truncationMap (le_refl n) = .id _ := baseTruncationMap_id
  have hs := RingHom.congr_fun (congrArg DPMorphism.toRingHom (c.relativeMap_structure
    (le_refl n))) x
  rw [ht] at hs
  unfold scalars
  rw [chartRelativeEnvelope_structureMap, chartRelativeEnvelope_structureMap]
  refine Eq.trans ?_ (congrArg (project pair(W₁) a n i) hs)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Restriction of the finite module diagram over the truncated base. -/
@[expose] def moduleMap : modules pair(W) a n ⟶ modules pair(W₁) a n where
  app i :=
    letI := (scalars pair(W) a n i).toAlgebra
    letI := (scalars pair(W₁) a n i).toAlgebra
    let p : (rings pair(W) a n).obj i →ₐ[B₀] (rings pair(W₁) a n).obj i :=
      { __ := ((ringMap a n τ).app i).hom
        commutes' := ringMap_scalars a n τ i }
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
      (p.toLinearMap.comp ULift.moduleEquiv.toLinearMap))
  naturality _i _j t := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ULift.ext (ConcreteCategory.congr_hom ((ringMap a n τ).naturality t) x.down))

/-- The corresponding map of structure sections, specified by its values on
the joint quotients. -/
@[expose] def sectionMap : sections pair(W) a n ⟶ sections pair(W₁) a n :=
  (sectionsIso pair(W) a n).inv ≫ moduleMap (W := W) (W₁ := W₁) a n τ ≫ (sectionsIso pair(W₁) a n).hom

attribute [local instance] ModuleCat.hasLimitsOfShape

/-- The complex comparison commutes with restriction and enlargement of labels. -/
theorem complexIso_natural :
    (complexIso pair(W) a n).hom ≫ (cechAlexander _).map (sectionMap (W := W) (W₁ := W₁) a n τ) =
      (cechAlexander _).map (moduleMap (W := W) (W₁ := W₁) a n τ) ≫ (complexIso pair(W₁) a n).hom := by
  unfold complexIso sectionMap
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp,
    Iso.hom_inv_id_assoc]

/-- The map on sections sends every labelled factor to the pulled back
label, even for an étale restriction which is not an open immersion. -/
theorem sectionMap_X (i : Idx) (l : Fin (i.1.len+1)) (w : W.V) :
    letI := finiteType pair(W) a n
    letI := finiteType pair(W₁) a n
    ((sectionMap (W := W) (W₁ := W₁) a n τ).app i (ULift.up
      (nerveFactor (base pair(W) a n) (present pair(W) a n)
        (present_surjective pair(W) a n) i l (MvPolynomial.X w)))).down =
      nerveFactor (base pair(W₁) a n) (present pair(W₁) a n)
        (present_surjective pair(W₁) a n) i l
        (MvPolynomial.X ⟨τ.base.left.unop w.val, τ.labels _ w.property⟩) := by
  let E := chartRelativeEnvelope pair(W) a.len i.1.len n
  let q := project pair(W) a n i
  let q₁ := project pair(W₁) a n i
  let e := levelEquiv pair(W) a n i
  let e₁ := levelEquiv pair(W₁) a n i
  let c := chartChange ((fibreInclusion f C).map τ) (𝟙 a) (𝟙 i.1)
  let u := ((ringMap a n τ).app i).hom
  have hu (z : E.object) : u (q z) = q₁ ((c.relativeMap (le_refl n)).toRingHom z) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  have hz := chartRelativeEnvelope_natural ((fibreInclusion f C).map τ) (𝟙 a) (𝟙 i.1)
    (le_refl n) (MvPolynomial.X (l,w))
  erw [MvPolynomial.map_X, MvPolynomial.rename_X] at hz
  have hx := e.symm_apply_eq.mpr (levelEquiv_X pair(W) a n i l w).symm
  exact (congrArg (fun z => e₁ (u z)) hx).trans ((congrArg e₁ (hu _)).trans
    ((congrArg (fun z => e₁ (q₁ z)) hz).trans (levelEquiv_X pair(W₁) a n i l _)))

/-- Paper: Complete II.3.5.2.2, p. 189. On an open restriction, including a
change of generators over the identity, the map of sections is the restriction
induced by the GB map of presentation nerves. -/
theorem sectionMap_overOpen
    (ho : IsOpenImmersion (Spec.map (CommRingCat.ofHom (closedMap a n τ).toRingHom))) :
    letI := finiteType pair(W) a n
    letI := finiteType pair(W₁) a n
    ∃ t : site pair(W) a n ⟶ site pair(W₁) a n ⋙ (overOpen (closedMap a n τ) ho).op,
      (∀ i l, (t.app i).unop.ring.toRingHom.comp (nerveFactor (base pair(W) a n)
        (present pair(W) a n) (present_surjective pair(W) a n) i l) =
          (nerveFactor (base pair(W₁) a n) (present pair(W₁) a n)
            (present_surjective pair(W₁) a n) i l).comp (rename a n τ).toRingHom) ∧
      ∀ i (x : (sections pair(W) a n).obj i),
        ((sectionMap (W := W) (W₁ := W₁) a n τ).app i x).down = (t.app i).unop.ring x.down := by
  let := finiteType pair(W) a n
  let := finiteType pair(W₁) a n
  obtain ⟨t, ht, _⟩ := nerve_change (base pair(W) a n) (present pair(W) a n)
    (present_surjective pair(W) a n) (T := base pair(W₁) a n) (closedMap a n τ) ho
    (present pair(W₁) a n) (present_surjective pair(W₁) a n) (rename a n τ)
    (present_rename a n τ)
  refine ⟨t, ht, fun i x => ?_⟩
  let y := (levelEquiv pair(W) a n i).symm x.down
  refine Eq.trans ?_ (congrArg (t.app i).unop.ring
    ((levelEquiv pair(W) a n i).apply_symm_apply x.down))
  refine (levelEquiv_change (M := pair(W)) (M₁ := pair(W₁)) (i := i) (j := i) a n
    ((fibreInclusion f C).map τ) (𝟙 i.1) le_rfl (t.app i).unop.ring.toRingHom
    (t.app i).unop.pd (fun c => ?_) (fun l w => ?_) y).symm
  · have hb : (chartChange ((fibreInclusion f C).map τ) (𝟙 a) (𝟙 i.1)).truncationMap (le_refl n) = .id _ :=
      baseTruncationMap_id
    exact ((t.app i).unop.ring.commutes c).trans (congrArg
      (algebraMap B₀ ((site pair(W₁) a n).obj i).unop.thickening.B)
      (RingHom.congr_fun (congrArg DPMorphism.toRingHom hb) c).symm)
  · exact (RingHom.congr_fun (ht i l) (MvPolynomial.X w)).trans
      (congrArg (nerveFactor (base pair(W₁) a n) (present pair(W₁) a n)
        (present_surjective pair(W₁) a n) i l)
        (MvPolynomial.rename_X (fun z : W.V =>
          (⟨τ.base.left.unop z.val, τ.labels _ z.property⟩ : W₁.V)) w))

/-- On classes coming from the original completion, the map above is the
corresponding coordinate of the substitution before dividing by the base order. -/
theorem ringMap_completion (i : Idx)
    (x : ((pair(W)).presentation a.len i.1.len).pdLevels.limit) :
    letI := ((pair(W)).presentation a.len i.1.len).pdLimitAlgebra
    letI := ((pair(W₁)).presentation a.len i.1.len).pdLimitAlgebra
    ((ringMap a n τ).app i).hom
      ((chartTwoOrderEquiv pair(W) a.len i.1.len x).val (n, prec(i))) =
    (chartTwoOrderEquiv pair(W₁) a.len i.1.len
      ((MixedChart.substitution ((fibreInclusion f C).map τ) (𝟙 a) (𝟙 i.1)).pdLimitMap x)).val
        (n, prec(i)) := by
  exact congrArg (fun z : twoOrderLimit (baseToMixedEnvelope pair(W₁) a.len i.1.len) =>
    z.val (n, prec(i))) (chartTwoOrderEquiv_natural ((fibreInclusion f C).map τ)
      (𝟙 a) (𝟙 i.1) x).symm

end Changes

end Masullo.PartII.Chapter3.EtaleMixed.CrisNerve
