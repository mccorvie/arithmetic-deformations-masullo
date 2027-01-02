module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Tensor
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.EtaleLift
import TauCeti.RingTheory.Prismatic.Crystalline
import TauCeti.RingTheory.Prismatic.Orientation

/-! Complete II.3.8.2.1, p. 208. Étale base change of the objects representing
lifts over a crystalline prism. The reduction modulo p of the new object is the
ordinary base change of the old one. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.EtaleModel

open CategoryTheory TauCeti DeltaRing
open Masullo.ADIV.Interpolation.CrystallinePullback
open scoped TensorProduct

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T}

local notation:max "pI" B:arg => Ideal.span {(p.val : B)}

/-- The closed fibre of a T-algebra. -/
@[expose] def Fibre (H : Ideal T) (C : CommAlgCat.{u} T) : Type u := C ⧸ H.map (algebraMap T C)

instance instCommRingFibre (C : CommAlgCat.{u} T) : CommRing (Fibre H C) :=
  inferInstanceAs (CommRing (C ⧸ H.map (algebraMap T C)))

instance instAlgebraFibre (C : CommAlgCat.{u} T) : Algebra (T ⧸ H) (Fibre H C) :=
  inferInstanceAs (Algebra (T ⧸ H) (C ⧸ H.map (algebraMap T C)))

/-- Restriction to the closed fibre. -/
@[expose] def proj (H : Ideal T) (C : CommAlgCat.{u} T) : C →+* Fibre H C := Ideal.Quotient.mk _

theorem proj_surjective (C : CommAlgCat.{u} T) : Function.Surjective (proj H C) :=
  Ideal.Quotient.mk_surjective

theorem ker_proj (C : CommAlgCat.{u} T) : RingHom.ker (proj H C) = H.map (algebraMap T C) :=
  Ideal.mk_ker

theorem map_ideal {C D : CommAlgCat.{u} T} (f : C ⟶ D) :
    (H.map (algebraMap T C)).map f.hom.toRingHom = H.map (algebraMap T D) :=
  (Ideal.map_map _ _).trans (congrArg (fun m => H.map m) f.hom.comp_algebraMap)

/-- The induced map of closed fibres. -/
@[expose] def fibreMap (H : Ideal T) {C D : CommAlgCat.{u} T} (f : C ⟶ D) : Fibre H C →+* Fibre H D :=
  Ideal.quotientMap _ f.hom.toRingHom (Ideal.map_le_iff_le_comap.mp (map_ideal f).le)

theorem fibreMap_proj {C D : CommAlgCat.{u} T} (f : C ⟶ D) (x : C) :
    fibreMap H f (proj H C x) = proj H D (f.hom x) := rfl

/-- The marking of an object of the relative site, with values in its closed fibre. -/
@[expose] def mark {R : CommAlgCat.{u} (T ⧸ H)} {C : CommAlgCat.{u} T} (X : RelativeMark p R C) :
    R →+* Fibre H C := X.mark

variable {R R' : CommAlgCat.{u} (T ⧸ H)}

/-- Maps of marked δ-algebras over a map w of residue algebras. -/
@[expose] def Marked (w : R ⟶ R') {C D : CommAlgCat.{u} T} (X : RelativeMark p R C)
    (Z : RelativeMark p R' D) (f : C ⟶ D) : Prop :=
  (∀ x, f.hom (X.delta.delta x) = Z.delta.delta (f.hom x)) ∧
    ∀ r, mark Z (w.hom r) = fibreMap H f (mark X r)

/-- A map preserving markings on representatives preserves them on the fibre. -/
theorem marked_iff (w : R ⟶ R') {C D : CommAlgCat.{u} T} (X : RelativeMark p R C)
    (Z : RelativeMark p R' D) (f : C ⟶ D) : Marked w X Z f ↔
      (∀ x, f.hom (X.delta.delta x) = Z.delta.delta (f.hom x)) ∧
        ∀ r x, X.mark r = Ideal.Quotient.mk _ x → Z.mark (w.hom r) = Ideal.Quotient.mk _ (f.hom x) := by
  refine and_congr_right fun _ => ⟨fun h r x hx => ?_, fun h r => ?_⟩
  · exact (h r).trans (congrArg (fibreMap H f) hx)
  · obtain ⟨x, hx⟩ := proj_surjective (H := H) C (mark X r)
    exact (h r x hx.symm).trans (congrArg (fibreMap H f) hx)

/-- The prime is regular on every object over a crystalline prism. -/
theorem regular (hH : H = pI T) {C : CommAlgCat.{u} T} (X : RelativeMark p R C) :
    IsRegular (p.val : C) := by
  let := X.delta
  have he : X.prism.ideal = pI C := by
    rw [X.ideal_eq, hH, Ideal.map_span, Set.image_singleton, map_natCast]
  exact (⟨_, he⟩ : X.prism.Orientation).isRegular

private theorem ideal_prime (hH : H = pI T) (C : CommAlgCat.{u} T) :
    H.map (algebraMap T C) = pI C := by
  rw [hH, Ideal.map_span, Set.image_singleton, map_natCast]

private theorem complete_mark (hH : H = pI T) {C : CommAlgCat.{u} T} (X : RelativeMark p R C) :
    IsAdicComplete (pI C) C := Change.complete X hH

private theorem ext_fibre {C : CommAlgCat.{u} T} {A : Type u} [CommRing A]
    {f g : Fibre H C →+* A} (h : ∀ x, f (proj H C x) = g (proj H C x)) : f = g :=
  Ideal.Quotient.ringHom_ext (RingHom.ext h)

/-- The p-complete δ-algebra W over a δ-algebra C attached to an étale algebra on
the fibre of C. No marking on C is involved. For the identity of the fibre this
is the p-completion of C. -/
theorem exists_lift_ring (hH : H = pI T) {C : CommAlgCat.{u} T} (d₀ : DeltaRing p.val C)
    (hC : IsRegular (p.val : C)) (D : Type u) [CommRing D] (α : Fibre H C →+* D) (hα : α.Etale) :
    ∃ (W : CommAlgCat.{u} T) (d : DeltaRing p.val W) (j : C ⟶ W) (q : Fibre H W ≃+* D),
      IsRegular (p.val : W) ∧ IsAdicComplete (pI W) W ∧
      (∀ x, j.hom (d₀.delta x) = d.delta (j.hom x)) ∧ (∀ x, q (fibreMap H j x) = α x) ∧
      ∀ (Q : CommAlgCat.{u} T) (A : RelativeMark p R' Q) (f : C ⟶ Q),
        (∀ x, f.hom (d₀.delta x) = A.delta.delta (f.hom x)) →
        ∀ h : D →+* Fibre H Q, h.comp α = fibreMap H f →
        ∃! g : W ⟶ Q, (∀ x, g.hom (d.delta x) = A.delta.delta (g.hom x)) ∧ j ≫ g = f ∧
          fibreMap H g = h.comp q.toRingHom := by
  let e (C : CommAlgCat.{u} T) : Fibre H C ≃+* C ⧸ pI C := Ideal.quotEquivOfEq (ideal_prime hH C)
  let : Algebra (C ⧸ pI C) D := (α.comp (e C).symm.toRingHom).toAlgebra
  have : Algebra.Etale (C ⧸ pI C) D := RingHom.etale_algebraMap.mp
    (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective (e C).symm.bijective) hα)
  obtain ⟨W, _, d, a, r, ha, hr, hk, hb, hc, hp, hu⟩ :=
    EtaleLift.exists_delta_lift p.val hC D
  let : Algebra T W := (a.comp (algebraMap T C)).toAlgebra
  let W' := CommAlgCat.of T W
  let j : C ⟶ W' := CommAlgCat.ofHom { a with commutes' := fun _ => rfl }
  let q : Fibre H W' ≃+* D := (e W').trans
    ((Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hr))
  have hj (x : Fibre H C) : q (fibreMap H j x) = α x := by
    obtain ⟨x, rfl⟩ := proj_surjective C x
    exact hb x
  refine ⟨W', d, j, q, hp, hc, ha.map_delta, hj, ?_⟩
  intro Q A f hf h hh
  let := A.delta
  have hf' (b : C) : (e Q).toRingHom.comp h
      (algebraMap (C ⧸ pI C) D (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk _ (f.hom b) :=
    congrArg (e Q) (RingHom.congr_fun hh (proj H C b))
  obtain ⟨g, ⟨hg, hga, hgr⟩, hg'⟩ := hu Q f.hom.toRingHom (complete_mark hH A) (regular hH A)
    ⟨hf⟩ _ hf'
  have hgT (x : T) : g (algebraMap T W x) = algebraMap T Q x := (hga _).trans (f.hom.commutes x)
  let g' : W' ⟶ Q := CommAlgCat.ofHom { g with commutes' := hgT }
  have key (k : W' ⟶ Q) : fibreMap H k = h.comp q.toRingHom ↔
      ∀ x, Ideal.Quotient.mk (pI Q) (k.hom x) = (e Q).toRingHom.comp h (r x) := by
    constructor
    · exact fun hk x => congrArg (e Q) (RingHom.congr_fun hk (proj H W' x))
    · intro hk
      apply ext_fibre
      intro x
      exact (e Q).injective (hk x)
  refine ⟨g', ⟨hg.map_delta, CommAlgCat.hom_ext (AlgHom.ext hga), (key g').mpr hgr⟩, ?_⟩
  rintro k ⟨hk, hkf, hkh⟩
  have h₂ := hg' k.hom.toRingHom ⟨⟨hk⟩, fun x => DFunLike.congr_fun
    (congrArg CommAlgCat.Hom.hom hkf) x, (key k).mp hkh⟩
  exact CommAlgCat.hom_ext (AlgHom.ext fun x => RingHom.congr_fun h₂ x)

private theorem exists_lift_fibre (hH : H = pI T) (w : R ⟶ R') (hw : w.hom.toRingHom.Etale)
    {C : CommAlgCat.{u} T} (X : RelativeMark p R C) :
    ∃ (W : CommAlgCat.{u} T) (Z : RelativeMark p R' W) (j : C ⟶ W), Marked w X Z j ∧
      IsPushout (CommRingCat.ofHom w.hom.toRingHom) (CommRingCat.ofHom (mark X))
        (CommRingCat.ofHom (mark Z)) (CommRingCat.ofHom (fibreMap H j)) ∧
      ∀ (Q : CommAlgCat.{u} T) (A : RelativeMark p R' Q) (f : C ⟶ Q),
        (∀ x, f.hom (X.delta.delta x) = A.delta.delta (f.hom x)) →
        ∀ h : Fibre H W →+* Fibre H Q, h.comp (fibreMap H j) = fibreMap H f →
        ∃! g : W ⟶ Q, (∀ x, g.hom (Z.delta.delta x) = A.delta.delta (g.hom x)) ∧ j ≫ g = f ∧
          fibreMap H g = h := by
  have sq := IsPushout.of_hasPushout (CommRingCat.ofHom w.hom.toRingHom) (CommRingCat.ofHom (mark X))
  let D : CommRingCat.{u} := Limits.pushout (CommRingCat.ofHom w.hom.toRingHom) (CommRingCat.ofHom (mark X))
  let α : Fibre H C →+* D := (Limits.pushout.inr (CommRingCat.ofHom w.hom.toRingHom)
    (CommRingCat.ofHom (mark X))).hom
  let β : R' →+* D := (Limits.pushout.inl (CommRingCat.ofHom w.hom.toRingHom)
    (CommRingCat.ofHom (mark X))).hom
  have hβ (x : R) : β (w.hom x) = α (mark X x) := RingHom.congr_fun (congrArg CommRingCat.Hom.hom sq.w) x
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange.{u}
  have hα : α.Etale :=
    (RingHom.toMorphismProperty (fun f => f.Etale)).of_isPushout sq.flip hw
  obtain ⟨W, d, j, q, hp, hc, hd, hj, hu⟩ := exists_lift_ring (R' := R') hH X.delta (regular hH X) D α hα
  let := X.delta
  let P := Prism.crystalline hp TauCeti.IsDerivedComplete.of_isAdicComplete
  have hP : P.ideal = H.map (algebraMap T W) :=
    (Prism.crystalline_ideal hp _).trans (ideal_prime hH W).symm
  let Z : RelativeMark p R' W :=
    { delta := d
      prism := P
      bounded := Prism.isBounded_crystalline hp _
      ideal_eq := hP
      delta_base := fun t => by
        have h₁ := hd (algebraMap T C t)
        rw [X.delta_base] at h₁
        refine (congrArg d.delta (j.hom.commutes t).symm).trans (h₁.symm.trans (j.hom.commutes _))
      mark := q.symm.toRingHom.comp β
      over_base := fun t => by
        apply q.injective
        refine (q.apply_symm_apply _).trans ?_
        refine (congrArg β (w.hom.commutes (Ideal.Quotient.mk H t)).symm).trans ?_
        refine (hβ _).trans ((congrArg α (X.over_base t)).trans ?_)
        refine (hj (proj H C (algebraMap T C t))).symm.trans ?_
        exact congrArg (fun z => q (proj H W z)) (j.hom.commutes t) }
  have hZ (x : R') : q (mark Z x) = β x := q.apply_symm_apply _
  refine ⟨W, Z, j, ⟨hd, fun x => q.injective ((hZ _).trans ((hβ x).trans (hj _).symm))⟩, ?_, ?_⟩
  · refine sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) q.symm.toCommRingCatIso ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact q.injective ((q.apply_symm_apply _).trans (hj x).symm)
  · intro Q A f hf h hh
    have h₁ : (h.comp q.symm.toRingHom).comp α = fibreMap H f := by
      rw [← hh]
      apply RingHom.ext
      intro x
      exact congrArg h ((congrArg q.symm (hj x).symm).trans (q.symm_apply_apply _))
    obtain ⟨g, hg, hg'⟩ := hu Q A f hf _ h₁
    have h₂ : (h.comp q.symm.toRingHom).comp q.toRingHom = h :=
      RingHom.ext fun x => congrArg h (q.symm_apply_apply x)
    rw [h₂] at hg hg'
    exact ⟨g, hg, hg'⟩

theorem fibreMap_comp {C D E : CommAlgCat.{u} T} (f : C ⟶ D) (g : D ⟶ E) :
    fibreMap H (f ≫ g) = (fibreMap H g).comp (fibreMap H f) := ext_fibre fun _ => rfl

/-- The lift of an étale algebra over the fibre of a marked δ-algebra C: a
marked δ-algebra W whose fibre is the base change, and whose maps to another
object are determined by those of C and the point. -/
theorem exists_extension (hH : H = pI T) (w : R ⟶ R') (hw : w.hom.toRingHom.Etale)
    {C : CommAlgCat.{u} T} (X : RelativeMark p R C) :
    ∃ (W : CommAlgCat.{u} T) (Z : RelativeMark p R' W) (j : C ⟶ W), Marked w X Z j ∧
      IsPushout (CommRingCat.ofHom w.hom.toRingHom) (CommRingCat.ofHom (mark X))
        (CommRingCat.ofHom (mark Z)) (CommRingCat.ofHom (fibreMap H j)) ∧
      ∀ (Q : CommAlgCat.{u} T) (A : RelativeMark p R' Q) (f : C ⟶ Q), Marked w X A f →
        ∃! g : W ⟶ Q, Respects Z A g ∧ j ≫ g = f := by
  obtain ⟨W, Z, j, hj, hP, hu⟩ := exists_lift_fibre hH w hw X
  refine ⟨W, Z, j, hj, hP, fun Q A f hf => ?_⟩
  have sq : CommRingCat.ofHom w.hom.toRingHom ≫ CommRingCat.ofHom (mark A) =
      CommRingCat.ofHom (mark X) ≫ CommRingCat.ofHom (fibreMap H f) :=
    CommRingCat.hom_ext (RingHom.ext hf.2)
  let h := (hP.desc _ _ sq).hom
  have h₁ : h.comp (mark Z) = mark A := congrArg CommRingCat.Hom.hom (hP.inl_desc _ _ sq)
  have h₂ : h.comp (fibreMap H j) = fibreMap H f :=
    congrArg CommRingCat.Hom.hom (hP.inr_desc _ _ sq)
  have resp (k : W ⟶ Q) (hk : j ≫ k = f) : Respects Z A k ↔
      (∀ x, k.hom (Z.delta.delta x) = A.delta.delta (k.hom x)) ∧ fibreMap H k = h := by
    refine (marked_iff (𝟙 R') Z A k).symm.trans (and_congr_right fun _ => ⟨fun hh => ?_, fun hh r => ?_⟩)
    · have : CommRingCat.ofHom (fibreMap H k) = CommRingCat.ofHom h := by
        apply hP.hom_ext
        · exact CommRingCat.hom_ext ((RingHom.ext fun x => (hh x).symm).trans h₁.symm)
        · exact CommRingCat.hom_ext (((fibreMap_comp j k).symm.trans
            (congrArg (fun z => fibreMap H z) hk)).trans h₂.symm)
      exact congrArg CommRingCat.Hom.hom this
    · rw [hh]
      exact (RingHom.congr_fun h₁ r).symm
  obtain ⟨g, ⟨hg, hgf, hgh⟩, hg'⟩ := hu Q A f hf.1 h h₂
  refine ⟨g, ⟨(resp g hgf).mpr ⟨hg, hgh⟩, hgf⟩, ?_⟩
  rintro k ⟨hk, hkf⟩
  have := (resp k hkf).mp hk
  exact hg' k ⟨this.1, hkf, this.2⟩

variable {I : Type u} {v : I → R}

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Étale base change of a
representing object. Its fibre is the ordinary base change of the fibre. -/
theorem exists_model (hH : H = pI T) (w : R ⟶ R') (hw : w.hom.toRingHom.Etale) (M : Model p v) :
    ∃ (N : Model p (w.hom ∘ v)) (j : M.ring ⟶ N.ring), Marked w M.point N.point j ∧
      (∀ i, j.hom (M.x i) = N.x i) ∧
      IsPushout (CommRingCat.ofHom w.hom.toRingHom) (CommRingCat.ofHom (mark M.point))
        (CommRingCat.ofHom (mark N.point)) (CommRingCat.ofHom (fibreMap H j)) := by
  obtain ⟨W, Z, j, hj, hP, hu⟩ := exists_extension hH w hw M.point
  have hx (i) : Ideal.Quotient.mk _ (j.hom (M.x i)) = Z.mark ((w.hom ∘ v) i) :=
    (((marked_iff w M.point Z j).mp hj).2 _ _ (M.residue i).symm).symm
  suffices h : ∀ (Q : CommAlgCat.{u} T) (A : RelativeMark p R' Q) (t : I → Q),
      (∀ i, Ideal.Quotient.mk _ (t i) = A.mark ((w.hom ∘ v) i)) →
      ∃! f : W ⟶ Q, Respects Z A f ∧ ∀ i, f.hom (j.hom (M.x i)) = t i from
    ⟨⟨W, Z, fun i => j.hom (M.x i), hx, h⟩, j, hj, fun _ => rfl, hP⟩
  intro Q A t ht
  let A' : RelativeMark p R Q :=
    { A with
      mark := A.mark.comp w.hom.toRingHom
      over_base := fun a => (congrArg A.mark (w.hom.commutes _)).trans (A.over_base a) }
  have hA (f : M.ring ⟶ Q) : Respects M.point A' f ↔ Marked w M.point A f :=
    (marked_iff w M.point A f).symm
  obtain ⟨f, ⟨hf, hfx⟩, hf'⟩ := M.universal Q A' t ht
  obtain ⟨g, ⟨hg, hgf⟩, hg'⟩ := hu Q A f ((hA f).mp hf)
  refine ⟨g, ⟨hg, fun i => ?_⟩, ?_⟩
  · rw [← hfx i, ← hgf]
    rfl
  · rintro k ⟨hk, hkx⟩
    refine hg' k ⟨hk, hf' _ ⟨(hA _).mpr ⟨fun x => ?_, fun r => ?_⟩, hkx⟩⟩
    · exact (congrArg k.hom (hj.1 x)).trans (hk.1 _)
    · have h₁ := ((marked_iff (𝟙 R') Z A k).mpr hk).2 (w.hom r)
      refine h₁.trans ?_
      rw [hj.2, fibreMap_comp]
      rfl

/-- Étale base change of a cosimplicial family of representing objects. -/
theorem exists_family (hH : H = pI T) (w : R ⟶ R') (hw : w.hom.toRingHom.Etale)
    (D : Family p v) :
    ∃ (E : Family p (w.hom ∘ v)) (τ : D.rings ⟶ E.rings), ∀ a,
      Marked w (D.atDeg a).point (E.atDeg a).point (τ.app a) ∧
      IsPushout (CommRingCat.ofHom w.hom.toRingHom) (CommRingCat.ofHom (mark (D.atDeg a).point))
        (CommRingCat.ofHom (mark (E.atDeg a).point))
        (CommRingCat.ofHom (fibreMap H (τ.app a))) := by
  choose N j hj hx hP using fun a => exists_model hH w hw (D.atDeg a)
  let E : Family p (w.hom ∘ v) := ⟨N⟩
  refine ⟨E, ⟨j, ?_⟩, fun a => ⟨hj a, hP a⟩⟩
  intro a c θ
  let A : RelativeMark p R (N c).ring :=
    { (N c).point with
      mark := (N c).point.mark.comp w.hom.toRingHom
      over_base := fun a => (congrArg (N c).point.mark (w.hom.commutes _)).trans
        ((N c).point.over_base a) }
  have hA {C : CommAlgCat.{u} T} (X : RelativeMark p R C) (f : C ⟶ (N c).ring) :
      Respects X A f ↔ Marked w X (N c).point f := (marked_iff w X (N c).point f).symm
  have hE := E.step_spec θ
  have h₁ : Respects (D.atDeg a).point A (D.rings.map θ ≫ j c) :=
    (D.step_spec θ).1.comp ((hA _ _).mpr (hj c))
  have h₂ : Respects (D.atDeg a).point A (j a ≫ E.rings.map θ) := by
    rw [hA]
    refine ⟨fun x => (congrArg (E.rings.map θ).hom ((hj a).1 x)).trans (hE.1.1 _), fun r => ?_⟩
    refine (((marked_iff (𝟙 R') _ _ _).mpr hE.1).2 (w.hom r)).trans ?_
    refine (congrArg (fibreMap H (E.rings.map θ)) ((hj a).2 r)).trans ?_
    exact (RingHom.congr_fun (fibreMap_comp (H := H) (D := E.rings.obj a) (j a) (E.rings.map θ)) _).symm
  apply (D.atDeg a).ext h₁ h₂
  intro i
  refine (congrArg (j c).hom ((D.step_spec θ).2 i)).trans ((hx c _).trans ?_)
  exact ((congrArg (E.rings.map θ).hom (hx a i)).trans (hE.2 i)).symm

end Masullo.ADIV.PrimeComparison.EtaleModel
