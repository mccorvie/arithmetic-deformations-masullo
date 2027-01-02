module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.EtaleModel
import TauCeti.RingTheory.DeltaRing.TensorProduct
import TauCeti.RingTheory.Prismatic.Crystalline
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Complete II.3.8.2.5, p. 208. Base change of representing objects between
crystalline prisms. The only property used of the ordinary tensor product is
regularity of p; the residual base need not be Noetherian. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TensorModel

open CategoryTheory TauCeti DeltaRing EtaleModel
open Masullo.ADIV.Interpolation.CrystallinePullback
open scoped TensorProduct

universe u

local notation "of" => CommRingCat.ofHom

/-- Quotients by an ideal and by its extension form a pushout square. -/
theorem quotient_pushout {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A)
    (J : Ideal B) (h : I.map f = J) :
    IsPushout (of f) (of (Ideal.Quotient.mk I)) (of (Ideal.Quotient.mk J))
      (of (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h.le))) := by
  refine ⟨⟨rfl⟩, ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => ?_) ?_ ?_ ?_⟩⟩
  · refine of (Ideal.Quotient.lift J s.inl.hom ?_)
    intro x hx
    have : J ≤ RingHom.ker s.inl.hom := by
      rw [← h, Ideal.map_le_iff_le_comap]
      intro y hy
      have h₁ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) y
      refine h₁.trans ?_
      change s.inr.hom (Ideal.Quotient.mk I y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
    exact this hx
  · intro s
    rfl
  · intro s
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg CommRingCat.Hom.hom s.condition
  · intro s m h₁ _
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg CommRingCat.Hom.hom h₁

variable {p : Nat.Primes} [Fact p.val.Prime] {T S : Type u} [CommRing T] [CommRing S]
    [DeltaRing p.val T] [DeltaRing p.val S] {H : Ideal T} {K : Ideal S}
    {R : CommAlgCat.{u} (T ⧸ H)} {Y : CommAlgCat.{u} (S ⧸ K)}
    {b : T →+* S} {I : Type u} {v : I → R}

local notation:max "pI" B:arg => Ideal.span {(p.val : B)}

/-- The residue algebras in a change of prisms form a pushout square. -/
theorem residue_pushout (F : Change p b R Y) :
    IsPushout (of (Ideal.quotientMap K b (Ideal.map_le_iff_le_comap.mp F.ideal.le)))
      (of (algebraMap (T ⧸ H) R)) (of (algebraMap (S ⧸ K) Y)) (of F.u) := by
  have hw : of (Ideal.quotientMap K b (Ideal.map_le_iff_le_comap.mp F.ideal.le)) ≫
      of (algebraMap (S ⧸ K) Y) = of (algebraMap (T ⧸ H) R) ≫ of F.u := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext fun t => (F.coeff t).symm
  choose f hf hu using fun s : Limits.PushoutCocone
      (of (Ideal.quotientMap K b (Ideal.map_le_iff_le_comap.mp F.ideal.le)))
      (of (algebraMap (T ⧸ H) R)) => F.extend s.pt s.inl.hom s.inr.hom fun t =>
        (RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (Ideal.Quotient.mk H t)).symm
  refine ⟨⟨hw⟩, ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => of (f s)) ?_ ?_ ?_⟩⟩
  · exact fun s => CommRingCat.hom_ext (RingHom.ext (hf s).1)
  · exact fun s => CommRingCat.hom_ext (RingHom.ext (hf s).2)
  · intro s m h₁ h₂
    exact CommRingCat.hom_ext (hu s _
      ⟨fun a => RingHom.congr_fun (congrArg CommRingCat.Hom.hom h₁) a,
        fun a => RingHom.congr_fun (congrArg CommRingCat.Hom.hom h₂) a⟩)

/-- The map of closed fibres over a map of base rings. -/
@[expose] def overMap (F : Change p b R Y) {C : CommAlgCat.{u} T} {D : CommAlgCat.{u} S}
    (f : C →+* D) (hf : ∀ t, f (algebraMap T C t) = algebraMap S D (b t)) :
    Fibre H C →+* Fibre K D :=
  Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_map, show f.comp (algebraMap T C) = (algebraMap S D).comp b from RingHom.ext hf,
      ← Ideal.map_map, F.ideal]))

theorem overMap_proj (F : Change p b R Y) {C : CommAlgCat.{u} T} {D : CommAlgCat.{u} S}
    (f : C →+* D) (hf : ∀ t, f (algebraMap T C t) = algebraMap S D (b t)) (x : C) :
    overMap F f hf (proj H C x) = proj K D (f x) := rfl

private theorem fibre_pushout (F : Change p b R Y) {C : CommAlgCat.{u} T} (X : RelativeMark p R C) :
    letI := b.toAlgebra
    let i₀ : C →+* CommAlgCat.of S (S ⊗[T] C) := Algebra.TensorProduct.includeRight.toRingHom
    ∃ h, IsPushout (of (X.mark.comp (algebraMap (T ⧸ H) R)))
      (of (Ideal.quotientMap K b (Ideal.map_le_iff_le_comap.mp F.ideal.le)))
      (of (overMap F i₀ h))
      (of (Ideal.quotientMap (K.map (algebraMap S (CommAlgCat.of S (S ⊗[T] C)))) (algebraMap S _)
        Ideal.le_comap_map)) := by
  let := b.toAlgebra
  let i₀ : C →+* CommAlgCat.of S (S ⊗[T] C) := Algebra.TensorProduct.includeRight.toRingHom
  have hi₀ (t : T) : i₀ (algebraMap T C t) = algebraMap S _ (b t) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := S) («B» := C) (R := T) t).symm
  refine ⟨hi₀, ?_⟩
  have hI : (H.map (algebraMap T C)).map i₀ = K.map (algebraMap S (CommAlgCat.of S (S ⊗[T] C))) := by
    rw [Ideal.map_map, show i₀.comp (algebraMap T C) = (algebraMap S _).comp b from RingHom.ext hi₀,
      ← Ideal.map_map, F.ideal]
  have s := (CommRingCat.isPushout_tensorProduct T S C).flip.paste_horiz
    (quotient_pushout i₀ _ _ hI).flip
  refine IsPushout.of_left (h₁₁ := of (Ideal.Quotient.mk H)) (h₂₁ := of (Ideal.Quotient.mk K))
    (v₁₁ := of b) ?_ ?_ (quotient_pushout b H K F.ideal).flip
  · refine s.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ rfl rfl rfl
    exact CommRingCat.hom_ext (RingHom.ext fun t => (X.over_base t).symm)
  · apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro t
    refine (congrArg (overMap F i₀ hi₀) (X.over_base t)).trans ?_
    exact congrArg (proj K _) (hi₀ t)

/-- Base change of a representing object to another crystalline prism, when p is
regular on the ordinary tensor product. -/
theorem exists_model (F : Change p b R Y) (hK : K = pI S) (M : Model p v)
    (hM : letI := b.toAlgebra; IsRegular (p.val : S ⊗[T] M.ring)) :
    ∃ (N : Model p (F.u ∘ v)) (i : M.ring →+* N.ring) (hi : F.Over M.point N.point i),
      (∀ a, i (M.x a) = N.x a) ∧
      IsPushout (of F.u) (of (mark M.point)) (of (mark N.point)) (of (overMap F i hi.1)) := by
  let := b.toAlgebra
  let := M.point.delta
  let C := CommAlgCat.of S (S ⊗[T] M.ring)
  let i₀ : M.ring →+* C := Algebra.TensorProduct.includeRight.toRingHom
  have hs : IsDeltaMap p.val (algebraMap T S) := F.delta
  have hc : IsDeltaMap p.val (algebraMap T M.ring) := ⟨fun a => (M.point.delta_base a).symm⟩
  let dC : DeltaRing p.val C := DeltaRing.tensorProduct p.val hs hc
  obtain ⟨W, d, j, q, hp, hW, hj, hq, hu⟩ := exists_lift_ring (R' := Y) hK dC hM (Fibre K C)
    (RingHom.id _) (RingHom.Etale.of_bijective Function.bijective_id)
  have hS : IsDeltaMap p.val (algebraMap S W) := by
    have h : j.hom.toRingHom.comp (algebraMap S C) = algebraMap S W := j.hom.comp_algebraMap
    rw [← h]
    exact (IsDeltaMap.mk hj).comp (isDeltaMap_includeLeft_tensorProduct hs hc)
  let i := j.hom.toRingHom.comp i₀
  have hi₀ (t : T) : i₀ (algebraMap T M.ring t) = algebraMap S C (b t) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := S) («B» := M.ring) (R := T) t).symm
  have hiT (t : T) : i (algebraMap T M.ring t) = algebraMap S W (b t) :=
    (congrArg j.hom (hi₀ t)).trans (j.hom.commutes _)
  have hid : IsDeltaMap p.val i₀ := isDeltaMap_includeRight_tensorProduct hs hc
  let P := Prism.crystalline hp TauCeti.IsDerivedComplete.of_isAdicComplete
  have hP : P.ideal = K.map (algebraMap S W) := by
    rw [hK, Ideal.map_span, Set.image_singleton, map_natCast]
    exact Prism.crystalline_ideal hp _
  obtain ⟨Z, hZ, hZi⟩ := F.point M.point W P (Prism.isBounded_crystalline hp _) hP hS i hiT
    (fun x => (congrArg j.hom (hid.map_delta x)).trans (hj _))
  have huniv (Q : CommAlgCat.{u} S) (A : RelativeMark p Y Q) (g : M.ring →+* Q)
      (hg : F.Over M.point A g) : ∃! f : W ⟶ Q,
        (∀ x, f.hom (Z.delta.delta x) = A.delta.delta (f.hom x)) ∧ ∀ x, f.hom (i x) = g x := by
    rw [hZ]
    let := A.delta
    let : Algebra T Q := ((algebraMap S Q).comp b).toAlgebra
    have : IsScalarTower T S Q := IsScalarTower.of_algebraMap_eq' rfl
    let f₁ : S →ₐ[T] Q := { toRingHom := algebraMap S Q, commutes' := fun _ => rfl }
    let g₁ : M.ring →ₐ[T] Q := { toRingHom := g, commutes' := hg.1 }
    let t := Algebra.TensorProduct.productMap f₁ g₁
    have ht : IsDeltaMap p.val t.toRingHom := isDeltaMap_productMap hs hc (f := f₁) (g := g₁)
      ⟨fun x => (A.delta_base x).symm⟩ ⟨hg.2.1⟩
    let f₀ : C ⟶ Q := CommAlgCat.ofHom { t.toRingHom with
      commutes' := fun x => Algebra.TensorProduct.productMap_left_apply f₁ g₁ x }
    have hR (x : M.ring) : f₀.hom (i₀ x) = g x := Algebra.TensorProduct.productMap_right_apply f₁ g₁ x
    obtain ⟨k, ⟨hk, hkf, _⟩, hk'⟩ := hu Q A f₀ ht.map_delta (fibreMap K f₀) rfl
    refine ⟨k, ⟨hk, fun x => ?_⟩, ?_⟩
    · exact (congrArg (fun z : C ⟶ Q => z.hom (i₀ x)) hkf).trans (hR x)
    · rintro l ⟨hl, hlx⟩
      have hlf : j ≫ l = f₀ := by
        have h : (j ≫ l).hom.toRingHom = f₀.hom.toRingHom := by
          apply Algebra.TensorProduct.ringHom_ext
          · exact RingHom.ext fun x => ((j ≫ l).hom.commutes x).trans (f₀.hom.commutes x).symm
          · exact RingHom.ext fun x => (hlx x).trans (hR x).symm
        exact CommAlgCat.hom_ext (AlgHom.ext fun x => RingHom.congr_fun h x)
      refine hk' l ⟨hl, hlf, ?_⟩
      apply RingHom.ext
      intro x
      have h : fibreMap K j (q x) = x := q.injective (hq (q x))
      refine Eq.trans ?_ (congrArg (fun z : C ⟶ Q => fibreMap K z (q x)) hlf)
      refine Eq.trans ?_ (RingHom.congr_fun (fibreMap_comp (H := K) j l) (q x)).symm
      exact congrArg (fibreMap K l) h.symm
  have hx (a) : Ideal.Quotient.mk _ (i (M.x a)) = Z.mark (F.u (v a)) :=
    (hZi.2.2 _ _ (M.residue a).symm).symm
  suffices h : ∀ (Q : CommAlgCat.{u} S) (A : RelativeMark p Y Q) (t : I → Q),
      (∀ a, Ideal.Quotient.mk _ (t a) = A.mark (F.u (v a))) →
      ∃! f : W ⟶ Q, Respects Z A f ∧ ∀ a, f.hom (i (M.x a)) = t a by
    refine ⟨⟨W, Z, i ∘ M.x, hx, h⟩, i, hZi, fun _ => rfl, ?_⟩
    obtain ⟨h₀, sq⟩ := fibre_pushout F M.point
    have hZm (x : R) : mark Z (F.u x) = overMap F i hiT (mark M.point x) := by
      obtain ⟨y, hy⟩ := proj_surjective (H := H) M.ring (mark M.point x)
      refine (hZi.2.2 x y hy.symm).trans ?_
      rw [← hy]
      rfl
    refine (IsPushout.of_left (h₁₁ := of (algebraMap (T ⧸ H) R))
      (h₂₁ := of (algebraMap (S ⧸ K) Y))
      (v₁₁ := of (Ideal.quotientMap K b (Ideal.map_le_iff_le_comap.mp F.ideal.le))) ?_ ?_
      (residue_pushout F).flip).flip
    · refine sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) q.symm.toCommRingCatIso rfl rfl ?_ ?_
      · apply CommRingCat.hom_ext
        apply Ideal.Quotient.ringHom_ext
        apply RingHom.ext
        intro x
        exact q.injective ((q.apply_symm_apply _).trans (hq (proj K C (i₀ x))).symm)
      · apply CommRingCat.hom_ext
        apply Ideal.Quotient.ringHom_ext
        apply RingHom.ext
        intro x
        apply q.injective
        refine (q.apply_symm_apply _).trans ?_
        refine (hq (proj K C (algebraMap S C x))).symm.trans ?_
        exact congrArg q ((congrArg (proj K W) (j.hom.commutes x)).trans (Z.over_base x).symm)
    · exact CommRingCat.hom_ext (RingHom.ext fun x => (hZm x).symm)
  intro Q A t ht
  obtain ⟨g, ⟨hg, hgt⟩, hg'⟩ := F.transfer M A t ht
  obtain ⟨f, ⟨hf, hfi⟩, hf'⟩ := huniv Q A g hg
  have hfg : f.hom.toRingHom.comp i = g := RingHom.ext hfi
  refine ⟨f, ⟨F.descend hZi f hf (hfg.symm ▸ hg), fun a => (hfi _).trans (hgt a)⟩, ?_⟩
  rintro k ⟨hk, hkt⟩
  exact hf' k ⟨hk.1, RingHom.congr_fun (hg' _ ⟨hZi.post hk, hkt⟩)⟩

/-- Base change of a cosimplicial family of representing objects, with its
natural maps over the change of prisms. -/
theorem exists_family (F : Change p b R Y) (hK : K = pI S) (D : Family p v)
    (hD : ∀ a, letI := b.toAlgebra; IsRegular (p.val : S ⊗[T] (D.atDeg a).ring)) :
    ∃ (E : Family p (F.u ∘ v)) (i : ∀ a, D.rings.obj a →+* E.rings.obj a)
      (hi : ∀ a, F.Over (D.atDeg a).point (E.atDeg a).point (i a)),
      (∀ {a c : SimplexCategory} (θ : a ⟶ c), (i c).comp (D.rings.map θ).hom.toRingHom =
        (E.rings.map θ).hom.toRingHom.comp (i a)) ∧
      ∀ a, IsPushout (of F.u) (of (mark (D.atDeg a).point)) (of (mark (E.atDeg a).point))
        (of (overMap F (i a) (hi a).1)) := by
  choose L i hi hx hP using fun a => exists_model F hK (D.atDeg a) (hD a)
  let E : Family p (F.u ∘ v) := ⟨L⟩
  refine ⟨E, i, hi, ?_, hP⟩
  intro a c θ
  let t := fun k : Fin (a.len+1) × I => (L c).x (θ.toOrderHom k.1, k.2)
  have ht (k) : Ideal.Quotient.mk _ (t k) = (L c).point.mark (F.u (copies v a k)) :=
    (L c).residue (θ.toOrderHom k.1, k.2)
  apply (F.transfer (D.atDeg a) (L c).point t ht).unique
  · exact ⟨(hi c).pre (D.step_spec θ).1, fun k =>
      (congrArg (i c) ((D.step_spec θ).2 k)).trans (hx c _)⟩
  · exact ⟨(hi a).post (E.step_spec θ).1, fun k =>
      (congrArg (E.rings.map θ).hom (hx a k)).trans ((E.step_spec θ).2 k)⟩

end Masullo.ADIV.PrimeComparison.TensorModel
