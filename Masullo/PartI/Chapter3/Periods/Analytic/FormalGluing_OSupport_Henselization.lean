module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluingFeasibility_Excision
public import StacksFrontier.RingTheory.Henselian.Pair
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Henselization_Imports

/-!
# Henselization along `p` and cohomology with support

Paper: Complete Theorem I.3.5.3.2, p. 103. The henselization of a ring along `p` is a
directed colimit of étale neighbourhoods of the special fibre. Étale excision and continuity
show that cohomology with support in the special fibre does not change under henselization.
This is the first half of the passage from `R` to its `p`-adic completion.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
universe u

section Refine
variable {R S H : Type u} [CommRing R] [CommRing S] [CommRing H] [Algebra R S]

private theorem elem_one {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra.Etale A B]
    (f g : B →ₐ[A] C) (φ : C →ₐ[A] D) (h : φ.comp f = φ.comp g) :
    φ (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
      (Algebra.FormallyUnramified.elem A B)) = 1 := by
  have hcomp : φ.comp (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _) =
      (φ.comp f).comp (Algebra.TensorProduct.lmul' A) := by
    refine Algebra.TensorProduct.ext' fun x y => ?_
    have := DFunLike.congr_fun h y
    simp only [AlgHom.comp_apply] at this
    simp [this]
  have := DFunLike.congr_fun hcomp (Algebra.FormallyUnramified.elem A B)
  simp only [AlgHom.comp_apply] at this
  rw [this, Algebra.FormallyUnramified.lmul_elem, map_one, map_one]

private theorem elem_mul {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra.Etale A B] (f g : B →ₐ[A] C) (x : B) :
    f x * Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
        (Algebra.FormallyUnramified.elem A B) =
      g x * Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
        (Algebra.FormallyUnramified.elem A B) := by
  have := congrArg (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _)
    (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := A) (S := B) x)
  simp only [map_mul, map_sub, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one,
    map_zero, sub_mul] at this
  exact (sub_eq_zero.mp this).symm

/-- An étale algebra with a section modulo `p` can be shrunk to a neighbourhood of the special
fibre. -/
private theorem refine_special (p : ℕ) [Algebra.Etale R S] (φ : S →+* H)
    (hi : ∀ r : R, (p : H) ∣ φ (algebraMap R S r) → (p : R) ∣ r)
    (hs : ∀ y : H, ∃ r : R, (p : H) ∣ y - φ (algebraMap R S r))
    (hj : ∀ y : H, IsUnit (1 + (p : H) * y)) (g : S) (hg : IsUnit (φ g)) :
    ∃ h : S, g ∣ h ∧ IsUnit (φ h) ∧
      SpecialNeighbourhood p (CommRingCat.ofHom (algebraMap R (Localization.Away h))) := by
  let Rb := R ⧸ Ideal.span {(p : R)}
  let Sb := S ⧸ Ideal.span {(p : S)}
  let Hb := H ⧸ Ideal.span {(p : H)}
  let : Algebra R H := (φ.comp (algebraMap R S)).toAlgebra
  let φ' : S →ₐ[R] H := { φ with commutes' := fun _ ↦ rfl }
  let qR : R →ₐ[R] Rb := Ideal.Quotient.mkₐ R _
  let qS : S →ₐ[R] Sb := Ideal.Quotient.mkₐ R _
  let qH : H →ₐ[R] Hb := Ideal.Quotient.mkₐ R _
  have kerl {A B : Type u} [CommRing A] [CommRing B] (l : A →+* B) (hl : l p = 0) :
      ∀ a ∈ Ideal.span {(p : A)}, l a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hl, zero_mul]
  have zero (A : Type u) [CommRing A] : Ideal.Quotient.mk (Ideal.span {(p : A)}) (p : A) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let j : Rb →ₐ[R] Hb := Ideal.Quotient.liftₐ _ (qH.comp (Algebra.ofId R H)) (kerl
    (qH.comp (Algebra.ofId R H)).toRingHom (by
      change qH (algebraMap R H p) = 0
      rw [map_natCast]; exact zero H))
  have hbj : Function.Bijective j := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hi x
        (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx))))
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, hr⟩ := hs y
      exact ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hr)).symm⟩
  let J := AlgEquiv.ofBijective j hbj
  let σ : Sb →ₐ[R] Rb := J.symm.toAlgHom.comp (Ideal.Quotient.liftₐ _ (qH.comp φ') (kerl
    (qH.comp φ').toRingHom (by
      change qH (φ p) = 0
      rw [map_natCast]; exact zero H)))
  have hσ (s : S) : j (σ (qS s)) = qH (φ s) := J.apply_symm_apply _
  let i : Rb →ₐ[R] Sb := Ideal.Quotient.liftₐ _ (Algebra.ofId R Sb) (kerl
    (Algebra.ofId R Sb).toRingHom (by
      change qS (algebraMap R S p) = 0
      rw [map_natCast]; exact zero S))
  let s' : S →ₐ[R] Sb := i.comp (σ.comp qS)
  have hσi : σ.comp i = AlgHom.id R Rb := by
    refine Ideal.Quotient.algHom_ext _ ?_
    exact Subsingleton.elim _ _
  have hσs : σ.comp s' = σ.comp qS := by
    change (σ.comp i).comp (σ.comp qS) = _
    rw [hσi, AlgHom.id_comp]
  let e := Algebra.TensorProduct.lift s' qS (fun _ _ => Commute.all _ _)
      (Algebra.FormallyUnramified.elem R S)
  have he1 : σ e = 1 := elem_one s' qS σ hσs
  have hem (x : S) : s' x * e = qS x * e := elem_mul s' qS x
  obtain ⟨e', he'⟩ := Ideal.Quotient.mk_surjective e
  change qS e' = e at he'
  have hue : IsUnit (φ e') := by
    have h1 : qH (φ e') = 1 := by rw [← hσ, he', he1, map_one]
    have h2 : (p : H) ∣ φ e' - 1 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (h1.trans (map_one qH).symm))
    obtain ⟨z, hz⟩ := h2
    rw [sub_eq_iff_eq_add'] at hz
    exact hz ▸ hj z
  have hmod (s : S) : ∃ r : R, qH (φ s) = qH (φ (algebraMap R S r)) ∧
      (p : S) ∣ (s - algebraMap R S r) * e' := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (σ (qS s))
    refine ⟨r, ?_, ?_⟩
    · rw [← hσ, ← hr]; rfl
    · refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
      change qS ((s - algebraMap R S r) * e') = 0
      rw [map_mul, map_sub, he', sub_mul, ← hem]
      have : s' s = qS (algebraMap R S r) := congrArg i hr.symm
      rw [this, sub_self]
  refine ⟨g * e', dvd_mul_right _ _, by rw [map_mul]; exact hg.mul hue, ?_⟩
  set h := g * e'
  let T := Localization.Away h
  have huT : IsUnit (algebraMap S T h) := IsLocalization.Away.algebraMap_isUnit h
  have hueT : IsUnit (algebraMap S T e') := by
    refine isUnit_of_mul_isUnit_right (x := algebraMap S T g) ?_
    rw [← map_mul]; exact huT
  let ψ : T →+* H := IsLocalization.Away.lift h (g := φ) (by rw [map_mul]; exact hg.mul hue)
  have hψ (s : S) : ψ (algebraMap S T s) = φ s := IsLocalization.Away.lift_eq h _ s
  have hRT (r : R) : algebraMap R T r = algebraMap S T (algebraMap R S r) :=
    IsScalarTower.algebraMap_apply R S T r
  let qT := Ideal.Quotient.mk (Ideal.span {(p : T)})
  have hsT (s : S) : ∃ r : R, qH (φ s) = qH (φ (algebraMap R S r)) ∧
      qT (algebraMap S T s) = qT (algebraMap R T r) := by
    obtain ⟨r, h1, h2⟩ := hmod s
    refine ⟨r, h1, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_)⟩
    have := map_dvd (algebraMap S T) h2
    rw [map_natCast, map_mul, hueT.dvd_mul_right, map_sub, ← hRT] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · have : Algebra.Etale S T := Algebra.Etale.of_isLocalizationAway h
    have : Algebra.Etale R T := Algebra.Etale.comp R S T
    exact (RingHom.etale_algebraMap (R := R) (S := T)).mpr this
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : (p : T) ∣ algebraMap R T x :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    have h2 := map_dvd ψ h1
    rw [map_natCast, hRT, hψ] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hi x h2))
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n, s, hy⟩ := IsLocalization.Away.surj h y
    obtain ⟨r, -, hr⟩ := hsT s
    obtain ⟨a, ha, ha'⟩ := hsT h
    obtain ⟨w, hw⟩ := (show IsUnit (φ h) by rw [map_mul]; exact hg.mul hue).exists_right_inv
    obtain ⟨b, hb⟩ := hs w
    have hab : (p : R) ∣ a * b - 1 := by
      apply hi
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change qH (φ (algebraMap R S (a * b - 1))) = 0
      have hb' : qH w = qH (φ (algebraMap R S b)) :=
        Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hb)
      simp only [map_sub, map_mul, map_one]
      rw [← ha, ← hb', ← map_mul, hw, map_one, sub_self]
    have hab' : qT (algebraMap R T a) * qT (algebraMap R T b) = 1 := by
      rw [← map_mul, ← map_mul, ← map_one qT]
      refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_)
      have := map_dvd (algebraMap R T) hab
      rwa [map_natCast, map_sub, map_one] at this
    refine ⟨Ideal.Quotient.mk _ (r * b ^ n), ?_⟩
    change qT (algebraMap R T (r * b^n)) = qT y
    have h3 := congrArg qT hy
    rw [map_mul, map_pow, ha', hr] at h3
    rw [map_mul, map_mul, map_pow, map_pow, ← h3, mul_assoc, ← mul_pow, hab', one_pow, mul_one]

end Refine

section Family
variable (p : ℕ) {R : CommRingCat.{u}} {A : Type u} [Preorder A] [Nonempty A] [IsDirected A (· ≤ ·)]
  {S : A ⥤ CommRingCat.{u}} (c : Cocone S) (t : (Functor.const A).obj R ⟶ S)

/-- Stages of a diagram with one element inverted. -/
private structure Stage : Type u where
  ix : A
  el : S.obj ix
  unit : IsUnit ((c.ι.app ix).hom el)
  special : SpecialNeighbourhood p (t.app ix ≫
    CommRingCat.ofHom (algebraMap (S.obj ix) (Localization.Away el)))

variable {p c t}
private abbrev Stage.ring (x : Stage p c t) : Type u := Localization.Away x.el

private def Stage.Le (x y : Stage p c t) : Prop :=
  ∃ h : x.ix ≤ y.ix, IsUnit (algebraMap (S.obj y.ix) y.ring ((S.map (homOfLE h)).hom x.el))

private def Stage.map {x y : Stage p c t} (h : x.Le y) : x.ring →+* y.ring :=
  IsLocalization.Away.lift x.el
    (g := (algebraMap (S.obj y.ix) y.ring).comp (S.map (homOfLE h.1)).hom) h.2

private theorem Stage.map_eq {x y : Stage p c t} (h : x.Le y) (s : S.obj x.ix) :
    Stage.map h (algebraMap _ x.ring s) = algebraMap _ y.ring ((S.map (homOfLE h.1)).hom s) :=
  IsLocalization.Away.lift_eq x.el _ s

private theorem trans_apply {i j k : A} (h : i ≤ j) (h' : j ≤ k) (s : S.obj i) :
    (S.map (homOfLE h')).hom ((S.map (homOfLE h)).hom s) = (S.map (homOfLE (h.trans h'))).hom s := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← S.map_comp]
  rfl

private theorem cocone_apply {i j : A} (h : i ≤ j) (s : S.obj i) :
    (c.ι.app j).hom ((S.map (homOfLE h)).hom s) = (c.ι.app i).hom s := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, c.w]

private instance stagePreorder : Preorder (Stage p c t) where
  le := Stage.Le
  le_refl x := ⟨le_rfl, by
    have : S.map (homOfLE (le_refl x.ix)) = 𝟙 _ := S.map_id _
    rw [this]
    exact IsLocalization.Away.algebraMap_isUnit x.el⟩
  le_trans x y z h h' := ⟨h.1.trans h'.1, by
    rw [← trans_apply h.1 h'.1, ← Stage.map_eq h']
    exact h.2.map _⟩

private def stages : Stage p c t ⥤ CommRingCat.{u} where
  obj x := CommRingCat.of x.ring
  map h := CommRingCat.ofHom (Stage.map (leOfHom h))
  map_id x := by
    refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (S := x.ring) (Submonoid.powers x.el)
      (RingHom.ext fun s ↦ ?_))
    refine (Stage.map_eq (le_refl x) s).trans ?_
    have : S.map (homOfLE (le_refl x.ix)) = 𝟙 _ := S.map_id _
    rw [this]; rfl
  map_comp {x y z} h h' := by
    refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (S := x.ring) (Submonoid.powers x.el)
      (RingHom.ext fun s ↦ ?_))
    refine (Stage.map_eq (leOfHom (h ≫ h')) s).trans ?_
    refine Eq.symm ((congrArg (Stage.map (leOfHom h')) (Stage.map_eq (leOfHom h) s)).trans ?_)
    rw [Stage.map_eq (leOfHom h'), trans_apply]

private def Stage.out (x : Stage p c t) : x.ring →+* c.pt :=
  IsLocalization.Away.lift x.el (g := (c.ι.app x.ix).hom) x.unit

private theorem Stage.out_eq (x : Stage p c t) (s : S.obj x.ix) :
    x.out (algebraMap _ x.ring s) = (c.ι.app x.ix).hom s := IsLocalization.Away.lift_eq x.el _ s

private def stagesCocone : Cocone (stages (p := p) (c := c) (t := t)) where
  pt := c.pt
  ι :=
    { app := fun x ↦ CommRingCat.ofHom x.out
      naturality := fun x y h ↦ by
        refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (S := x.ring) (Submonoid.powers x.el)
          (RingHom.ext fun s ↦ ?_))
        refine (congrArg y.out (Stage.map_eq (leOfHom h) s)).trans ?_
        rw [Stage.out_eq, cocone_apply]
        exact (x.out_eq s).symm }

private def structural : (Functor.const (Stage p c t)).obj R ⟶ stages (p := p) (c := c) (t := t) where
  app x := t.app x.ix ≫ CommRingCat.ofHom (algebraMap (S.obj x.ix) x.ring)
  naturality x y h := by
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    symm
    refine (Stage.map_eq (leOfHom h) ((t.app x.ix).hom r)).trans ?_
    have := congrArg (fun q ↦ q.hom r) (t.naturality (homOfLE (leOfHom h).1))
    exact congrArg (algebraMap _ y.ring) this.symm

/-- Every element which is invertible in the colimit divides one whose localization is a
neighbourhood of the special fibre. -/
private def Refines (p : ℕ) {R : CommRingCat.{u}} {A : Type u} [Preorder A]
    {S : A ⥤ CommRingCat.{u}} (c : Cocone S) (t : (Functor.const A).obj R ⟶ S) : Prop :=
  ∀ (a : A) (g : S.obj a), IsUnit ((c.ι.app a).hom g) → ∃ g' : S.obj a, g ∣ g' ∧
  IsUnit ((c.ι.app a).hom g') ∧ SpecialNeighbourhood p (t.app a ≫
    CommRingCat.ofHom (algebraMap (S.obj a) (Localization.Away g')))

private theorem above (hsp : Refines p c t) (x y : Stage p c t) (a : A) (hx : x.ix ≤ a) (hy : y.ix ≤ a) :
    ∃ z : Stage p c t, z.ix = a ∧ x ≤ z ∧ y ≤ z := by
  let gx := (S.map (homOfLE hx)).hom x.el
  let gy := (S.map (homOfLE hy)).hom y.el
  obtain ⟨g, hd, hu, hs⟩ := hsp a (gx * gy) (by
    rw [map_mul, cocone_apply, cocone_apply]; exact x.unit.mul y.unit)
  have hg : IsUnit (algebraMap (S.obj a) (Localization.Away g) (gx * gy)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit g)
  rw [map_mul] at hg
  exact ⟨⟨a, g, hu, hs⟩, rfl, ⟨hx, isUnit_of_mul_isUnit_left hg⟩,
    ⟨hy, isUnit_of_mul_isUnit_right hg⟩⟩

private theorem directed (hsp : Refines p c t) : IsDirected (Stage p c t) (· ≤ ·) := ⟨fun x y ↦ by
  obtain ⟨a, hx, hy⟩ := exists_ge_ge x.ix y.ix
  obtain ⟨z, -, hz⟩ := above hsp x y a hx hy
  exact ⟨z, hz⟩⟩

private theorem some_stage (hsp : Refines p c t) (a : A) : ∃ x : Stage p c t, x.ix = a := by
  obtain ⟨g, -, hu, hs⟩ := hsp a 1 (by rw [map_one]; exact isUnit_one)
  exact ⟨⟨a, g, hu, hs⟩, rfl⟩

/-- The map of a cocone out of an original stage. -/
private def leg (s : Cocone (stages (p := p) (c := c) (t := t))) (a : A) (x : Stage p c t)
    (h : a ≤ x.ix) : S.obj a ⟶ s.pt :=
  S.map (homOfLE h) ≫ CommRingCat.ofHom (algebraMap (S.obj x.ix) x.ring) ≫ s.ι.app x

private theorem leg_mono (s : Cocone (stages (p := p) (c := c) (t := t))) (a : A)
    (x y : Stage p c t) (h : a ≤ x.ix) (hxy : x ≤ y) : leg s a x h = leg s a y (h.trans hxy.1) := by
  refine CommRingCat.hom_ext (RingHom.ext fun q ↦ ?_)
  have h1 := congrArg (fun k ↦ k.hom (algebraMap _ x.ring ((S.map (homOfLE h)).hom q)))
    (s.w (homOfLE hxy))
  refine h1.symm.trans ?_
  refine congrArg (s.ι.app y).hom ?_
  refine (Stage.map_eq hxy _).trans ?_
  exact congrArg (algebraMap _ y.ring) (trans_apply h hxy.1 q)

private theorem leg_eq (hsp : Refines p c t) (s : Cocone (stages (p := p) (c := c) (t := t))) (a : A)
    (x y : Stage p c t) (h : a ≤ x.ix) (h' : a ≤ y.ix) : leg s a x h = leg s a y h' := by
  obtain ⟨z, hx, hy⟩ := (directed hsp).directed x y
  rw [leg_mono s a x z h hx, leg_mono s a y z h' hy]

private theorem stages_colimit (hsp : Refines p c t) (hc : IsColimit c) :
    Nonempty (IsColimit (stagesCocone (p := p) (c := c) (t := t))) := by
  choose σ hσ using some_stage hsp
  let d (s : Cocone (stages (p := p) (c := c) (t := t))) : Cocone S :=
    { pt := s.pt
      ι := { app := fun a ↦ leg s a (σ a) (hσ a).ge
             naturality := fun a b h ↦ by
              refine Eq.trans ?_ (Category.comp_id _).symm
              rw [leg_eq hsp s a (σ a) (σ b) _ ((leOfHom h).trans (hσ b).ge)]
              unfold leg
              rw [← Category.assoc, ← S.map_comp]
              rfl } }
  refine ⟨{ desc := fun s ↦ hc.desc (d s), fac := fun s x ↦ ?_, uniq := fun s m hm ↦ ?_ }⟩
  · refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (S := x.ring) (Submonoid.powers x.el)
      (RingHom.ext fun q ↦ ?_))
    refine (congrArg (hc.desc (d s)).hom (x.out_eq q)).trans ?_
    refine (congrArg (fun k ↦ k.hom q) (hc.fac (d s) x.ix)).trans ?_
    refine (congrArg (fun k ↦ k.hom q) (leg_eq hsp s x.ix (σ x.ix) x _ le_rfl)).trans ?_
    have : S.map (homOfLE (le_refl x.ix)) = 𝟙 _ := S.map_id _
    unfold leg
    rw [this]; rfl
  · refine hc.uniq (d s) m fun a ↦ ?_
    refine CommRingCat.hom_ext (RingHom.ext fun q ↦ ?_)
    let q' := (S.map (homOfLE (hσ a).ge)).hom q
    refine Eq.trans ?_ (congrArg (fun k ↦ k.hom (algebraMap _ (σ a).ring q')) (hm (σ a)))
    refine congrArg m.hom ?_
    refine Eq.symm (((σ a).out_eq q').trans ?_)
    exact cocone_apply _ q

/-- The localized stages present the same colimit. -/
private theorem presentation (hsp : Refines p c t) (hc : IsColimit c) (w : R ⟶ c.pt)
    (hw : ∀ a, t.app a ≫ c.ι.app a = w) :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (F : I ⥤ CommRingCat.{u}) (v : (Functor.const I).obj R ⟶ F)
      (e : F ⟶ (Functor.const I).obj c.pt),
      Nonempty (IsColimit (Cocone.mk c.pt e)) ∧ (∀ i, SpecialNeighbourhood p (v.app i)) ∧
      ∀ i, v.app i ≫ e.app i = w := by
  have hn : Nonempty (Stage p c t) := ⟨(some_stage hsp (Classical.arbitrary A)).choose⟩
  refine ⟨Stage p c t, inferInstance, hn, directed hsp, stages, structural, stagesCocone.ι,
    stages_colimit hsp hc, fun x ↦ x.special, fun x ↦ ?_⟩
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
  refine (x.out_eq ((t.app x.ix).hom r)).trans ?_
  exact congrArg (fun k ↦ k.hom r) (hw x.ix)

end Family

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The henselization of a ring along `p`. -/
public def hens (p : ℕ) (R : CommRingCat.{u}) : CommRingCat.{u} :=
  CommRingCat.of (henselization R (Ideal.span {(p : R)}))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The structure map of the henselization along `p`. -/
public def toHens (p : ℕ) (R : CommRingCat.{u}) : R ⟶ hens p R :=
  CommRingCat.ofHom (algebraMap R (henselization R (Ideal.span {(p : R)})))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A ring map is an isomorphism modulo every power
of `p`. -/
@[expose] public def IsoModPowers (p : ℕ) {R S : CommRingCat.{u}} (f : R ⟶ S) : Prop :=
  (∀ (n : ℕ) (x : R), (p : S)^n ∣ f.hom x → (p : R)^n ∣ x) ∧
    (∀ (n : ℕ) (y : S), ∃ x : R, (p : S)^n ∣ y - f.hom x)

private theorem map_span (p : ℕ) {A B : Type u} [CommRing A] [CommRing B] (l : A →+* B) :
    (Ideal.span {(p : A)}).map l = Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The henselization along `p` is a henselian pair. -/
public theorem hens_pair (p : ℕ) (R : CommRingCat.{u}) :
    HenselianPair (hens p R) (Ideal.span {(p : hens p R)}) := by
  have := henselianPair_henselization R (Ideal.span {(p : R)})
  rwa [map_span] at this

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Henselization along `p` changes nothing modulo
powers of `p`. -/
public theorem hens_iso_mod (p : ℕ) (R : CommRingCat.{u}) : IsoModPowers p (toHens p R) := by
  have h := (flat_and_bijective_quotientMap_pow_of_ind_etale R (Ideal.span {(p : R)})
    (henselization R (Ideal.span {(p : R)})) (ind_henselization R _)
    (bijective_quotientMap_henselization R _)).2
  have e (n : ℕ) : (Ideal.span {(p : R)} ^ n).map (algebraMap R (henselization R
      (Ideal.span {(p : R)}))) = Ideal.span {(p : henselization R (Ideal.span {(p : R)}))^n} := by
    rw [Ideal.map_pow, map_span, Ideal.span_singleton_pow]
  constructor
  · intro n x hx
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (h n).1
    rw [map_zero, Ideal.quotientMap_mk]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [e]
    exact Ideal.mem_span_singleton.mpr hx
  · intro n y
    obtain ⟨x, hx⟩ := (h n).2 (Ideal.Quotient.mk _ y)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk] at hx
    have := Ideal.Quotient.eq.mp hx.symm
    rw [e] at this
    exact ⟨x, Ideal.mem_span_singleton.mp this⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The henselization along `p` is a directed colimit
of étale neighbourhoods of the special fibre. -/
public theorem hens_presentation (p : ℕ) (R : CommRingCat.{u}) :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (F : I ⥤ CommRingCat.{u}) (v : (Functor.const I).obj R ⟶ F)
      (e : F ⟶ (Functor.const I).obj (hens p R)),
      Nonempty (IsColimit (Cocone.mk (hens p R) e)) ∧ (∀ i, SpecialNeighbourhood p (v.app i)) ∧
      ∀ i, v.app i ≫ e.app i = toHens p R := by
  obtain ⟨J, _, _, pres, hp⟩ := ind_henselization R (Ideal.span {(p : R)})
  obtain ⟨A, _, _, _, G, _⟩ := IsFiltered.exists_directed J
  let U : CommAlgCat.{u} R ⥤ CommRingCat.{u} :=
    (commAlgCatEquivUnder R).functor ⋙ Under.forget R
  let D := G ⋙ pres.diag
  let c₀ : Cocone D := (Cocone.mk _ pres.ι).whisker G
  have hc₀ : IsColimit c₀ := (Functor.Final.isColimitWhiskerEquiv G _).symm pres.isColimit
  have : PreservesColimitsOfShape A U := by unfold U; infer_instance
  let t : (Functor.const A).obj R ⟶ D ⋙ U :=
    { app := fun a ↦ CommRingCat.ofHom (algebraMap R (D.obj a))
      naturality := fun a b h ↦ CommRingCat.hom_ext (RingHom.ext fun r ↦
        ((D.map h).hom.commutes r).symm) }
  have hmod := hens_iso_mod p R
  have hj (y : hens p R) : IsUnit (1 + (p : hens p R) * y) := by
    refine Ideal.isUnit_of_sub_one_mem_jacobson _ ?_
    rw [add_sub_cancel_left, ← Ideal.jacobson_bot]
    exact (hens_pair p R).1 (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self _))
  have hw (a : A) : t.app a ≫ (U.mapCocone c₀).ι.app a = toHens p R :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ (c₀.ι.app a).hom.commutes r)
  have hw' (a : A) (r : R) : ((U.mapCocone c₀).ι.app a).hom (algebraMap R (D.obj a) r) =
    (toHens p R).hom r := congrArg (fun k ↦ k.hom r) (hw a)
  refine presentation (p := p) (c := U.mapCocone c₀) (t := t) (fun a g hg ↦ ?_)
    (isColimitOfPreserves U hc₀) (toHens p R) hw
  have : Algebra.Etale R (D.obj a) := hp (G.obj a)
  obtain ⟨g', h1, h2, h3⟩ := refine_special (R := R) (S := D.obj a) (H := hens p R) p
    ((U.mapCocone c₀).ι.app a).hom (fun r hr ↦ by
      have := hmod.1 1 r (by rw [pow_one]; exact (hw' a r) ▸ hr)
      rwa [pow_one] at this) (fun y ↦ by
      obtain ⟨r, hr⟩ := hmod.2 1 y
      exact ⟨r, by rw [pow_one] at hr; exact (hw' a r) ▸ hr⟩) hj g hg
  exact ⟨g', h1, h2, h3⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Cochains with support in the special fibre
compute the same cohomology for `R` and for its henselization along `p`. No arc descent is
used. -/
public theorem hensel_quasi (p m : ℕ) [NeZero m] (R : CommRingCat.{u}) :
    QuasiIso ((supported p (etale.{u} m)).map (toHens p R)) := by
  obtain ⟨I, _, _, _, F, v, e, ⟨hc⟩, hs, hw⟩ := hens_presentation p R
  exact supported_quasi_colimit p m (Cocone.mk _ e) hc v (fun i ↦ excision p m (hs i)) _ hw

end Masullo.Complete.BettiLattices.FormalGluing.Support
