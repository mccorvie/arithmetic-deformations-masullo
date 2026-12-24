module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Cover
public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Local

/-! # Comparing open restrictions with substitutions of generating lists

The maps to list presentations over a principal open factor through
the localization of the original list nerve. The factorization works
in both precision variables and is unique, so it commutes with further
changes of presentation.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent

open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open TestPull Presented
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

namespace Thickening
section
variable {K : Type} [SmallCategory K] {A B : Kᵒᵖ ⥤ CommRingCat.{0}} {R : Type} [CommRing R]
  (d : Thickening A R) (r : R)

/-- A map out of a localized system is determined on the original system. -/
theorem localize_ext {f g : d.openRings r ⟶ B}
    (h : d.localize r ≫ f = d.localize r ≫ g) : f = g := by
  refine NatTrans.ext (funext fun i => CommRingCat.hom_ext ?_)
  apply IsLocalization.ringHom_ext (S := Localization.Away (d.rep i r)) (Submonoid.powers (d.rep i r))
  exact congrArg CommRingCat.Hom.hom (NatTrans.congr_app h i)

/-- Universal property for a morphism of the entire diagram. -/
def lift (f : A ⟶ B) (h : ∀ i, IsUnit (f.app i (d.rep i r))) : d.openRings r ⟶ B where
  app i := CommRingCat.ofHom
    (IsLocalization.Away.lift (g := (f.app i).hom) (d.rep i r) (h i))
  naturality i j g := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (S := Localization.Away (d.rep i r))
      (Submonoid.powers (d.rep i r))
    refine RingHom.ext fun x => ?_
    let u (k) : Localization.Away (d.rep k r) →+* B.obj k :=
      IsLocalization.Away.lift (g := (f.app k).hom) (d.rep k r) (h k)
    have hu (k) (y : A.obj k) : u k (algebraMap (A.obj k) (Localization.Away (d.rep k r)) y) =
        f.app k y := IsLocalization.Away.lift_eq _ _ _
    exact (congrArg (u j) (d.awayMap_mk g r x)).trans ((hu j _).trans
      ((CategoryTheory.congr_fun (f.naturality g) x).trans (congrArg (B.map g) (hu i x).symm)))

theorem localize_lift (f : A ⟶ B) (h : ∀ i, IsUnit (f.app i (d.rep i r))) :
    d.localize r ≫ d.lift r f h = f := by
  refine NatTrans.ext (funext fun i => CommRingCat.hom_ext ?_)
  exact IsLocalization.Away.lift_comp (g := (f.app i).hom)
    (S := Localization.Away (d.rep i r)) (d.rep i r) (h i)

theorem reindex_unit {C : Kᵒᵖ ⥤ CommRingCat.{0}} (e : C = A) (f : A ⟶ B)
    (h : ∀ i x, d.aug i x = r → IsUnit (f.app i x)) (i) :
    IsUnit ((eqToHom e ≫ f).app i ((d.reindex e).rep i r)) := by
  subst C
  exact h i (d.rep i r) (d.aug_rep i r)

def reindexedLift {C : Kᵒᵖ ⥤ CommRingCat.{0}} (e : C = A) (f : A ⟶ B)
    (h : ∀ i x, d.aug i x = r → IsUnit (f.app i x)) : (d.reindex e).openRings r ⟶ B :=
  (d.reindex e).lift r (eqToHom e ≫ f) (d.reindex_unit r e f h)

theorem localize_reindexedLift {C : Kᵒᵖ ⥤ CommRingCat.{0}} (e : C = A) (f : A ⟶ B)
    (h : ∀ i x, d.aug i x = r → IsUnit (f.app i x)) :
    (d.reindex e).localize r ≫ d.reindexedLift r e f h = eqToHom e ≫ f :=
  (d.reindex e).localize_lift r _ _

end
end Thickening

section
variable {M N A B : Type} [CommRing M] [CommRing N] [CommRing A] [CommRing B]

private theorem representative (π : M →+* A) (ρ : M →+* B) (f : A →+* B)
    (s : Set A) (hs : Algebra.adjoin ℤ s = ⊤)
    (h : ∀ a ∈ s, ∃ x, π x = a ∧ ρ x = f a) (a : A) :
    ∃ x, π x = a ∧ ρ x = f a := by
  have ha : a ∈ Algebra.adjoin ℤ s := by rw [hs]; exact Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun a _ => ∃ x, π x = a ∧ ρ x = f a)
    h ?_ ?_ ?_ ha
  · intro z
    refine ⟨z, ?_, ?_⟩
    · rw [map_intCast]
      rfl
    · rw [map_intCast]
      exact (map_intCast f z).symm
  · rintro x y _ _ ⟨v, hv, h'⟩ ⟨w, hw, h''⟩
    exact ⟨v+w, by rw [map_add, hv, hw], by rw [map_add, h', h'', map_add]⟩
  · rintro x y _ _ ⟨v, hv, h'⟩ ⟨w, hw, h''⟩
    exact ⟨v*w, by rw [map_mul, hv, hw], by rw [map_mul, h', h'', map_mul]⟩

private theorem lifted_unit (π : M →+* A) (ρ : N →+* B) (g : M →+* N) (f : A →+* B)
    (hπ : ∀ x, π x = 0 → IsNilpotent x) (hρ : ∀ y, ρ y = 0 → IsNilpotent y)
    (hr : Function.Surjective ρ) (a : A) (ha : IsUnit (f a))
    (u : ∃ x, π x = a ∧ ρ (g x) = f a) (x : M) (hx : π x = a) : IsUnit (g x) := by
  obtain ⟨z, hz, hg⟩ := u
  obtain ⟨y, hy⟩ := hr (↑ha.unit⁻¹)
  have hn := hρ (g z * y - 1) (by rw [map_sub, map_mul, hg, hy, ha.mul_val_inv, map_one, sub_self])
  have hu : IsUnit (g z * y) := by simpa only [sub_add_cancel] using hn.isUnit_add_one
  have he := (hπ (x-z) (by rw [map_sub, hx, hz, sub_self])).map g
  rw [map_sub] at he
  simpa only [sub_add_cancel] using he.isUnit_add_right_of_commute
    (isUnit_of_mul_isUnit_left hu) (Commute.all _ _)

end

section
variable {P Q T : Presented}

private theorem denominator (f : P ⟶ Q) (r : P.ring.obj) (h : IsUnit (f.base.hom r))
    (t : Shape) (x : P.levels.obj t) (hx : chartAug (listLabel P.ring P.list) t x = r) :
    IsUnit ((substMod f).app t x) := by
  let a := listLabel P.ring P.list
  let b := listLabel Q.ring Q.list
  let g := ((substMod f).app t).hom
  refine lifted_unit (chartAug a t) (chartAug b t) g f.base.hom.hom
    (chartAug_nil a t) (chartAug_nil b t) (chartAug_surjective b t) r h ?_ x hx
  refine representative (A := P.ring.obj) (B := Q.ring.obj) (chartAug a t) ((chartAug b t).comp g) f.base.hom.hom
    (P.list.val : Set P.ring.obj) P.list.property ?_ r
  intro z hz
  let v : P.list.val := ⟨z, hz⟩
  exact ⟨chartPoint a t 0 v, chartAug_point a t 0 v,
    (congrArg (chartAug b t) (substMod_symbol f t 0 v)).trans (chartAug_point b t 0 _)⟩

/-- The original two-precision substitution on the uncurried list diagram. -/
@[expose] def direct (f : P ⟶ Q) : listRings P.ring P.list ⟶
    (opOpEquivalence Shape).functor ⋙ Q.levels :=
  eqToHom (listRings_eq P.ring P.list) ≫ Functor.whiskerLeft (opOpEquivalence Shape).functor (substMod f)

/-- Factor a substitution whose target lies over a principal open through
the actual localized rings in the descent diagram. -/
def throughOpen (f : P ⟶ Q) (r : P.ring.obj) (h : IsUnit (f.base.hom r)) :
    (listThickening P.ring P.list).openRings r ⟶ (opOpEquivalence Shape).functor ⋙ Q.levels :=
  (levelThickening P.ring P.list).reindexedLift r (listRings_eq P.ring P.list)
    (Functor.whiskerLeft (opOpEquivalence Shape).functor (substMod f))
    (fun i => denominator f r h i.unop.unop)

theorem throughOpen_eq (f : P ⟶ Q) (r : P.ring.obj) (h : IsUnit (f.base.hom r)) :
    (listThickening P.ring P.list).localize r ≫ throughOpen f r h = direct f := by
  exact (levelThickening P.ring P.list).localize_reindexedLift r (listRings_eq P.ring P.list)
    (Functor.whiskerLeft (opOpEquivalence Shape).functor (substMod f))
    (fun i => denominator f r h i.unop.unop)

/-- Substitutions on a refinement agree strictly after passing through
the localization, including all changes of simplex and precision. -/
theorem throughOpen_comp (f : P ⟶ Q) (g : Q ⟶ T) (r : P.ring.obj)
    (h : IsUnit (f.base.hom r)) (k : IsUnit ((f ≫ g).base.hom r)) :
    throughOpen f r h ≫ Functor.whiskerLeft (opOpEquivalence Shape).functor (substMod g) =
      throughOpen (f ≫ g) r k := by
  apply (listThickening P.ring P.list).localize_ext r
  rw [← Category.assoc, throughOpen_eq, throughOpen_eq]
  unfold direct
  rw [substMod_comp]
  exact Category.assoc (eqToHom (listRings_eq P.ring P.list))
    (Functor.whiskerLeft (opOpEquivalence Shape).functor (substMod f))
    (Functor.whiskerLeft (opOpEquivalence Shape).functor (substMod g))

end

section
open ListDescent
variable {K : Type} [SmallCategory K] {A B C : Kᵒᵖ ⥤ CommRingCat.{0}}
    {f : A ⟶ B} {g : B ⟶ C} {t : A ⟶ C}

private def comparePull (P : Extension f) (Q : Extension g) (H : Extension t)
    (e : f ≫ g = t) : P.push ⋙ Q.push ≅ H.push :=
  compareFunctor (F := 𝟭 _) (f := t)
    (fun X => (Move.unit P X).comp (Move.unit Q _) e)
    (Move.unit H)
    (fun l i x => (Q.on_maps (P.push.map l) i _).trans
      (congrArg ((Move.unit Q _).app i) (P.on_maps l i x)))
    (fun l => H.on_maps l)

private def compareCover (P : Extension f) (Q : Extension g) (H : Extension t)
    (e : f ≫ g = t) (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    EtaleData.compare P h ⋙ EtaleData.forgetData f ⋙ Q.push ≅ H.push :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (EtaleData.compare_forget P h)) Q.push ≪≫
    comparePull P Q H e

end

section
variable {P Q : Presented} (f : P ⟶ Q)
    (s : Finset P.ring.obj) (r : s)

/-- Read a covering diagram in a specified presentation of a test
over one of the opens. -/
@[expose] def onOpen (h : IsUnit (f.base.hom r.val)) :
    (listThickening P.ring P.list).cover s ⟶ (opOpEquivalence Shape).functor ⋙ Q.levels :=
  (listThickening P.ring P.list).component s r ≫ throughOpen f r h

theorem projection_onOpen (h : IsUnit (f.base.hom r.val)) :
    (listThickening P.ring P.list).projection s ≫ onOpen f s r h = direct f := by
  unfold onOpen
  rw [← Category.assoc, Thickening.projection_component, throughOpen_eq f r.val h]

/-- Evaluating the descended system on a chart over one member of
the cover is the original substitution on all finite modules and maps. -/
def restrictPrincipal_onOpen (hs : Ideal.span (s : Set P.ring.obj) = ⊤)
    (h : IsUnit (f.base.hom r.val)) (L : Extension (onOpen f s r h)) (D : Extension (direct f)) :
    restrictPrincipal P.ring P.list s hs ⋙
        EtaleData.forgetData ((listThickening P.ring P.list).projection s) ⋙ L.push ≅
      evalList P.ring P.list ⋙ (listLimit P.ring P.list).inverse ⋙ D.push := by
  let a := evalList P.ring P.list
  let b := (listLimit P.ring P.list).inverse
  let d := listThickening P.ring P.list
  let E := (exists_extension (d.projection s)).some
  let c := EtaleData.compare E (d.projection_ff s hs)
  let k := EtaleData.forgetData (d.projection s) ⋙ L.push
  exact Functor.associator a (b ⋙ c) k ≪≫ Functor.isoWhiskerLeft a
    (Functor.associator b c k ≪≫ Functor.isoWhiskerLeft b
      (compareCover E L D (projection_onOpen f s r h) (d.projection_ff s hs)))

end
end Masullo.Complete.Crystals.EtaleDescent
