module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Loc
import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Prism_Imports

/-!
# Relative extension on the prisms of the mapping simplex

Paper: HinichDK, §2.2.5, p. 20. Extension on a product is needed with both
a subface and a subfamily prescribed. The pushout-product of their inclusions
is mono, so the strict localization property applies to the union.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeNerve

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open SSet TauCeti
open MorphismProperty (monomorphisms)
open scoped Simplicial

universe u
variable {A B K L S T Y : SSet.{u}}

section Transpose

private def flip (f : A ⊗ T ⟶ (ihom L).obj Y) : T ⊗ L ⟶ (ihom A).obj Y :=
  curry ((α_ A T L).inv ≫ (β_ _ _).hom ≫ uncurry f)

private theorem flip_injective : Function.Injective
    (flip (A := A) (T := T) (L := L) (Y := Y)) := by
  intro f g h
  unfold flip at h
  apply uncurry_injective
  exact (cancel_epi _).mp ((cancel_epi _).mp (curry_injective h))

private theorem flip_surjective : Function.Surjective
    (flip (A := A) (T := T) (L := L) (Y := Y)) := by
  intro g
  refine ⟨curry ((β_ _ _).inv ≫ (α_ A T L).hom ≫ uncurry g), ?_⟩
  simp only [flip, uncurry_curry, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, curry_uncurry]

private theorem flip_left (q : A ⟶ B) (g : B ⊗ T ⟶ (ihom L).obj Y) :
    flip (q ▷ T ≫ g) = flip g ≫ (pre q).app Y := by
  apply uncurry_injective
  rw [uncurry_pre_app, flip, flip, uncurry_curry, uncurry_curry, uncurry_natural_left]
  rfl

private theorem flip_right (j : S ⟶ T) (g : A ⊗ T ⟶ (ihom L).obj Y) :
    flip (A ◁ j ≫ g) = j ▷ L ≫ flip g := by
  apply uncurry_injective
  rw [uncurry_natural_left, flip, flip, uncurry_curry, uncurry_curry, uncurry_natural_left]
  rfl

private theorem flip_pre (i : K ⟶ L) (g : A ⊗ T ⟶ (ihom L).obj Y) :
    flip (g ≫ (pre i).app Y) = T ◁ i ≫ flip g := by
  apply uncurry_injective
  rw [uncurry_natural_left, flip, flip, uncurry_curry, uncurry_curry, uncurry_pre_app]
  rfl

private theorem flip_vertex (g : A ⊗ T ⟶ (ihom L).obj Y) (v : (T ⊗ L : SSet) _⦋0⦌) :
    ihomObj₀Equiv A Y ((flip g).app _ v) =
      lift (𝟙 A) (SSet.const v.1) ≫ g ≫ evalAt v.2 Y := by
  rw [ihomObj₀Equiv_app, flip, uncurry_curry, ← curry_uncurry g, curry_evalAt, uncurry_curry]
  rfl

end Transpose

section Lifting

private theorem joint_lift {X Z : SSet.{u}} {p : X ⟶ Z}
    (hp : (monomorphisms SSet.{u}).rlp p) (i : S ⟶ T) [Mono i] (j : K ⟶ L) [Mono j]
    (f : T ⊗ L ⟶ Z) (g : T ⊗ K ⟶ X) (h : S ⊗ L ⟶ X)
    (hg : g ≫ p = T ◁ j ≫ f) (hh : h ≫ p = i ▷ L ≫ f)
    (e : i ▷ K ≫ g = S ◁ j ≫ h) :
    ∃ l : T ⊗ L ⟶ X, l ≫ p = f ∧ T ◁ j ≫ l = g ∧ i ▷ L ≫ l = h := by
  let P := CategoryTheory.Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have : Mono (Arrow.mk i).hom := inferInstanceAs (Mono i)
  have : Mono (Arrow.mk j).hom := inferInstanceAs (Mono j)
  have : Adhesive SSet.{u} := inferInstanceAs (Adhesive (SimplexCategoryᵒᵖ ⥤ Type u))
  have hP : Mono P.ι := inferInstanceAs (Mono (Arrow.mk i □ Arrow.mk j).hom)
  let a := P.isPushout.desc g h e
  have sq : CommSq a P.ι p f := ⟨P.hom_ext
    (by simp only [a, IsPushout.inl_desc_assoc, P.inl_ι_assoc, curriedTensor_obj_map, hg])
    (by simp only [a, IsPushout.inr_desc_assoc, P.inr_ι_assoc, curriedTensor_map_app, hh])⟩
  have := hp P.ι hP
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · have H : T ◁ j = P.inl ≫ P.ι := P.inl_ι.symm
    rw [H, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  · have H : i ▷ L = P.inr ≫ P.ι := P.inr_ι.symm
    rw [H, Category.assoc, sq.fac_left, IsPushout.inr_desc]

end Lifting

section Relative

variable [Quasicategory Y] (X : MarkedSSet.{u})
/-- The unit with the underlying simplicial set as its explicit source. -/
@[expose] def unitMap : X.toSSet ⟶ functorialLoc.obj X := localizationMap.app X

theorem unitMap_loc : IsLocalization (unitMap X) X.marked :=
  localizationMap_isLocalization X

private theorem unitMap_rlp :
    (monomorphisms SSet.{u}).rlp (functorsInverting.precomp (unitMap X)
      (unitMap_loc X).isIso_homotopyCategoryHomMk_map Y) :=
  localizationMap_rlp X Y

local notation "q" => unitMap X
local notation "W" => X.marked
local notation "Z" => functorsInverting W Y

/-- A family of functors on a prism inverts each vertical copy of the markings. -/
@[expose] def InvertsOn (f : X.toSSet ⊗ T ⟶ (ihom L).obj Y) : Prop :=
  ∀ (t : T _⦋0⦌) (w : X.toSSet _⦋1⦌), w ∈ W →
    ((Edge.mk' w).map (lift (𝟙 _) (SSet.const t) ≫ f)).IsEquivalence

private theorem flip_range (f : X.toSSet ⊗ T ⟶ (ihom L).obj Y) (hf : InvertsOn X f) :
    Subcomplex.range (flip f) ≤ Z := by
  rintro k _ ⟨x,rfl⟩
  rw [mem_functorsInverting_obj_iff]
  intro a w hw
  rw [← NatTrans.naturality_apply]
  let v := (T ⊗ L : SSet).map a.op x
  rw [flip_vertex]
  exact (Edge.isEquivalence_iff_of_edge_eq (e' :=
    ((Edge.mk' w).map (lift (𝟙 _) (SSet.const v.1) ≫ f)).map (evalAt v.2 Y)) rfl).2
    ((hf v.1 w hw).map _)

/-- Relative product localization. A family extends across the localized
prism with prescribed restriction both on a subface and on a subfamily. -/
theorem prism_lift (i : S ⟶ T) [Mono i] (j : K ⟶ L) [Mono j]
    (f : X.toSSet ⊗ T ⟶ (ihom L).obj Y)
    (g : functorialLoc.obj X ⊗ T ⟶ (ihom K).obj Y)
    (h : functorialLoc.obj X ⊗ S ⟶ (ihom L).obj Y)
    (hf : InvertsOn X f)
    (hg : q ▷ T ≫ g = f ≫ (pre j).app Y)
    (hh : q ▷ S ≫ h = X.toSSet ◁ i ≫ f)
    (e : functorialLoc.obj X ◁ i ≫ g = h ≫ (pre j).app Y) :
    ∃ l : functorialLoc.obj X ⊗ T ⟶ (ihom L).obj Y,
      q ▷ T ≫ l = f ∧ l ≫ (pre j).app Y = g ∧ functorialLoc.obj X ◁ i ≫ l = h := by
  obtain ⟨r,hr,hg',hh'⟩ := joint_lift (unitMap_rlp X (Y := Y)) i j
    (Subcomplex.lift _ (flip_range X f hf)) (flip g) (flip h)
    (by rw [← cancel_mono (Z).ι, Category.assoc, functorsInverting.precomp_ι, Category.assoc,
      Subcomplex.lift_ι, ← flip_left, hg, flip_pre])
    (by rw [← cancel_mono (Z).ι, Category.assoc, functorsInverting.precomp_ι, Category.assoc,
      Subcomplex.lift_ι, ← flip_left, hh, flip_right])
    (by rw [← flip_right, e, flip_pre])
  obtain ⟨l,rfl⟩ := flip_surjective r
  refine ⟨l, flip_injective ?_, flip_injective ?_, flip_injective ?_⟩
  · rw [flip_left, ← functorsInverting.precomp_ι _ (unitMap_loc X).isIso_homotopyCategoryHomMk_map,
      ← Category.assoc, hr, Subcomplex.lift_ι]
  · rw [flip_pre, hg']
  · rw [flip_right, hh']

/-- Product localization without a prescribed subface. -/
theorem product_lift (j : K ⟶ L) [Mono j]
    (f : X.toSSet ⊗ T ⟶ (ihom L).obj Y)
    (g : functorialLoc.obj X ⊗ T ⟶ (ihom K).obj Y)
    (hf : InvertsOn X f) (hg : q ▷ T ≫ g = f ≫ (pre j).app Y) :
    ∃ l : functorialLoc.obj X ⊗ T ⟶ (ihom L).obj Y,
      q ▷ T ≫ l = f ∧ l ≫ (pre j).app Y = g := by
  let p := functorsInverting.precomp q
    (unitMap_loc X).isIso_homotopyCategoryHomMk_map Y
  have sq : CommSq (flip g) (T ◁ j) p (Subcomplex.lift _ (flip_range X f hf)) := by
    constructor
    rw [← cancel_mono (Z).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι]
    unfold p
    rw [functorsInverting.precomp_ι, ← flip_left, hg, flip_pre]
  have := unitMap_rlp X (Y := Y) (T ◁ j) ((tensorLeft T).map_mono j)
  obtain ⟨l,hl⟩ := flip_surjective sq.lift
  refine ⟨l, flip_injective ?_, flip_injective ?_⟩
  · rw [flip_left, hl, ← functorsInverting.precomp_ι _ (unitMap_loc X).isIso_homotopyCategoryHomMk_map,
      ← Category.assoc, sq.fac_right, Subcomplex.lift_ι]
  · rw [flip_pre, hl, sq.fac_left]

end Relative

end Masullo.Complete.EInfinity.RelativeNerve
