module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Tower
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalMonoidal

/-! # Inherited coordinates and list substitutions

The comparison is made on the images of the two parts of the framed
pushout. The receiving list can be any enlargement containing the images.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Presented EtaleDescent
open Masullo.ADII.Site.Frame.TaylorEquivalence
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J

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

private theorem diff (π : M →+* A) (ρ : N →+* B) (g : M →+* N) (f : A →+* B)
    (hπ : ∀ x, π x = 0 → IsNilpotent x) (hρ : ∀ y, ρ y = 0 → IsNilpotent y)
    (x : M) (y : N) (h : ρ y = f (π x))
    (rep : ∃ z, π z = π x ∧ ρ (g z) = f (π x)) : IsNilpotent (g x - y) := by
  obtain ⟨z,hz,hg⟩ := rep
  have hn := (hπ (x-z) (by rw [map_sub,hz,sub_self])).map g
  rw [map_sub] at hn
  have hn' := hρ (g z - y) (by rw [map_sub,hg,h,sub_self])
  exact (sub_add_sub_cancel _ _ _ : g x - g z + (g z - y) = g x - y) ▸
    (Commute.all _ _).isNilpotent_add hn hn'

end

private theorem subst_nil {P Q : Presented} (f : P ⟶ Q) (t : Shape)
    (x : P.levels.obj t) (y : Q.levels.obj t)
    (h : chartAug (listLabel Q.ring Q.list) t y =
      f.base.hom (chartAug (listLabel P.ring P.list) t x)) :
    IsNilpotent ((substMod f).app t x - y) := by
  let a := listLabel P.ring P.list
  let b := listLabel Q.ring Q.list
  let g := ((substMod f).app t).hom
  refine diff (chartAug a t) (chartAug b t) g f.base.hom.hom
    (chartAug_nil a t) (chartAug_nil b t) x y h ?_
  refine representative (A := P.ring.obj) (B := Q.ring.obj) (chartAug a t)
    ((chartAug b t).comp g) f.base.hom.hom (P.list.val : Set P.ring.obj) P.list.property ?_ _
  intro z hz
  let v : P.list.val := ⟨z, hz⟩
  exact ⟨chartPoint a t 0 v, chartAug_point a t 0 v,
    (congrArg (chartAug b t) (substMod_symbol f t 0 v)).trans (chartAug_point b t 0 _)⟩

namespace Patch
variable {F : Frame} (X : Patch F) {V : generatingSets F.R.obj} {W : generatingSets X.frame.R.obj}

/-- The actual list substitution underlying an inherited change of chart. -/
@[expose] def onLists (h : ∀ x ∈ V.val, X.base.hom x ∈ W.val) :
    (⟨F.R,V⟩ : Presented) ⟶ ⟨X.frame.R,W⟩ := ⟨X.base,h⟩


private def triangleCharts (X : Patch F) : Option Bool → Sm
  | none => (chartBase F.R) (some F.dim)
  | some false => F.R
  | some true => X.frame.R

private theorem poly (hV : HasCoords F V) (hW : HasCoords X.frame W)
    (h : ∀ x ∈ V.val, X.base.hom x ∈ W.val) (t : Shape) (z : polyQuotient F.dim t) :
    (substMod (X.onLists h)).app t (substPoly F V hV t z) = substPoly X.frame W hW t z := by
  obtain ⟨x,rfl⟩ := polyResidue_surjective F.dim t z
  refine (congrArg ((substMod (X.onLists h)).app t) (substPoly_res F V hV t x)).trans
    (Eq.trans ?_ (substPoly_res X.frame W hW t x).symm)
  let A := inducedFunctor (triangleCharts X)
  let a : Label A := ⟨none,(coordLabel F).generators⟩
  let b : Label A := ⟨some false,V⟩
  let c : Label A := ⟨some true,W⟩
  let i : a ⟶ b := ⟨InducedCategory.homMk
    (ObjectProperty.homMk (CommRingCat.ofHom F.coord)),(coordArrow F V hV).labels⟩
  let j : b ⟶ c := ⟨InducedCategory.homMk X.base,h⟩
  exact CategoryTheory.congr_fun (NatTrans.congr_app
    ((chartLevels A).map_comp i j).symm t) (chartRes a t x)

/-- Étale uniqueness also identifies the other vertices after substitution. -/
theorem list_endpoint (hV : HasCoords F V) (hW : HasCoords X.frame W)
    (h : ∀ x ∈ V.val, X.base.hom x ∈ W.val) (t : Shape) (j : Fin (t.1.len + 1))
    (x : F.R.obj) :
    (substMod (X.onLists h)).app t (listLift F V hV t j x) =
      listLift X.frame W hW t j (X.base.hom x) := by
  let g := (substMod (X.onLists h)).app t
  refine RingHom.congr_fun (etaleExt F.coord F.etale
    (g.hom.comp (listLift F V hV t j)) ((listLift X.frame W hW t j).comp X.base.hom.hom)
    ?_ ?_) x
  · refine RingHom.ext fun y => ?_
    exact (congrArg g (RingHom.congr_fun (listLift_coord F V hV t j) y)).trans
      ((X.poly hV hW h t _).trans (RingHom.congr_fun (listLift_coord X.frame W hW t j) y).symm)
  · intro y
    exact subst_nil (X.onLists h) t (listLift F V hV t j y)
      (listLift X.frame W hW t j (X.base.hom y))
      ((listLift_aug X.frame W hW t j _).trans
        (congrArg X.base.hom (listLift_aug F V hV t j y).symm))

theorem finite_square (hV : HasCoords F V) (hW : HasCoords X.frame W)
    (h : ∀ x ∈ V.val, X.base.hom x ∈ W.val) (t : Shape) :
    substAndLift F V hV t ≫ (substMod (X.onLists h)).app t =
      X.restrict.app t ≫ substAndLift X.frame W hW t := by
  apply (F.diagonalRing_isPushout t).hom_ext
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg ((substMod (X.onLists h)).app t) (substAndLift_chart F V hV t x)).trans
      ((X.list_endpoint hV hW h t 0 x).trans
        ((substAndLift_chart X.frame W hW t _).symm.trans
          (congrArg (substAndLift X.frame W hW t)
            (CategoryTheory.congr_fun (stage_chart (A := root F) (B := X)
              X.base (Category.id_comp _) t) x).symm)))
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg ((substMod (X.onLists h)).app t) (substAndLift_poly F V hV t x)).trans
      ((X.poly hV hW h t x).trans
        ((substAndLift_poly X.frame W hW t x).symm.trans
          (congrArg (substAndLift X.frame W hW t)
            (CategoryTheory.congr_fun (stage_poly (A := root F) (B := X)
              X.base (Category.id_comp _) t) x).symm)))

/-- Forget the polynomial scalars of the frame comparison. -/
@[expose] def frameToList (F : Frame) {V : generatingSets F.R.obj} (hV : HasCoords F V) :
    F.completedDiagonal ⟶ forgetAlg (DV F.R V) := u (frameMap F V hV)

private theorem substLimit_apply {P Q : Presented} (g : P ⟶ Q) (a : SimplexCategory)
    (n : ℕ+) (x : (forgetAlg (DV P.ring P.list)).obj a) :
    listProj Q.ring Q.list a n n ((substLimit g).app a x) =
      (substMod g).app (a,op n,op n) (listProj P.ring P.list a n n x) :=
  CategoryTheory.congr_fun (NatTrans.congr_app (substLimit_proj g n n) a) x

/-- The map on the two chosen list limits. -/
@[expose] def listMap (h : ∀ x ∈ V.val, X.base.hom x ∈ W.val) :
    forgetAlg (DV F.R V) ⟶ forgetAlg (DV X.frame.R W) :=
  substLimit (P := ⟨F.R,V⟩) (Q := ⟨X.frame.R,W⟩) (X.onLists h)

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The square from the
completed framed diagonals to the enlarged lists commutes. -/
theorem list_square (hV : HasCoords F V) (hW : HasCoords X.frame W)
    (h : ∀ x ∈ V.val, X.base.hom x ∈ W.val) :
    frameToList F hV ≫ X.listMap h =
      completedMap X.restrict ≫ frameToList X.frame hW := by
  refine NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine listProj_ext X.frame.R W a ?_
  intro n
  let t : Shape := (a,op n,op n)
  refine (substLimit_apply (X.onLists h) a n ((frameToList F hV).app a x)).trans ?_
  exact (congrArg ((substMod (X.onLists h)).app t) (frameMap_proj F V hV a n n x)).trans
    ((CategoryTheory.congr_fun (X.finite_square hV hW h t) (F.completedProj a n n x)).trans
      ((congrArg (substAndLift X.frame W hW t)
        (CategoryTheory.congr_fun (completedMap_proj X.restrict a n) x).symm).trans
        (frameMap_proj X.frame W hW a n n _).symm))

/-- The comparison commutes with restriction on any two coordinate-containing lists. -/
def listComparison (hV : HasCoords F V) (hW : HasCoords X.frame W)
    (h : ∀ x ∈ V.val, X.base.hom x ∈ W.val) :
    bc (X.listMap h) ⋙ (framedListEquiv X.frame W hW).functor ≅
      (framedListEquiv F V hV).functor ⋙ pullConnection X.restrict := by
  let a := frameBaseEquiv F V hV
  let b := frameBaseEquiv X.frame W hW
  let f := bc (completedMap X.restrict)
  let e : a.functor ⋙ bc (X.listMap h) ≅ f ⋙ b.functor :=
    FrameChange.compIso _ _ _ (X.list_square hV hW h) ≪≫ (FrameChange.compIso _ _ _ rfl).symm
  let d : bc (X.listMap h) ⋙ b.inverse ≅ a.inverse ⋙ f :=
    Iso.compInverseIso (H := b) (Iso.isoInverseComp (G := a) e)
  exact Functor.isoWhiskerRight d (taylorEquiv X.frame).functor ≪≫
    Functor.isoWhiskerLeft a.inverse
      (Functor.isoWhiskerRight (taylorEquiv F).unitIso (f ⋙ (taylorEquiv X.frame).functor))

/-- Compute the restriction of the crystal comparison by evaluation
on the source list followed by substitution to the enlarged target list. -/
def evalComparison (hV : HasCoords F V) (hW : HasCoords X.frame W)
    (h : ∀ x ∈ V.val, X.base.hom x ∈ W.val) :
    (hatCrysFramedEquiv F).functor ⋙ pullConnection X.restrict ≅
      evalList F.R V ⋙ bc (X.listMap h) ⋙ (framedListEquiv X.frame W hW).functor :=
  Functor.isoWhiskerRight (hatCrysFramedEquiv_on F V hV) _ ≪≫
    Functor.isoWhiskerLeft _ (X.listComparison hV hW h).symm

end Patch
end Masullo.Complete.Crystals.FramedEtale
