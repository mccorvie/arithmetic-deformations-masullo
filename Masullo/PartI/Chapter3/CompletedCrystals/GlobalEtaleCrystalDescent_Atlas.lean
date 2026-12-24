module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Entry

/-! # Gluing objects given on enlarged presentations of a principal cover -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
variable {Y : SmSch} {U : Test Y} {r t v : U.pres.ring.obj}
local notation "nerve" U:arg => levelThickening (Presented.ring (Test.pres U)) (Presented.list (Test.pres U))

variable {s : Finset U.pres.ring.obj}

/-- Local objects and the two comparison maps to each chosen double
intersection. The lists may vary between all of these tests. -/
structure Atlas (U : Test Y) (s : Finset U.pres.ring.obj) where
  P (i : s) : Entry U i.val
  Q (i j : s) : Entry U (i.val*j.val)
  left (i j : s) : (P i).Edge (Q i j)
  right (i j : s) : (P j).Edge (Q i j)

namespace Atlas
variable (D : Atlas U s)

/-- A simultaneous test over the triple intersection, respecting all
three module comparisons on the given enlarged presentations. -/
structure Cone (i j k : s) where
  T : Entry U (i.val * (j.val*k.val))
  a : (D.Q i j).Edge T
  b : (D.Q i k).Edge T
  c : (D.Q j k).Edge T
  first (m x) : a.move.app m ((D.left i j).move.app m x) =
    b.move.app m ((D.left i k).move.app m x)
  second (m x) : a.move.app m ((D.right i j).move.app m x) =
    c.move.app m ((D.left j k).move.app m x)
  third (m x) : b.move.app m ((D.right i k).move.app m x) =
    c.move.app m ((D.right j k).move.app m x)

/-- The lists of localized objects and their recovered edges. -/
structure Recovery where
  A (i : s) : (D.P i).Local
  B (i j : s) : (D.Q i j).Local
  l (i j : s) : (nerve U).openRings i ⟶ (nerve U).openRings (i.val*j.val)
  r (i j : s) : (nerve U).openRings j ⟶ (nerve U).openRings (i.val*j.val)
  hl (i j : s) : (nerve U).localize i ≫ l i j = (nerve U).localize (i.val*j.val)
  hr (i j : s) : (nerve U).localize j ≫ r i j = (nerve U).localize (i.val*j.val)
  loc (i j : s) (k : Shapeᵒᵖᵒᵖ) :
    letI := ((r i j).app k).hom.toAlgebra
    IsLocalization.Away (((nerve U).localize j).app k ((nerve U).rep k i))
      (((nerve U).openRings (i.val*j.val)).obj k)
  u (i j : s) : Move (l i j) (A i).X (B i j).X
  v (i j : s) : Move (r i j) (A j).X (B i j).X
  hu (i j m x) : (B i j).map.app m ((u i j).app m x) =
    (D.left i j).move.app m ((A i).map.app m x)
  hv (i j m x) : (B i j).map.app m ((v i j).app m x) =
    (D.right i j).move.app m ((A j).map.app m x)

theorem recover : Nonempty D.Recovery := by
  let A := fun i => (D.P i).recover.some
  let B := fun i j => (D.Q i j).recover.some
  choose l r hl hr loc using fun i j : s => (nerve U).intersection i.val j.val
  choose u hu using fun i j => (A i).along (B i j) (D.left i j) (hl i j)
  choose v hv using fun i j => (A j).along (B i j) (D.right i j) (hr i j)
  exact ⟨⟨A,B,l,r,hl,hr,loc,u,v,hu,hv⟩⟩

namespace Recovery
variable {D} (H : D.Recovery)

@[expose] def parts : Thickening.Parts (nerve U) s :=
  ⟨fun i => (H.A i).X,fun i j => (H.B i j).X,H.l,H.r,H.hl,H.hr,H.loc,H.u,H.v⟩

theorem diagonal (h : ∀ i m x, (D.left i i).move.app m x = (D.right i i).move.app m x) :
    H.parts.Diagonal := by
  intro m i x
  have e := (nerve U).localize_ext i ((H.hl i i).trans (H.hr i i).symm)
  let a := (H.u i i)
  have same : ∀ {f g : (nerve U).openRings i ⟶ (nerve U).openRings (i.val*i.val)}
      (u : Move f (H.A i).X (H.B i i).X) (v : Move g (H.A i).X (H.B i i).X), f = g →
      (∀ k z, (H.B i i).map.app k (u.app k z) = (H.B i i).map.app k (v.app k z)) →
      u.app m x = v.app m x := by
    rintro _ _ u v rfl w
    exact u.cancel v (H.B i i).map (H.B i i).eff w _ _
  exact same a (H.v i i) e fun k z => (H.hu i i k z).trans ((h i k _).trans (H.hv i i k z).symm)

theorem triangle (i j k : s) (C : D.Cone i j k) :
    Nonempty (H.parts.Triangle i j k) := by
  obtain ⟨T⟩ := C.T.recover
  let d := nerve U
  obtain ⟨p,hp⟩ := d.restrict_of_dvd (show i.val*j.val ∣ i.val*(j.val*k.val) from
    ⟨k.val,(mul_assoc _ _ _).symm⟩)
  obtain ⟨q,hq⟩ := d.restrict_of_dvd (show i.val*k.val ∣ i.val*(j.val*k.val) from
    ⟨j.val,by rw [mul_assoc,mul_comm k.val]⟩)
  obtain ⟨_,w,_,hw,hw'⟩ := d.intersection i.val (j.val*k.val)
  obtain ⟨a,ha⟩ := (H.B i j).along T C.a hp
  obtain ⟨b,hb⟩ := (H.B i k).along T C.b hq
  obtain ⟨c,hc⟩ := (H.B j k).along T C.c hw
  refine ⟨⟨T.X,p,q,w,hw',a,b,c,?_,?_,?_⟩⟩
  · refine (H.A i).square (H.B i j) T (H.B i k) (D.left i j) C.a (D.left i k) C.b
      (H.u i j) a (H.u i k) b (d.localize_ext i ?_) (H.hu i j) ha (H.hu i k) hb C.first
    rw [← Category.assoc,← Category.assoc,H.hl,H.hl,hp,hq]
  · refine (H.A j).square (H.B i j) T (H.B j k) (D.right i j) C.a (D.left j k) C.c
      (H.v i j) a (H.u j k) c (d.localize_ext j ?_) (H.hv i j) ha (H.hu j k) hc C.second
    rw [← Category.assoc,← Category.assoc,H.hr,H.hl,hp,hw]
  · refine (H.A k).square (H.B i k) T (H.B j k) (D.right i k) C.b (D.right j k) C.c
      (H.v i k) b (H.v j k) c (d.localize_ext k ?_) (H.hv i k) hb (H.hv j k) hc C.third
    rw [← Category.assoc,← Category.assoc,H.hr,H.hr,hq,hw]

end Recovery

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. Descent of the
modules on the enlarged test presentations. The resulting coaction
on the product cover recovers every prescribed local system and
the maps from the glued object agree on every double open. -/
theorem descend (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (hd : ∀ i m x, (D.left i i).move.app m x = (D.right i i).move.app m x)
    (ht : ∀ i j k, Nonempty (D.Cone i j k)) :
    ∃ (X : Cart (levelsAt U)) (F : EtaleData ((nerve U).projection s))
      (_ : Realizes F.datum X) (a : ∀ i, Move (applyTest (D.P i).f) X (D.P i).X),
      ∀ i j m x, (D.left i j).move.app m ((a i).app m x) =
        (D.right i j).move.app m ((a j).app m x) := by
  obtain ⟨H⟩ := D.recover
  have htr := H.parts.triple fun i j k => H.triangle i j k (ht i j k).some
  obtain ⟨F,X,t,a,ha⟩ := H.parts.coactions (H.diagonal hd) htr hs
  let b (i : s) := t.move.comp (a i) ((nerve U).projection_component s i)
  refine ⟨X,F,t,fun i => (b i).comp (H.A i).map (H.A i).fac,fun i j m x => ?_⟩
  exact (H.hu i j m ((b i).app m x)).symm.trans
    ((congrArg ((H.B i j).map.app m) (ha i j m x)).trans (H.hv i j m _))

end Atlas
end Rows
end Masullo.Complete.Crystals.EtaleDescent
