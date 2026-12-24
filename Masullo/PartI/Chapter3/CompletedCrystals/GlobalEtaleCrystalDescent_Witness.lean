module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_InverseImage

/-! # A local criterion for isomorphisms over one arbitrary test -/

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
variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

/-- An identification on a receiving test with specified generating maps. -/
structure Witness (A B : Cart (levelsAt U)) where
  V : Test Y
  f : U ⟶ V
  C : Cart (levelsAt V)
  a : Move (applyTest f) A C
  b : Move (applyTest f) B C

namespace Witness
variable (P Q : Witness A B)

@[expose] def Fits (e : A ⟶ B) : Prop := ∀ i x, P.b.app i (e.hom.app i x) = P.a.app i x

/-- Two identifications give the same result in a common receiving test. -/
@[expose] def Compatible : Prop :=
  ∀ {W : Test Y} (p : P.V ⟶ W) (q : Q.V ⟶ W), P.f ≫ p = Q.f ≫ q →
    ∀ {C : Cart (levelsAt W)} (u : Move (applyTest p) P.C C) (v : Move (applyTest q) Q.C C),
      (∀ i y, u.app i (P.b.app i y) = v.app i (Q.b.app i y)) →
      ∀ i x, u.app i (P.a.app i x) = v.app i (Q.a.app i x)

@[expose] def flip : Witness B A := ⟨P.V,P.f,P.C,P.b,P.a⟩

theorem flip_compatible (h : P.Compatible Q) : P.flip.Compatible Q.flip := by
  intro W p q w C u v ha
  have e := (applyTest_comp P.f p).symm.trans
    ((congrArg applyTest w).trans (applyTest_comp Q.f q))
  obtain ⟨iso,he⟩ := (P.b.comp u e).compare (Q.b.comp v rfl)
  let v' := v.post iso.symm
  have hi : ∀ i y, u.app i (P.b.app i y) = v'.app i (Q.b.app i y) := by
    intro i y
    let E := TestPull.ev (levelsAt W) i
    exact (CategoryTheory.congr_fun (E.mapIso iso).hom_inv_id
      (u.app i (P.b.app i y))).symm.trans (congrArg (iso.inv.hom.app i) (he i y))
  have h' := h p q w u v' hi
  have id : iso.inv = 𝟙 C :=
    (Q.a.comp v rfl).ext _ _ (fun i x => (h' i x).symm.trans (ha i x))
  intro i y
  exact (hi i y).trans (congrArg (fun t => t.hom.app i (v.app i (Q.b.app i y))) id)

@[expose] def localMap {r : U.pres.ring.obj} (hl : IsPrincipal r P.f) :
    (levelThickening U.pres.ring U.pres.list).LocalMap A B r :=
  ⟨_,applyTest P.f,(factor hl).choose,(factor hl).choose_spec.1,(factor hl).choose_spec.2,
    P.C,P.C,P.a,P.b,𝟙 _⟩

private theorem common {r t : U.pres.ring.obj} (hr : IsPrincipal r P.f)
    (ht : IsPrincipal t Q.f) (h : P.Compatible Q) :
    ∃ N : (levelThickening U.pres.ring U.pres.list).LocalMap A B (r*t),
      (P.localMap hr).Refines N ∧ (Q.localMap ht).Refines N := by
  obtain ⟨W,p,q,w,hl⟩ := double_open hr ht
  let u := Move.unit (exists_extension (applyTest p)).some P.C
  let M : Witness A B := ⟨W,P.f ≫ p,_,P.a.comp u (applyTest_comp P.f p).symm,
    P.b.comp u (applyTest_comp P.f p).symm⟩
  have hw : applyTest Q.f ≫ applyTest q = applyTest (P.f ≫ p) :=
    (applyTest_comp Q.f q).symm.trans (congrArg applyTest w.symm)
  obtain ⟨v,hv⟩ := Q.b.factor M.b hw
  exact ⟨M.localMap hl,⟨_,(applyTest_comp P.f p).symm,u,fun _ _ => rfl,fun _ _ => rfl⟩,
    ⟨_,hw,v,hv,fun i x => (h p q w u v (fun k y => (hv k y).symm) i x).symm⟩⟩

variable {s : Finset U.pres.ring.obj} (D : s → Witness A B)

theorem unique (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (hD : ∀ r, IsPrincipal r.val (D r).f) (l m : A ⟶ B)
    (hl : ∀ r, (D r).Fits l) (hm : ∀ r, (D r).Fits m) : l = m := by
  refine (levelThickening U.pres.ring U.pres.list).detect s hs l m fun r => ?_
  let N := (D r).localMap (hD r)
  exact ⟨_,_,_,N.fac,N.eff,_,_,N.a,N.b,fun i x => (hl r i x).trans (hm r i x).symm⟩

private theorem glue (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (hD : ∀ r, IsPrincipal r.val (D r).f) (h : ∀ r t, (D r).Compatible (D t)) :
    ∃ l : A ⟶ B, ∀ r, (D r).Fits l := by
  let d := levelThickening U.pres.ring U.pres.list
  obtain ⟨l,hl,_⟩ := d.descend_presented A B s hs (fun r => (D r).localMap (hD r))
    (fun r t => (D r).common (D t) (hD r) (hD t) (h r t))
  exact ⟨l,fun r i x => (hl r i x).symm⟩

theorem iso (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (hD : ∀ r, IsPrincipal r.val (D r).f) (h : ∀ r t, (D r).Compatible (D t)) :
    ∃ e : A ≅ B, ∀ r, (D r).Fits e.hom := by
  obtain ⟨l,hl⟩ := glue D hs hD h
  obtain ⟨m,hm⟩ := glue (fun r => (D r).flip) hs hD
    (fun r t => (D r).flip_compatible (D t) (h r t))
  have left : l ≫ m = 𝟙 A := by
    refine unique (fun r => ⟨(D r).V,(D r).f,(D r).C,(D r).a,(D r).a⟩)
      hs hD _ _ (fun r i x => ?_) (fun _ _ _ => rfl)
    exact (hm r i _).trans (hl r i x)
  have right : m ≫ l = 𝟙 B := by
    refine unique (fun r => ⟨(D r).V,(D r).f,(D r).C,(D r).b,(D r).b⟩)
      hs hD _ _ (fun r i x => ?_) (fun _ _ _ => rfl)
    exact (hl r i _).trans (hm r i x)
  exact ⟨⟨l,m,left,right⟩,hl⟩

end Witness
end Rows
end Masullo.Complete.Crystals.EtaleDescent
