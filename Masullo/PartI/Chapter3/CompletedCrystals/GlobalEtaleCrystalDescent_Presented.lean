module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Intersection

/-! # Descent of morphisms from presentations of the covering opens -/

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

namespace Thickening

variable {R : Type} [CommRing R] {K : Type} [SmallCategory K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}
  (d : Thickening A R) (X Y : Cart A)

/-- A local morphism given on a new presentation of a principal open. -/
structure LocalMap (r : R) where
  C : Kᵒᵖ ⥤ CommRingCat.{0}
  p : A ⟶ C
  via : d.openRings r ⟶ C
  fac : d.localize r ≫ via = p
  eff : Effective via
  U : Cart C
  V : Cart C
  a : Move p X U
  b : Move p Y V
  l : U ⟶ V

namespace LocalMap
variable {d X Y} {r t : R} (P : d.LocalMap X Y r) (Q : d.LocalMap X Y t)

/-- A refinement of local maps, checked on the original generators. -/
@[expose] def Refines : Prop :=
  ∃ (f : P.C ⟶ Q.C) (_ : P.p ≫ f = Q.p) (v : Move f P.V Q.V),
    (∀ i y, v.app i (P.b.app i y) = Q.b.app i y) ∧
    ∀ i x, v.app i (P.l.hom.app i (P.a.app i x)) = Q.l.hom.app i (Q.a.app i x)

/-- Identify a local morphism on the original localized system. -/
structure Recovery where
  U : Cart (d.openRings r)
  V : Cart (d.openRings r)
  a : Move (d.localize r) X U
  b : Move (d.localize r) Y V
  c : Move P.via U P.U
  e : Move P.via V P.V
  ca (i x) : c.app i (a.app i x) = P.a.app i x
  eb (i x) : e.app i (b.app i x) = P.b.app i x
  l : U ⟶ V
  sq : Move.Square c e l P.l

theorem recover : Nonempty (Recovery P) := by
  let H := (exists_extension (d.localize r)).some
  let a := Move.unit H X
  let b := Move.unit H Y
  obtain ⟨c,hc⟩ := a.factor P.a P.fac
  obtain ⟨e,he⟩ := b.factor P.b P.fac
  obtain ⟨l,hl,_⟩ := c.reflect e P.eff P.l
  exact ⟨⟨_,_,a,b,c,e,hc,he,l,hl⟩⟩

variable {P Q}

theorem Recovery.descends (D : Recovery P) (l : X ⟶ Y) (h : Move.Square D.a D.b l D.l) :
    Move.Square P.a P.b l P.l := by
  intro i x
  rw [← D.ca,D.sq,h,D.eb]

private theorem over (D : Recovery P) (E : Recovery Q) (h : P.Refines Q)
    {g : d.openRings r ⟶ d.openRings t} (w : d.localize r ≫ g = d.localize t)
    (v : Move g D.V E.V) (hv : ∀ i x, v.app i (D.b.app i x) = E.b.app i x) :
    ∀ i x, v.app i (D.l.hom.app i (D.a.app i x)) = E.l.hom.app i (E.a.app i x) := by
  obtain ⟨f,hf,u,hu,hl⟩ := h
  have hg : P.via ≫ f = g ≫ Q.via := d.localize_ext r (by
    rw [← Category.assoc,P.fac,hf,← Category.assoc,w,Q.fac])
  let z := D.e.comp u hg
  let z' := v.comp E.e rfl
  have same (i y) : z.app i y = z'.app i y := by
    refine (D.b.base i).unique (z.base i) (z'.base i) (fun x => ?_) _
    exact (congrArg (u.app i) (D.eb i x)).trans ((hu i x).trans
      ((E.eb i x).symm.trans (congrArg (E.e.app i) (hv i x).symm)))
  obtain ⟨s,hs⟩ := D.a.factor E.a w
  obtain ⟨m,hm⟩ := s.push v D.l
  have hm' : m = E.l := by
    obtain ⟨l₁,h₁⟩ := E.c.push E.e m
    have eq : l₁ = Q.l := by
      apply Q.a.ext
      intro j x
      rw [← E.ca,h₁,E.ca,← hs,hm]
      refine (same j _).symm.trans ?_
      exact (congrArg (u.app j) (D.sq j _).symm).trans
        ((congrArg (fun q => u.app j (P.l.hom.app j q)) (D.ca j x)).trans (hl j x))
    subst l₁
    exact (E.c.reflect E.e Q.eff Q.l).unique h₁ E.sq
  intro i x
  exact (hm i _).symm.trans ((congrArg (fun k => k.hom.app i (s.app i (D.a.app i x))) hm').trans
    (congrArg (E.l.hom.app i) (hs i x)))

end LocalMap

/-- A compatible family of maps on enlarged lists glues uniquely.
It suffices to compare the maps on one common enlarged list on each
double open. -/
theorem descend_presented (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
    (P : ∀ r : s, d.LocalMap X Y r)
    (h : ∀ r t : s, ∃ Q : d.LocalMap X Y (r.val*t.val), (P r).Refines Q ∧ (P t).Refines Q) :
    ∃! l : X ⟶ Y, ∀ r, Move.Square (P r).a (P r).b l (P r).l := by
  let D := fun r => ((P r).recover).some
  have ha : ∀ r t, d.Agree s (fun i => (D i).a) (fun i => (D i).b) (fun i => (D i).l) r t := by
    intro r t
    obtain ⟨Q,hr,ht⟩ := h r t
    obtain ⟨E⟩ := Q.recover
    obtain ⟨f,g,hf,hg,hi⟩ := d.intersection r.val t.val
    obtain ⟨a,ea⟩ := (D r).b.factor E.b hf
    obtain ⟨b,eb⟩ := (D t).b.factor E.b hg
    exact ⟨_,f,g,hf.trans hg.symm,hi,_,a,b,fun i y => (ea i y).trans (eb i y).symm,
      fun i x => (LocalMap.over (D r) E hr hf a ea i x).trans
        (LocalMap.over (D t) E ht hg b eb i x).symm⟩
  obtain ⟨l,hl,_⟩ := d.glue s _ _ _ hs ha
  have hh : ∀ r, Move.Square (P r).a (P r).b l (P r).l :=
    fun r => (D r).descends l (hl r)
  refine ⟨l,hh,fun m hm => d.detect s hs _ _ fun r => ?_⟩
  exact ⟨_,_,_,(P r).fac,(P r).eff,_,_,(P r).a,(P r).b,
    fun i x => (hm r i x).symm.trans (hh r i x)⟩

end Thickening
end Masullo.Complete.Crystals.EtaleDescent
