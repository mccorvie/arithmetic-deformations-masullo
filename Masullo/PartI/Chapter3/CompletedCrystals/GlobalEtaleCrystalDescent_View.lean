module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Witness

/-! # Local transport from a fixed system to a varying test -/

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

variable {R : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}} {p : R ⟶ levelsAt U} {M : Cart R}

/-- Check a proposed transport after moving to a principal cover,
including cases where individual scalar extensions lose information. -/
theorem detect_move (a b : Move p M B) (s : Finset U.pres.ring.obj)
    (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (h : ∀ r ∈ s, ∃ (V : Test Y) (f : U ⟶ V) (_ : IsPrincipal r f)
      (C : Cart (levelsAt V)) (u : Move (applyTest f) B C),
      ∀ i x, u.app i (a.app i x) = u.app i (b.app i x)) (i x) :
    a.app i x = b.app i x := by
  obtain ⟨e,he⟩ := a.compare b
  have eq : e.hom = 𝟙 B := by
    refine (levelThickening U.pres.ring U.pres.list).detect s hs _ _ fun r => ?_
    obtain ⟨V,f,hf,C,u,h⟩ := h r r.property
    obtain ⟨z,hz,k⟩ := factor hf
    refine ⟨_,_,_,hz,k,_,_,u,u,fun j => ?_⟩
    obtain ⟨l,hl⟩ := u.push u e.hom
    have el : l = 𝟙 C := (a.comp u rfl).ext _ _ fun j y =>
      (hl j _).trans ((congrArg (u.app j) (he j y)).trans (h j y).symm)
    subst l
    exact fun y => (hl j y).symm
  exact (congrArg (fun t => t.hom.app i (a.app i x)) eq.symm).trans (he i x)

/-- Two generating maps over a receiving test, one coming from the
test being studied and one from the source of the desired transport. -/
structure View (p : R ⟶ levelsAt U) (M : Cart R) (B : Cart (levelsAt U)) where
  V : Test Y
  f : U ⟶ V
  C : Cart (levelsAt V)
  a : Move (p ≫ applyTest f) M C
  b : Move (applyTest f) B C

namespace View
variable (P Q : View p M B)

@[expose] def Fits (a : Move p M B) : Prop :=
  ∀ i x, P.b.app i (a.app i x) = P.a.app i x

@[expose] def Compatible : Prop :=
  ∀ {W : Test Y} (u : P.V ⟶ W) (v : Q.V ⟶ W), P.f ≫ u = Q.f ≫ v →
    ∀ {C : Cart (levelsAt W)} (c : Move (applyTest u) P.C C) (e : Move (applyTest v) Q.C C),
      (∀ i y, c.app i (P.b.app i y) = e.app i (Q.b.app i y)) →
      ∀ i x, c.app i (P.a.app i x) = e.app i (Q.a.app i x)

private def induced (a : Move p M A) : Witness A B :=
  ⟨P.V,P.f,P.C,(a.factor P.a rfl).choose,P.b⟩

private theorem induced_compat (a : Move p M A) (h : P.Compatible Q) :
    (P.induced a).Compatible (Q.induced a) := by
  intro W u v w C c e hw i
  have eq := (applyTest_comp P.f u).symm.trans
    ((congrArg applyTest w).trans (applyTest_comp Q.f v))
  let l := (P.induced a).a.comp c eq
  let m := (Q.induced a).a.comp e rfl
  refine (a.base i).unique (l.base i) (m.base i) fun x => ?_
  exact (congrArg (c.app i) ((a.factor P.a rfl).choose_spec i x)).trans
    ((h u v w c e hw i x).trans (congrArg (e.app i) ((a.factor Q.a rfl).choose_spec i x).symm))

variable {s : Finset U.pres.ring.obj} (D : s → View p M B)

private theorem extend_fits (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (hD : ∀ r, IsPrincipal r.val (D r).f) (a : Move p M B) (ha : ∀ r, (D r).Fits a)
    (h : ∀ r, (D r).Compatible P) : P.Fits a := by
  classical
  let l := P.f.val.base.hom.hom
  have h' : Ideal.span (↑(s.image l) : Set P.V.pres.ring.obj) = ⊤ := by
    rw [Finset.coe_image,← Ideal.map_span,hs,Ideal.map_top]
  refine detect_move (a.comp P.b rfl) P.a _ h' ?_
  intro t ht
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
  let i : s := ⟨r,hr⟩
  obtain ⟨W,u,v,w,hv⟩ := inverse_image (hD i) P.f
  let e := Move.unit (exists_extension (applyTest v)).some P.C
  have eq := (applyTest_comp (D i).f u).symm.trans
    ((congrArg applyTest w).trans (applyTest_comp P.f v))
  obtain ⟨c,hc⟩ := (D i).b.factor (P.b.comp e rfl) eq
  refine ⟨W,v,hv,_,e,fun j x => ?_⟩
  exact (hc j _).symm.trans ((congrArg (c.app j) (ha i j x)).trans (h i u v w c e hc j x))

/-- Extend transport uniquely on all receiving tests compatible with
the chosen identifications over a principal cover. -/
theorem glue (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (hD : ∀ r, IsPrincipal r.val (D r).f) (h : ∀ r t, (D r).Compatible (D t)) :
    ∃ a : Move p M B, ∀ P : View p M B, (∀ r, (D r).Compatible P) → P.Fits a := by
  let b := Move.unit (exists_extension p).some M
  obtain ⟨e,he⟩ := Witness.iso (fun i => (D i).induced b) hs hD
    (fun i j => (D i).induced_compat (D j) b (h i j))
  refine ⟨b.post e,fun P => P.extend_fits D hs hD _ (fun r i x => ?_)⟩
  exact (he r i (b.app i x)).trans ((b.factor (D r).a rfl).choose_spec i x)

end View
end Rows
end Masullo.Complete.Crystals.EtaleDescent
