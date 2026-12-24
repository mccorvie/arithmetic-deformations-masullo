module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Profile

/-! # Comparing two local systems by evaluation on all target opens -/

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

local notation "Labels" Y:arg => Label (etaleRings Y)
local notation "overLabels" Y:arg => Equivalence.functor (opOpEquivalence _) ⋙ labelLevels Y
local notation "objAt" M:arg L:arg => Functor.obj (atRow (labelLevels _) L) M
variable {M : Cart (overLabels Y)} {L N J' : Labels Y}

@[expose] def changeMove {R S : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}} {X : Cart R} {Z : Cart S}
    {f g : R ⟶ S} (a : Move f X Z) (e : f = g) : Move g X Z where
  app := a.app
  base i := by subst g; exact a.base i
  nat := a.nat

namespace Profile
variable (P : Profile M U) (Q : Profile M V) (f : U ⟶ V)

/-- A transport agrees with evaluation on the labelled open chart. -/
@[expose] def Aligned {C : Cart (levelsAt W)} (g : V ⟶ W)
    (a : Move (applyTest (f ≫ g)) P.X C) (b : Move (applyTest g) Q.X C) (o : OpenAt L W) : Prop :=
  ∀ i x, (P.read (f ≫ g) a o).app i x = (Q.read g b o).app i x

/-- Test an identification after an additional change of test and
refinement of the target chart. -/
theorem aligned_post {C : Cart (levelsAt W)} {g : V ⟶ W}
    {a : Move (applyTest (f ≫ g)) P.X C} {b : Move (applyTest g) Q.X C} {o : OpenAt L W}
    (ha : P.Aligned Q f g a b o)
    {T : Test Y} {D : Cart (levelsAt T)} {h : V ⟶ T}
    (a' : Move (applyTest (f ≫ h)) P.X D) (b' : Move (applyTest h) Q.X D) (t : OpenAt N T)
    (u : W ⟶ T) (z : Move (applyTest u) C D) (e : L ⟶ N) (w : g ≫ u = h)
    (hz : ∀ i x, z.app i (a.app i x) = a'.app i x)
    (hz' : ∀ i x, z.app i (b.app i x) = b'.app i x) :
    P.Aligned Q f h a' b' t := by
  intro i
  refine ((step M e).base i).unique ((P.read _ a' t).base i) ((Q.read _ b' t).base i)
    fun x => ?_
  exact (P.law _ a o _ a' t u e (by rw [Category.assoc,w]) z hz i x).symm.trans
    ((congrArg (z.app i) (ha i x)).trans (Q.law g b o h b' t u e w z hz' i x))

theorem aligned_unique {C : Cart (levelsAt W)} {g : V ⟶ W}
    {a a' : Move (applyTest (f ≫ g)) P.X C} {b : Move (applyTest g) Q.X C}
    {o : OpenAt L W} {t : OpenAt N W}
    (ha : P.Aligned Q f g a b o) (ha' : P.Aligned Q f g a' b t) (i x) :
    a.app i x = a'.app i x := by
  obtain ⟨s,hs,h⟩ := pair_cover o t
  refine detect_move a a' s hs ?_ i x
  intro r hr
  obtain ⟨T,k,J₁,hk,⟨l⟩,⟨u⟩,⟨v⟩⟩ := h r hr
  let z := Move.unit (exists_extension (applyTest k)).some C
  let w := (applyTest_comp (f ≫ g) k).symm.trans (congrArg applyTest (Category.assoc f g k))
  let d := b.comp z (applyTest_comp g k).symm
  have h₁ := P.aligned_post Q f ha (a.comp z w) d l k z u rfl (fun _ _ => rfl) (fun _ _ => rfl)
  have h₂ := P.aligned_post Q f ha' (a'.comp z w) d l k z v rfl (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨T,k,hk,_,z,P.distinguish (f ≫ g ≫ k) (a.comp z w) (a'.comp z w) l (fun j y => (h₁ j y).trans (h₂ j y).symm)⟩

@[expose] def Charts (D : View (applyTest f) P.X Q.X) : Prop :=
  ∃ (L : Labels Y) (o : OpenAt L D.V),
    P.Aligned Q f D.f (changeMove D.a (applyTest_comp f D.f).symm) D.b o

private theorem chart_compat (D E : View (applyTest f) P.X Q.X)
    (hd : P.Charts Q f D) (he : P.Charts Q f E) : D.Compatible E := by
  obtain ⟨L,o,ho⟩ := hd
  obtain ⟨N,t,ht⟩ := he
  intro T u v w C c e hw i x
  let b := E.b.comp e (applyTest_comp E.f v).symm
  let a := D.a.comp c (show (applyTest f ≫ applyTest D.f) ≫ applyTest u =
      applyTest (f ≫ E.f ≫ v) by rw [Category.assoc,← applyTest_comp,w,applyTest_comp f])
  let a' := E.a.comp e (show (applyTest f ≫ applyTest E.f) ≫ applyTest v =
      applyTest (f ≫ E.f ≫ v) by rw [Category.assoc,← applyTest_comp,applyTest_comp f])
  have h₁ := P.aligned_post Q f ho a b (o.post u) u c (𝟙 L) w
    (fun _ _ => rfl) hw
  have h₂ := P.aligned_post Q f ht a' b (t.post v) v e (𝟙 N) rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact P.aligned_unique Q f h₁ h₂ i x

/-- A comparison over one chart, with an arbitrary prescribed extension
of the second system. -/
theorem align {C : Cart (levelsAt W)} (g : V ⟶ W) (b : Move (applyTest g) Q.X C)
    (o : OpenAt L W) : ∃ a : Move (applyTest (f ≫ g)) P.X C, P.Aligned Q f g a b o := by
  let z := Move.unit (exists_extension (applyTest (f ≫ g))).some P.X
  obtain ⟨e,he⟩ := (P.read _ z o).compare (Q.read _ b o)
  let a := z.post e
  let u := (idle _).post e
  have h (i x) : u.app i (z.app i x) = a.app i x :=
    congrArg (e.hom.hom.app i) (idle_app _ i _)
  refine ⟨a,fun i x => ?_⟩
  exact (P.same_chart _ z o _ a o (𝟙 _) (Category.comp_id _) u h i x).symm.trans
    ((congrArg (e.hom.hom.app i) (idle_app _ i _)).trans (he i x))

@[expose] def Respects (a : Move (applyTest f) P.X Q.X) : Prop :=
  ∀ {W : Test Y} {L : Labels Y} {C : Cart (levelsAt W)} (g : V ⟶ W)
    (b : Move (applyTest g) Q.X C) (o : OpenAt L W),
    P.Aligned Q f g (a.comp b (applyTest_comp f g).symm) b o

theorem transfer :
    ∃ a : Move (applyTest f) P.X Q.X, P.Respects Q f a := by
  obtain ⟨s,hs,h⟩ := open_cover V
  have get (r : s) : ∃ D : View (applyTest f) P.X Q.X, IsPrincipal r.val D.f ∧ P.Charts Q f D := by
    obtain ⟨T,g,K,hg,⟨o⟩⟩ := h r
    let b := Move.unit (exists_extension (applyTest g)).some Q.X
    obtain ⟨a,ha⟩ := P.align Q f g b o
    let D : View (applyTest f) P.X Q.X := ⟨T,g,_,changeMove a (applyTest_comp f g),b⟩
    refine ⟨D,hg,K,o,?_⟩
    let c := changeMove D.a (applyTest_comp f D.f).symm
    exact P.aligned_post Q f ha c b o (𝟙 _) (idle _) (𝟙 K) (Category.comp_id _)
      (fun i x => idle_app _ _ _) (fun i x => idle_app _ _ _)
  choose D hd he using get
  obtain ⟨z,hz⟩ := View.glue D hs hd (fun i j => P.chart_compat Q f _ _ (he i) (he j))
  refine ⟨z,?_⟩
  intro W L C g b o
  obtain ⟨a,ha⟩ := P.align Q f g b o
  let E : View (applyTest f) P.X Q.X := ⟨W,g,C,changeMove a (applyTest_comp f g),b⟩
  have hE : P.Charts Q f E := by
    refine ⟨L,o,?_⟩
    exact P.aligned_post Q f ha _ b o (𝟙 _) (idle _) (𝟙 L) (Category.comp_id _)
      (fun i x => idle_app _ _ _) (fun i x => idle_app _ _ _)
  have w := hz E (fun i => P.chart_compat Q f _ _ (he i) hE)
  exact P.aligned_post Q f ha _ b o (𝟙 _) (idle _) (𝟙 L) (Category.comp_id _)
    (fun i x => (idle_app _ _ _).trans (w i x).symm) (fun i x => idle_app _ _ _)

end Profile
end Rows
end Masullo.Complete.Crystals.EtaleDescent
