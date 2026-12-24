module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Samples

/-! # Full faithfulness over framed presentations -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

local notation "FD" F:arg => Equivalence.functor (opOpEquivalence Shape) ⋙ Frame.diagonalDiagram F
local notation "FPatch" => FramedEtale.Patch
open FramedEtale.Patch

section
variable {S : Type} [SmallCategory S] {R T H J₀ : Sᵒᵖ ⥤ CommRingCat.{0}}
  {p : R ⟶ T} {a : T ⟶ H} {b : R ⟶ H} {d : H ⟶ J₀}
  {X : Cart R} {M : Cart T} {Z : Cart H} {W : Cart J₀}

/-- Compare two maps on generators after a further effective change of diagram. -/
theorem detectAfter (u : Move p X M) {Z₀ : Cart H} (v : Move b X Z₀)
    (c : Move d Z W) (hd : Effective d)
    {L : Cart T} (m : M ⟶ L) (r : Move a L Z) (w : p ≫ a = b)
    {T' : Sᵒᵖ ⥤ CommRingCat.{0}} {p' : R ⟶ T'} {a' : T' ⟶ H}
    {M' L' : Cart T'} (u' : Move p' X M') (m' : M' ⟶ L') (r' : Move a' L' Z) (w' : p' ≫ a' = b)
    (h : ∀ s x, c.app s (r.app s (m.hom.app s (u.app s x))) =
      c.app s (r'.app s (m'.hom.app s (u'.app s x)))) (s x) :
    r.app s (m.hom.app s (u.app s x)) = r'.app s (m'.hom.app s (u'.app s x)) := by
  obtain ⟨t,ht⟩ := Move.factor u v w
  obtain ⟨t',ht'⟩ := Move.factor u' v w'
  obtain ⟨l,hl⟩ := t.push r m
  obtain ⟨k,hk⟩ := t'.push r' m'
  have hl' (i y) : l.hom.app i (v.app i y) = r.app i (m.hom.app i (u.app i y)) :=
    (congrArg (l.hom.app i) (ht i y).symm).trans (hl i _)
  have hk' (i y) : k.hom.app i (v.app i y) = r'.app i (m'.hom.app i (u'.app i y)) :=
    (congrArg (k.hom.app i) (ht' i y).symm).trans (hk i _)
  let c₀ := Move.unit (exists_extension d).some Z₀
  obtain ⟨l',el⟩ := c₀.push c l
  obtain ⟨k',ek⟩ := c₀.push c k
  have eq : l' = k' := (v.comp c₀ rfl).ext _ _ fun i y =>
    (el i _).trans ((congrArg (c.app i) (hl' i y)).trans ((h i y).trans
      ((congrArg (c.app i) (hk' i y).symm).trans (ek i _).symm)))
  subst k'
  have e := (c₀.reflect c hd l').unique el ek
  subst k
  exact (hl' s x).symm.trans (hk' s x)

end

namespace BaseChart
variable {Y : SmSch} {O : BaseChart Y} {A B : Cart (levelsAt O.test)} {I : Type}
  (P : I → Sample A B)

private def parts (et : ∀ i, (P i).f.val.base.hom.hom.Etale) (i : I) : Part O := ⟨(P i).V,(P i).f,et i⟩

section
variable (X : Model O.display A) (Z : Model O.display B) (D : Sample A B)

/-- Local map read on the inherited frame. -/
structure Reading (hD : D.f.val.base.hom.hom.Etale) where
  M : Model (Part.display (O := O) ⟨D.V,D.f,hD⟩) D.X
  N : Model (Part.display (O := O) ⟨D.V,D.f,hD⟩) D.Z
  a : Move (legTo (Part.patch (O := O) ⟨D.V,D.f,hD⟩)) X.obj M.obj
  b : Move (legTo (Part.patch (O := O) ⟨D.V,D.f,hD⟩)) Z.obj N.obj
  l : M.obj ⟶ N.obj
  ha (s x) : M.down.app s (a.app s x) = D.a.app s (X.down.app s x)
  hb (s x) : N.down.app s (b.app s x) = D.b.app s (Z.down.app s x)
  hl : Move.Square M.down N.down l D.m

def reading (hD : D.f.val.base.hom.hom.Etale) : Reading X Z D hD :=
  let E : Part O := ⟨D.V,D.f,hD⟩
  let M := model E.display D.X
  let N := model E.display D.Z
  let a := X.lift M E.comm D.a
  let b := Z.lift N E.comm D.b
  let l := (M.maps N D.m).exists
  ⟨M,N,a.choose,b.choose,l.choose,a.choose_spec,b.choose_spec,l.choose_spec⟩

end

section
variable {X : Model O.display A} {Z : Model O.display B}
    {D E : Sample A B}

theorem Reading.compatible {d : D.f.val.base.hom.hom.Etale} {e : E.f.val.base.hom.hom.Etale}
    (R : Reading X Z D d) (S : Reading X Z E e) (h : D.Compatible E) :
    ∃ (T : Cart (FD (((⟨D.V,D.f,d⟩ : Part O)).pair ((⟨E.V,E.f,e⟩ : Part O))).patch.frame))
      (r : Move (((⟨D.V,D.f,d⟩ : Part O)).left ((⟨E.V,E.f,e⟩ : Part O))) R.N.obj T)
      (t : Move (((⟨D.V,D.f,d⟩ : Part O)).right ((⟨E.V,E.f,e⟩ : Part O))) S.N.obj T),
      (∀ s y, r.app s (R.b.app s y) = t.app s (S.b.app s y)) ∧
      ∀ s x, r.app s (R.l.hom.app s (R.a.app s x)) =
        t.app s (S.l.hom.app s (S.a.app s x)) := by
  let P := (⟨D.V,D.f,d⟩ : Part O)
  let Q := (⟨E.V,E.f,e⟩ : Part O)
  let H := P.pair Q
  let r := Move.unit (exists_extension (P.left Q)).some R.N.obj
  have w := leg_edge _ (P.over H _ (P.first Q))
  have w' := leg_edge _ (Q.over H _ (P.second Q))
  obtain ⟨t,ht⟩ := S.b.factor (R.b.comp r w) w'
  refine ⟨_,r,t,fun i x => (ht i x).symm,?_⟩
  let v := Move.unit (exists_extension (legTo H.patch)).some X.obj
  -- Use the same map on both paths to the double overlap.
  let z := Move.unit (exists_extension H.display.map).some
    ((exists_extension (P.left Q)).some.push.obj R.N.obj)
  obtain ⟨u,hu⟩ := R.N.down.factor (r.comp z rfl) (P.commArrow H _ (P.first Q))
  obtain ⟨u',hu'⟩ := S.N.down.factor (t.comp z rfl) (Q.commArrow H _ (P.second Q))
  have he : ∀ i y, u.app i (D.b.app i y) = u'.app i (E.b.app i y) := by
    intro i
    apply (Z.down.base i).unique ((D.b.comp u (square ((P.first Q).trans (P.second Q).symm))).base i)
      ((E.b.comp u' rfl).base i)
    intro y
    exact (congrArg (u.app i) (R.hb i y).symm).trans ((hu i _).trans
      ((congrArg (z.app i) (ht i y).symm).trans ((hu' i _).symm.trans
        (congrArg (u'.app i) (S.hb i y)))))
  have hh := h _ _ ((P.first Q).trans (P.second Q).symm) u u' he
  intro i x
  exact detectAfter R.a v z H.display.eff R.l r w S.a S.l t w' (fun s y =>
    (hu s _).symm.trans ((congrArg (u.app s) (R.hl s _).symm).trans
      ((congrArg (fun b => u.app s (D.m.hom.app s b)) (R.ha s y)).trans
        ((hh s _).trans ((congrArg (fun b => u'.app s (E.m.hom.app s b)) (S.ha s y).symm).trans
          ((congrArg (u'.app s) (S.hl s _)).trans (hu' s _))))))) i x

theorem Reading.fits {d : D.f.val.base.hom.hom.Etale} (R : Reading X Z D d)
    {l : A ⟶ B} {m : X.obj ⟶ Z.obj}
    (h : Move.Square X.down Z.down m l) (w : Move.Square R.a R.b m R.l) : D.Fits l := by
  obtain ⟨k,hk⟩ := D.a.push D.b l
  have eq : D.m = k := (X.down.comp D.a rfl).ext _ _ fun i x =>
    (congrArg (D.m.hom.app i) (R.ha i x).symm).trans ((R.hl i _).trans
      ((congrArg (R.N.down.app i) (w i x)).trans ((R.hb i _).trans
        ((congrArg (D.b.app i) (h i x).symm).trans (hk i _).symm))))
  unfold Sample.Fits
  rw [eq]
  exact hk
end

theorem glue [Finite I] (et : ∀ i, (P i).f.val.base.hom.hom.Etale) (hc : Covers (fun i => (P i).f))
    (h : ∀ i j, (P i).Compatible (P j)) : ∃ l : A ⟶ B, ∀ i, (P i).Fits l := by
  let X := model O.display A
  let Z := model O.display B
  let R := fun i => reading X Z (P i) (et i)
  obtain ⟨m,hm⟩ := Affine.descendMaps (flat (parts P et) hc)
    (fun i j => (parts P et i).pushout (parts P et j)) (fun i => (R i).a) (fun i => (R i).b)
    (fun i => (R i).l) (fun i j => (R i).compatible (R j) (h i j))
  obtain ⟨l,hl⟩ := X.down.push Z.down m
  exact ⟨l,fun i => (R i).fits hl (hm i)⟩

theorem separated [Finite I] (et : ∀ i, (P i).f.val.base.hom.hom.Etale) (hc : Covers (fun i => (P i).f))
    (l m : A ⟶ B) (h : ∀ i s x, (P i).b.app s (l.hom.app s x) =
      (P i).b.app s (m.hom.app s x)) : l = m := by
  let X := model O.display A
  let Z := model O.display B
  let R := fun i => reading X Z (P i) (et i)
  obtain ⟨a,ha,_⟩ := X.maps Z l
  obtain ⟨b,hb,_⟩ := X.maps Z m
  have he : a = b := by
    apply Affine.detectMaps (flat (parts P et) hc) (fun i => (R i).b)
    intro i
    obtain ⟨r,hr⟩ := (R i).a.push (R i).b a
    have w := (R i).a.detectSquare (R i).b (R i).M.down (R i).N.down
      (parts P et i).display.eff b r (fun s x =>
        (congrArg ((R i).N.down.app s) (hr s x)).trans (((R i).hb s _).trans
          ((congrArg ((P i).b.app s) (ha s x).symm).trans ((h i s _).trans
            ((congrArg ((P i).b.app s) (hb s x)).trans ((R i).hb s _).symm)))))
    exact fun s x => (hr s x).symm.trans (w s x)
  subst b
  exact X.down.ext _ _ fun s x => (ha s x).trans (hb s x).symm

end BaseChart

end Masullo.Complete.Crystals.GlobalBasis
