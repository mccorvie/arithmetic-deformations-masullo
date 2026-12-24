module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Match

/-! # Geometric double and triple intersections with enlarged lists -/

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

variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}
local notation "FD" F:arg => Equivalence.functor (opOpEquivalence Shape) ⋙ Frame.diagonalDiagram F
local notation "FPatch" => FramedEtale.Patch
open FramedEtale.Patch

namespace BaseChart.Part
variable {O : BaseChart Y} (P Q R : Part O)

theorem factorPair (u : P.V ⟶ V) (v : Q.V ⟶ V) (e : P.f ≫ u = Q.f ≫ v) :
    ∃ (W : Test Y) (p : (P.pair Q).V ⟶ W) (q : V ⟶ W),
      IsPrincipal 1 q ∧ P.fst Q ≫ p = u ≫ q ∧ P.snd Q ≫ p = v ≫ q := by
  let h := P.patch.pair_pushout Q.patch
  have w : P.patch.base.hom ≫ u.val.base.hom = Q.patch.base.hom ≫ v.val.base.hom :=
    congrArg (fun t => t.val.base.hom) e
  let z : (P.pair Q).V.pres.ring ⟶ V.pres.ring := ObjectProperty.homMk (h.desc _ _ w)
  have hz : (P.fst Q).val.base ≫ z = u.val.base := ObjectProperty.hom_ext _ (h.inl_desc _ _ w)
  have hk : (P.snd Q).val.base ≫ z = v.val.base := ObjectProperty.hom_ext _ (h.inr_desc _ _ w)
  obtain ⟨L,hl,hr⟩ := receive (P.pair Q).V.pres V.pres V.pres.ring z (𝟙 _)
  let W : Test Y := ⟨⟨V.pres.ring,L⟩,V.into⟩
  let p : (P.pair Q).V ⟶ W := ⟨⟨z,hl⟩,(lift_over _ (f := P.fst Q) hz).trans u.over⟩
  let q : V ⟶ W := ⟨⟨𝟙 _,hr⟩,by
    change Spec.map (𝟙 V.pres.ring.obj) ≫ _ = _
    rw [Spec.map_id,Category.id_comp]⟩
  refine ⟨W,p,q,?_,Test.Hom.ext (Presented.Hom.ext (hz.trans (Category.comp_id _).symm)),
    Test.Hom.ext (Presented.Hom.ext (hk.trans (Category.comp_id _).symm))⟩
  let := q.val.base.hom.hom.toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective (R := V.pres.ring.obj) W.pres.ring.obj
    isUnit_one Function.bijective_id

structure Triple where
  T : Part O
  a : (P.pair Q).V ⟶ T.V
  b : (P.pair R).V ⟶ T.V
  c : (Q.pair R).V ⟶ T.V
  ha : (P.pair Q).f ≫ a = T.f
  hb : (P.pair R).f ≫ b = T.f
  hc : (Q.pair R).f ≫ c = T.f
  zero : P.fst Q ≫ a = P.fst R ≫ b
  one : P.snd Q ≫ a = Q.fst R ≫ c
  two : P.snd R ≫ b = Q.snd R ≫ c
  push (s) : IsPushout ((legTo P.patch).app s) ((legTo (Q.pair R).patch).app s)
    ((P.left Q).app s ≫ ((P.pair Q).arrow T a ha).app s)
    (((Q.pair R).arrow T c hc).app s)

theorem triple : Nonempty (P.Triple Q R) := by
  classical
  let S := Q.pair R
  let T := P.pair S
  obtain ⟨x,hx,hx₁,hx₂⟩ := P.patch.face Q.patch S.patch (Q.patch.fst_over R.patch)
  obtain ⟨y,hy,hy₁,hy₂⟩ := P.patch.face R.patch S.patch (Q.patch.snd_over R.patch)
  obtain ⟨L,l,r⟩ := receive (P.pair Q).V.pres (P.pair R).V.pres T.patch.ring x y
  let J' : generatingSets T.V.pres.ring.obj := ⟨T.V.pres.list.val ∪ L.val,
    top_unique (T.V.pres.list.property.symm.trans_le (Algebra.adjoin_mono Finset.subset_union_left))⟩
  let W : Test Y := ⟨⟨T.V.pres.ring,J'⟩,T.V.into⟩
  let f : O.test ⟶ W := ⟨⟨T.f.val.base,fun _ h => Finset.mem_union_left _ (T.f.val.labels _ h)⟩,T.f.over⟩
  let H : Part O := ⟨W,f,T.et⟩
  let a : (P.pair Q).V ⟶ W := ⟨⟨x,fun _ h => Finset.mem_union_right _ (l _ h)⟩,
    (lift_over _ (f := (P.pair Q).f) hx).trans T.f.over⟩
  let b : (P.pair R).V ⟶ W := ⟨⟨y,fun _ h => Finset.mem_union_right _ (r _ h)⟩,
    (lift_over _ (f := (P.pair R).f) hy).trans T.f.over⟩
  let c : S.V ⟶ W := ⟨⟨(P.snd S).val.base,fun _ h =>
    Finset.mem_union_left _ ((P.snd S).val.labels _ h)⟩,(P.snd S).over⟩
  have ha : (P.pair Q).f ≫ a = H.f := Test.Hom.ext (Presented.Hom.ext hx)
  refine ⟨⟨H,a,b,c,ha,Test.Hom.ext (Presented.Hom.ext hy),
    Test.Hom.ext (Presented.Hom.ext (P.patch.snd_over S.patch)),
    Test.Hom.ext (Presented.Hom.ext (hx₁.trans hy₁.symm)),Test.Hom.ext (Presented.Hom.ext hx₂),
    Test.Hom.ext (Presented.Hom.ext hy₂),?_⟩⟩
  intro s
  have eq := stage_comp _ (P.patch.fst_over Q.patch) _ hx _ (P.patch.fst_over S.patch)
    hx₁ s.unop.unop
  change IsPushout _ _ (stage _ (P.patch.fst_over Q.patch) s.unop.unop ≫
    stage x hx s.unop.unop) _
  erw [eq]
  exact P.patch.pair_stage S.patch s.unop.unop

theorem path {G : Part O} (p : P.V ⟶ Q.V) (q : Q.V ⟶ G.V)
    (u : P.V ⟶ R.V) (v : R.V ⟶ G.V)
    (hp : P.f ≫ p = Q.f) (hq : Q.f ≫ q = G.f) (hu : P.f ≫ u = R.f)
    (hv : R.f ≫ v = G.f) (h : p ≫ q = u ≫ v) :
    P.arrow Q p hp ≫ Q.arrow G q hq = P.arrow R u hu ≫ R.arrow G v hv := by
  have e : P.f ≫ u ≫ v = G.f := by rw [← Category.assoc,hu,hv]
  exact (edge_comp _ (P.over Q p hp) _ (Q.over G q hq) _ (P.over G _ e)
    (congrArg (fun t => t.val.base) h)).trans
    (edge_comp _ (P.over R u hu) _ (R.over G v hv) _ (P.over G _ e) rfl).symm
end BaseChart.Part

end Masullo.Complete.Crystals.GlobalBasis
