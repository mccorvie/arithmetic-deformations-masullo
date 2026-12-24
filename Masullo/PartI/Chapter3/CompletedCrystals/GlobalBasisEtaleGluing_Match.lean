module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Solutions

/-! # Extension from compatible readings on one covering family -/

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

namespace Partial
variable {D : Partial Y} {I : Type*} {T : I → Test Y}
    (f : ∀ i, U ⟶ T i) (P : ∀ i, D.Solution (T i))
    (a : ∀ i, Move (applyTest (f i)) A (P i).X)

/-- Read the original generators on every common refinement. -/
@[expose] def Matches : Prop :=
  ∀ (i j : I) {W : Test Y} (p : T i ⟶ W) (q : T j ⟶ W), f i ≫ p = f j ≫ q →
    ∀ (k : D.good W) s x,
      ((P i).read p k).app s ((a i).app s x) = ((P j).read q k).app s ((a j).app s x)

structure Common (g : U ⟶ V) where
  i : I
  W : Test Y
  p : T i ⟶ W
  q : V ⟶ W
  eq : f i ≫ p = g ≫ q

theorem commonCover (hc : Covers f) (g : U ⟶ V) :
    Covers (fun r : Common f g => r.q) := by
  intro x
  obtain ⟨i,W,p,q,w,e,hx⟩ := hc.lift g x
  exact ⟨⟨i,W,p,q,w⟩,e,hx⟩

variable {f}
@[expose] def observe (g : U ⟶ V) (h : D.good V) (r : Common f g) :
    View (applyTest g) A (D.obj V h) :=
  ⟨_,r.q,_,(a r.i).comp ((P r.i).read r.p (D.post r.q h)) (square r.eq),
    D.map r.q h (D.post r.q h)⟩

theorem agree (ha : Matches f P a) (g : U ⟶ V) (h : D.good V) (r t : Common f g) :
    (observe P a g h r).Compatible (observe P a g h t) := by
  intro W p q w C c d hd
  change r.W ⟶ W at p
  change t.W ⟶ W at q
  change r.q ≫ p = t.q ≫ q at w
  have kr := D.post r.q h
  have kt := D.post t.q h
  have k := D.post p kr
  obtain ⟨z,hz⟩ := (D.map p kr k).factor c (g := 𝟙 _) (Category.comp_id _)
  have hz' (s y) : z.app s ((D.map q kt k).app s y) = d.app s y := by
    refine ((D.map t.q h kt).base s).unique (((D.map q kt k).comp z
      (Category.comp_id _)).base s) (d.base s) ?_ _
    intro x
    exact (congrArg (z.app s) ((D.comp _ _ w.symm h kt k s x).trans
      (D.comp _ _ rfl h kr k s x).symm)).trans ((hz s _).trans (hd s x))
  have e : f r.i ≫ r.p ≫ p = f t.i ≫ t.p ≫ q := by
    rw [← Category.assoc,r.eq,← Category.assoc (f t.i),t.eq,Category.assoc,w,Category.assoc]
  intro s x
  exact (hz s _).symm.trans ((congrArg (z.app s)
    (((P r.i).law r.p p rfl kr k s _).trans ((ha _ _ _ _ e k s x).trans
      ((P t.i).law t.p q rfl kt k s _).symm))).trans (hz' s _))

theorem solve (hc : Covers f) (ha : Matches f P a) : Nonempty (D.Solution U) := by
  have get {V} (g : U ⟶ V) (h : D.good V) := glueView (observe P a g h)
    (commonCover f hc g) (agree P a ha g h)
  refine ⟨⟨A,fun g h => (get g h).choose,?_⟩⟩
  intro V W g p u w h k
  refine separatedMove (commonCover f hc u) (fun r => D.map r.q k (D.post r.q k))
    ((get g h).choose.comp (D.map p h k) ((applyTest_comp g p).symm.trans (congrArg applyTest w)))
    (get u k).choose ?_
  intro r s x
  let t : Common f g :=
    ⟨r.i,r.W,r.p,p ≫ r.q,r.eq.trans ((congrArg (· ≫ r.q) w.symm).trans (Category.assoc _ _ _))⟩
  exact (D.comp p r.q rfl h k (D.post r.q k) s _).trans
    (((get g h).choose_spec t s x).trans ((get u k).choose_spec r s x).symm)

end Partial

namespace Partial
variable {D : Partial Y} {L H S : Test Y}

theorem throughDouble {f : U ⟶ V} {g : U ⟶ W} (P : D.Solution V) (Q : D.Solution W)
    (T : D.Solution L) (a : Move (applyTest f) A P.X) (b : Move (applyTest g) A Q.X)
    (p : V ⟶ L) (q : W ⟶ L) (h : ∀ i x,
      (P.transport T p).app i (a.app i x) = (Q.transport T q).app i (b.app i x))
    (u : V ⟶ H) (v : W ⟶ H) (w : f ≫ u = g ≫ v) (k : D.good H)
    (z : L ⟶ S) (r : H ⟶ S) (hr : IsPrincipal 1 r) (e : p ≫ z = u ≫ r) (e' : q ≫ z = v ≫ r)
    (i x) : (P.read u k).app i (a.app i x) = (Q.read v k).app i (b.app i x) := by
  classical
  refine detect_move (a.comp (P.read u k) (square w)) (b.comp (Q.read v k) rfl)
    {1} (by rw [Finset.coe_singleton,Ideal.span_singleton_one]) ?_ i x
  intro y hy
  obtain rfl := Finset.mem_singleton.mp hy
  have m := D.post r k
  refine ⟨S,r,hr,_,D.map r k m,fun j t => ?_⟩
  have hw := congrArg ((T.read z m).app j) (h j t)
  rw [Solution.reads,Solution.reads,e,e'] at hw
  exact (P.law u r rfl k m j _).trans (hw.trans (Q.law v r rfl k m j _).symm)

end Partial

end Masullo.Complete.Crystals.GlobalBasis
