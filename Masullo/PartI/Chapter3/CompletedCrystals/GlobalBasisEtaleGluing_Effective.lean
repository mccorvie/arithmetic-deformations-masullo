module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Faces

/-! # Effective descent on a framed test -/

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

open FramedEtale.Products

section
variable {I S : Type} [SmallCategory S]
  {R : Sᵒᵖ ⥤ CommRingCat.{0}} {G : I → Sᵒᵖ ⥤ CommRingCat.{0}}
  {D : I → I → Sᵒᵖ ⥤ CommRingCat.{0}} {T : I → I → I → Sᵒᵖ ⥤ CommRingCat.{0}}
  {M : ∀ i, Cart (G i)} {N : ∀ i j, Cart (D i j)} {Z : ∀ i j k, Cart (T i j k)}

private theorem ordinary [Finite I] (c : FramedEtale.Family R G D T)
    (a : ∀ i j, Move (c.a i j) (M i) (N i j))
    (b : ∀ i j, Move (c.b i j) (M j) (N i j))
    (u : ∀ i j k, Move (c.k i j k) (N i j) (Z i j k))
    (v : ∀ i j k, Move (c.r i j k) (N i k) (Z i j k))
    (z : ∀ i j k, Move (c.m i j k) (N j k) (Z i j k))
    (h₀ : ∀ i j k s x, (u i j k).app s ((a i j).app s x) = (v i j k).app s ((a i k).app s x))
    (h₁ : ∀ i j k s x, (u i j k).app s ((b i j).app s x) = (z i j k).app s ((a j k).app s x))
    (h₂ : ∀ i j k s x, (v i j k).app s ((b i k).app s x) = (z i j k).app s ((b j k).app s x)) :
    ∃ (X : Cart R) (r : ∀ i, Move (c.p i) X (M i)), ∀ i j s x,
      (a i j).app s ((r i).app s x) = (b i j).app s ((r j).app s x) := by
  let W := bundle (fun i => bundle (N i))
  let d : Move c.nerve.i (bundle M) W :=
    FramedEtale.Products.assemble _ (fun i => FramedEtale.Products.assemble _ fun j =>
      (projection M i).comp (a i j) rfl)
  let e : Move c.nerve.j (bundle M) W :=
    FramedEtale.Products.assemble _ (fun i => FramedEtale.Products.assemble _ fun j =>
      (projection M j).comp (b i j) rfl)
  have co : c.nerve.Cocycle d e := by
    refine ⟨bundle (fun i => bundle fun j => bundle (Z i j)),
      FramedEtale.Products.assemble _ (fun i => FramedEtale.Products.assemble _ fun j =>
        FramedEtale.Products.assemble _ fun k =>
          (FramedEtale.Family.edgeProjection N i j).comp (u i j k) rfl),
      FramedEtale.Products.assemble _ (fun i => FramedEtale.Products.assemble _ fun j =>
        FramedEtale.Products.assemble _ fun k =>
          (FramedEtale.Family.edgeProjection N i k).comp (v i j k) rfl),
      FramedEtale.Products.assemble _ (fun i => FramedEtale.Products.assemble _ fun j =>
        FramedEtale.Products.assemble _ fun k =>
          (FramedEtale.Family.edgeProjection N j k).comp (z i j k) rfl),?_,?_,?_⟩
    · exact fun s x => funext fun i => funext fun j => funext fun k => h₀ i j k s (x i)
    · exact fun s x => funext fun i => funext fun j => funext fun k => h₁ i j k s (x j)
    · exact fun s x => funext fun i => funext fun j => funext fun k => h₂ i j k s (x k)
  let E : c.nerve.Data := ⟨_,_,d,e,co⟩
  obtain ⟨X,r,hr⟩ := E.effective
  exact ⟨X,fun i => r.comp (projection M i) rfl,fun i j s x =>
    _root_.congrFun (_root_.congrFun (hr s x) i) j⟩
end

namespace BaseChart
variable {O : BaseChart Y} {D : Partial Y}

structure Piece (O : BaseChart Y) (D : Partial Y) where
  t : O.Part
  sol : D.Solution t.V

namespace Piece
variable (P Q R : Piece O D)
@[expose] def X := model P.t.display P.sol.X
@[expose] def pair : Piece O D :=
  ⟨P.t.pair Q.t,(P.sol.extend (P.t.fst Q.t)).some⟩
@[expose] def triple := (P.t.triple Q.t R.t).some
@[expose] def top : Piece O D :=
  ⟨(P.triple Q R).T,((P.pair Q).sol.extend (P.triple Q R).a).some⟩

def move (p : P.t.V ⟶ Q.t.V) (w : P.t.f ≫ p = Q.t.f) :
    Move (P.t.arrow Q.t p w) P.X.obj Q.X.obj :=
  (P.X.lift Q.X (P.t.commArrow Q.t p w) (P.sol.transport Q.sol p)).choose

theorem down (p : P.t.V ⟶ Q.t.V) (w : P.t.f ≫ p = Q.t.f) (s x) :
    Q.X.down.app s ((P.move Q p w).app s x) =
      (P.sol.transport Q.sol p).app s (P.X.down.app s x) :=
  (P.X.lift Q.X (P.t.commArrow Q.t p w) (P.sol.transport Q.sol p)).choose_spec s x

theorem path (G : Piece O D) (p : P.t.V ⟶ Q.t.V) (q : Q.t.V ⟶ G.t.V)
    (u : P.t.V ⟶ R.t.V) (v : R.t.V ⟶ G.t.V)
    (hp : P.t.f ≫ p = Q.t.f) (hq : Q.t.f ≫ q = G.t.f) (hu : P.t.f ≫ u = R.t.f)
    (hv : R.t.f ≫ v = G.t.f) (h : p ≫ q = u ≫ v) (s x) :
    (Q.move G q hq).app s ((P.move Q p hp).app s x) =
      (R.move G v hv).app s ((P.move R u hu).app s x) := by
  refine ((P.move Q p hp).comp (Q.move G q hq) (P.t.path Q.t R.t _ _ _ _ hp hq hu hv h)).cancel
    ((P.move R u hu).comp (R.move G v hv) rfl) G.X.down G.t.display.eff ?_ s x
  intro i y
  dsimp only [Move.comp]
  rw [down,down,down,down,P.sol.comp Q.sol G.sol _ _ h,P.sol.comp R.sol G.sol u v rfl]

@[expose] def left := P.move (P.pair Q) _ (P.t.first Q.t)
@[expose] def right := Q.move (P.pair Q) _ (P.t.second Q.t)

variable {I : Type} (E : I → Piece O D)

@[expose] def family [Finite I] (h : Covers (fun i => (E i).t.f)) :
    FramedEtale.Family (FD O.F) (fun i => FD (E i).t.patch.frame)
      (fun i j => FD ((E i).pair (E j)).t.patch.frame)
      (fun i j k => FD ((E i).top (E j) (E k)).t.patch.frame) := by
  let P (i) := (E i).t
  let H (i j k) := (E i).triple (E j) (E k)
  refine ⟨fun i => legTo (P i).patch,fun i j => (P i).left (P j),fun i j => (P i).right (P j),
    fun i j k => ((P i).pair (P j)).arrow _ _ (H i j k).ha,
    fun i j k => ((P i).pair (P k)).arrow _ _ (H i j k).hb,
    fun i j k => ((P j).pair (P k)).arrow _ _ (H i j k).hc,
    flat P h,fun s i j => (P i).pushout (P j) s,?_,?_,?_,?_⟩
  · intro s i j k
    have w := NatTrans.congr_app (leg_edge _ ((P j).over _ _ ((P j).first (P k)))) s
    rw [NatTrans.comp_app] at w
    erw [w]
    exact (H i j k).push s
  · exact fun i j k => ((P i).path _ _ _ _ _ _ ((P i).first (P j))
      (H i j k).ha ((P i).first (P k)) (H i j k).hb (H i j k).zero).symm
  · exact fun i j k => (P j).path _ _ _ _ _ _ ((P i).second (P j))
      (H i j k).ha ((P j).first (P k)) (H i j k).hc (H i j k).one
  · exact fun i j k => (P k).path _ _ _ _ _ _ ((P i).second (P k))
      (H i j k).hb ((P j).second (P k)) (H i j k).hc (H i j k).two

theorem glue [Finite I] (h : Covers (fun i => (E i).t.f)) :
    ∃ (X : Cart (FD O.F)) (a : ∀ i, Move (legTo (E i).t.patch) X (E i).X.obj), ∀ i j s x,
      ((E i).left (E j)).app s ((a i).app s x) = ((E i).right (E j)).app s ((a j).app s x) := by
  let H (i j k) := (E i).triple (E j) (E k)
  refine ordinary (family E h) (M := fun i => (E i).X.obj)
    (N := fun i j => ((E i).pair (E j)).X.obj)
    (Z := fun i j k => ((E i).top (E j) (E k)).X.obj)
    (fun i j => (E i).left (E j)) (fun i j => (E i).right (E j))
    (fun i j k => ((E i).pair (E j)).move ((E i).top (E j) (E k)) _ (H i j k).ha)
    (fun i j k => ((E i).pair (E k)).move ((E i).top (E j) (E k)) _ (H i j k).hb)
    (fun i j k => ((E j).pair (E k)).move ((E i).top (E j) (E k)) _ (H i j k).hc) ?_ ?_ ?_
  · exact fun i j k => (E i).path ((E i).pair (E j)) ((E i).pair (E k)) ((E i).top (E j) (E k))
      _ _ _ _ ((E i).t.first (E j).t) (H i j k).ha ((E i).t.first (E k).t) (H i j k).hb (H i j k).zero
  · exact fun i j k => (E j).path ((E i).pair (E j)) ((E j).pair (E k)) ((E i).top (E j) (E k))
      _ _ _ _ ((E i).t.second (E j).t) (H i j k).ha ((E j).t.first (E k).t) (H i j k).hc (H i j k).one
  · exact fun i j k => (E k).path ((E i).pair (E k)) ((E j).pair (E k)) ((E i).top (E j) (E k))
      _ _ _ _ ((E i).t.second (E k).t) (H i j k).hb ((E j).t.second (E k).t) (H i j k).hc (H i j k).two
end Piece
end BaseChart

end Masullo.Complete.Crystals.GlobalBasis
