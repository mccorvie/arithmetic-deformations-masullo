module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Effective
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Principal

/-! # Extending a cartesian system from an étale basis -/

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

namespace BaseChart.Piece
variable {O : BaseChart Y} {D : Partial Y} (P Q : Piece O D)
    {M : Cart (FD O.F)} {N : Cart (levelsAt O.test)}
    (b : Move O.display.map M N) (a : Move (legTo P.t.patch) M P.X.obj)

theorem recover : ∃ l : Move (applyTest P.t.f) N P.sol.X,
    ∀ s x, l.app s (b.app s x) = P.X.down.app s (a.app s x) :=
  b.factor (a.comp P.X.down rfl) P.t.comm

theorem matching (c : Move (legTo Q.t.patch) M Q.X.obj)
    (h : ∀ s x, (P.left Q).app s (a.app s x) = (P.right Q).app s (c.app s x)) (s x) :
    (P.sol.transport (P.pair Q).sol (P.t.fst Q.t)).app s
      ((P.recover b a).choose.app s x) =
    (Q.sol.transport (P.pair Q).sol (P.t.snd Q.t)).app s
      ((Q.recover b c).choose.app s x) := by
  have w := square ((P.t.first Q.t).trans (P.t.second Q.t).symm)
  let u := P.sol.transport (P.pair Q).sol (P.t.fst Q.t)
  let v := Q.sol.transport (P.pair Q).sol (P.t.snd Q.t)
  refine (b.base s).unique (((P.recover b a).choose.comp u w).base s)
    (((Q.recover b c).choose.comp v rfl).base s) ?_ x
  intro y
  exact (congrArg (u.app s) ((P.recover b a).choose_spec s y)).trans
    ((P.down (P.pair Q) _ (P.t.first Q.t) s _).symm.trans
      ((congrArg ((P.pair Q).X.down.app s) (h s y)).trans
        ((Q.down (P.pair Q) _ (P.t.second Q.t) s _).trans
          (congrArg (v.app s) ((Q.recover b c).choose_spec s y).symm))))

theorem solve {I : Type} [Finite I] (E : I → Piece O D) (h : Covers (fun i => (E i).t.f)) :
    Nonempty (D.Solution O.test) := by
  obtain ⟨X,r,hr⟩ := glue E h
  let z := Move.unit (exists_extension O.display.map).some X
  let l := fun i => ((E i).recover z (r i)).choose
  refine Partial.solve (f := fun i => (E i).t.f) (fun i => (E i).sol) l h ?_
  intro i j V p q w k
  obtain ⟨W,u,v,hv,e,e'⟩ := (E i).t.factorPair (E j).t p q w
  exact Partial.throughDouble (E i).sol (E j).sol ((E i).pair (E j)).sol
    (l i) (l j) _ _ ((E i).matching (E j) z (r i) (r j) (hr i j)) p q w k u v hv e e'

end BaseChart.Piece

namespace Partial

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Use a finite étale subcover on
each framed affine, then descend across a principal cover by framed opens. -/
theorem effective (D : Partial Y) (U : Test Y) : Nonempty (D.Solution U) := by
  refine D.ofFramed ?_ U
  rintro _ ⟨F,L,hL,v,rfl⟩
  let O : BaseChart Y := ⟨F,L,hL,v⟩
  obtain ⟨s,j,he,hc⟩ := (D.covers O.test).finite
  let E : s → BaseChart.Piece O D := fun i =>
    ⟨⟨_,(j i).f,he i⟩,D.initial (j i).h⟩
  exact BaseChart.Piece.solve E hc

open scoped CategoryTheory.Prod
local notation "pt" k:arg => op (op k)
variable {D : Partial Y}
variable (P : (U : Test Y) → D.Solution U)

@[expose] def value (U : Test Y) (k : Shape) : ModuleCat.{0} ((rings Y).obj (pt (U,k))) :=
  (P U).X.obj.obj (pt k)

@[expose] def run (f : U ⟶ V) {k m : Shape} (g : k ⟶ m) (x : value P U k) : value P V m :=
  (P V).X.obj.map g.op.op (((P U).transport (P V) f).app (pt k) x)

theorem run_base (f : U ⟶ V) {k m : Shape} (g : k ⟶ m) :
    Base ((rings Y).map (f ×ₘ g).op.op).hom (run P f g) := by
  apply (((P U).transport (P V) f).base (pt k)).comp
    ((base_iff _ _).mpr ((P V).X.property.1 g.op.op))
  apply congrArg CommRingCat.Hom.hom
  change (rings Y).map (f ×ₘ 𝟙 k).op.op ≫ (rings Y).map (𝟙 V ×ₘ g).op.op = _
  rw [← (rings Y).map_comp]
  change (rings Y).map ((f ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ g)).op.op = _
  rw [Category.comp_id,Category.id_comp]

theorem run_comp (f : U ⟶ V) (g : V ⟶ W) {k m n : Shape}
    (u : k ⟶ m) (v : m ⟶ n) (x : value P U k) :
    run P (f ≫ g) (u ≫ v) x = run P g v (run P f u x) := by
  refine (PresheafOfModules.map_comp_apply (P W).X.obj u.op.op v.op.op _).trans ?_
  refine congrArg (fun z => ((P W).X.obj.map v.op.op z : value P W n)) ?_
  exact (congrArg (fun y => ((P W).X.obj.map u.op.op y : value P W m))
    ((P U).comp (P V) (P W) f g rfl _ x).symm).trans
      (((P V).transport (P W) g).nat u.op.op _)

/-- Assemble arbitrary choices of evaluations using the unique substitutions
respecting all readings of the étale descent datum. -/
@[expose] def assemble : Cart (rings Y) :=
  let X : PresheafOfModulesOfCommRing.{0} (rings Y) :=
    PresheafOfModulesOfCommRing.mk
      (fun t => value P t.unop.unop.1 t.unop.unop.2)
      (fun f => (run_base P f.unop.unop.1 f.unop.unop.2).hom.choose)
      (fun t => by
        apply ModuleCat.hom_ext
        let i := t.unop.unop.1
        let k := t.unop.unop.2
        refine LinearMap.ext fun x => ((run_base P (𝟙 i) (𝟙 k)).hom.choose_spec x).trans ?_
        exact (id_at (P i).X _ _).trans ((P i).identity _ x))
      (fun f g => by
        apply ModuleCat.hom_ext
        let p := f.unop.unop
        let q := g.unop.unop
        refine LinearMap.ext fun x =>
          ((run_base P (p.1 ≫ q.1) (p.2 ≫ q.2)).hom.choose_spec x).trans ?_
        exact (run_comp P p.1 q.1 p.2 q.2 x).trans
          ((congrArg (run P q.1 q.2) ((run_base P p.1 p.2).hom.choose_spec x).symm).trans
            ((run_base P q.1 q.2).hom.choose_spec _).symm))
  ⟨X, fun _ _ f => (base_iff _ _).mp
    ((funext (run_base P f.unop.unop.1 f.unop.unop.2).hom.choose_spec).symm ▸
      (run_base P f.unop.unop.1 f.unop.unop.2)),
    fun t => (P t.unop.unop.1).X.property.2 (pt t.unop.unop.2)⟩

theorem assemble_map (f : U ⟶ V) {k m : Shape} (g : k ⟶ m) (x : (P U).X.obj.obj (pt k)) :
    (assemble P).obj.map (f ×ₘ g).op.op x =
      (P V).X.obj.map g.op.op (((P U).transport (P V) f).app (pt k) x) :=
  (run_base P f g).hom.choose_spec x

theorem horizontal (f : U ⟶ V) (s x) :
    (transition (assemble P) f).app s x =
      ((P U).transport (P V) f).app s x :=
  (assemble_map P f (𝟙 s.unop.unop) x).trans (id_at (P V).X _ _)

theorem vertical {i j : Shapeᵒᵖᵒᵖ} (g : i ⟶ j) (x) :
    ((row U).obj (assemble P)).obj.map g x = (P U).X.obj.map g x := by
  exact (assemble_map P (𝟙 U) g.unop.unop x).trans (congrArg
    (fun y => ((P U).X.obj.map g y : (P U).X.obj.obj j)) ((P U).identity _ _))

private def seen (h : D.good U) :
    Move (applyTest (𝟙 U)) ((row U).obj (assemble P)) (D.obj U h) where
  app := ((P U).read (𝟙 U) h).app
  base := ((P U).read (𝟙 U) h).base
  nat {_ j} g x := (((P U).read (𝟙 U) h).nat g x).trans
    (congrArg (((P U).read (𝟙 U) h).app j) (vertical P g x).symm)

private theorem recovery (h : D.good U) :
    ∃ e : (row U).obj (assemble P) ≅ D.obj U h,
      ∀ i x, e.hom.hom.app i x = ((P U).read (𝟙 U) h).app i x := by
  obtain ⟨e,he⟩ := (idle _).compare (seen P h)
  exact ⟨e,fun i x => (congrArg (e.hom.hom.app i) (idle_app _ i x).symm).trans (he i x)⟩

def recover (h : D.good U) : (row U).obj (assemble P) ≅ D.obj U h :=
  (recovery P h).choose

theorem recover_nat (f : U ⟶ V) (h : D.good U) (k : D.good V) :
    Move.Square (transition (assemble P) f) (D.map f h k)
      (recover P h).hom (recover P k).hom := by
  intro i x
  refine ((recovery P k).choose_spec i _).trans ?_
  refine (congrArg (((P V).read (𝟙 V) k).app i) (horizontal P f i x)).trans ?_
  erw [Solution.reads,Category.comp_id]
  exact ((P U).law (𝟙 U) f (Category.id_comp f) h k i x).symm.trans
    (congrArg ((D.map f h k).app i) ((recovery P h).choose_spec i x).symm)

end Partial

end Masullo.Complete.Crystals.GlobalBasis
