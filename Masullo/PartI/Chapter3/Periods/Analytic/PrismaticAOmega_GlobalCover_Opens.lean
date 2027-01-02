module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Source

/-!
# The ambient diagram of formal opens for ordered intersections

Paper: Complete I.3.5.3.2, pp. 103–104. All the tuples in a system of
principal covers determine opens in one special fibre. The original
formal cover and its refinement map restrict to this system.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open IntegralQPeriod.Principal Tuple
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothZ.FullSubcategory
local notation "Idx" s:max => (Functor.Elements (labels s))ᵒᵖ

variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {I J : Type} [SmallCategory I] [SmallCategory J]
  {R : I ⥤ Sm} {S : J ⥤ Sm}

/-- A system of smooth affine open immersions over a ring diagram. -/
structure Charts (Y : SmSch) (R : I ⥤ Sm) where
  chart (i : I) : Chart Y (R.obj i)
  comm {i j : I} (g : i ⟶ j) :
    Spec.map (R.map g).hom ≫ (chart i).j = (chart j).j

namespace Charts

variable (A : Charts Y R) (D : QIntegralModel c Y)

theorem antitone {i j : I} (g : i ⟶ j) :
    ((A.chart j).support D).down ≤ ((A.chart i).support D).down := by
  intro z h
  obtain ⟨x, hx⟩ := h
  exact ⟨Spec.map (R.map g).hom x, (congrArg (fun f => f x) (A.comm g)).trans hx⟩

/-- The formal supports in the one ambient model. -/
@[expose] def opens : I ⥤ (FormalOpens (formalSpace D.a))ᵒᵖ where
  obj i := op ((A.chart i).support D)
  map g := (homOfLE (A.antitone D g)).op

/-- Refinement condition on the original affine opens. -/
@[expose] def Over (B : Charts X S) (f : X.obj ⟶ Y.obj) (k : J ⥤ I) (u : k ⋙ R ⟶ S) : Prop :=
  ∀ j, Spec.map (u.app j).hom ≫ (A.chart (k.obj j)).j = (B.chart j).j ≫ f

/-- Induced formal restriction, over the specified morphism of models. -/
@[expose] def restrict (B : Charts X S) (E : QIntegralModel c X)
    (f : X.obj ⟶ Y.obj) (k : J ⥤ I) (u : k ⋙ R ⟶ S) (h : A.Over B f k u)
    (v : E.Z ⟶ D.Z) (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f) :
    k ⋙ A.opens D ⋙ (formalOpenMap v ha).op ⟶ B.opens E where
  app j := (homOfLE ((A.chart (k.obj j)).support_le D (B.chart j) E (u.app j)
    f v ha hπ (h j))).op
  naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

section Tuples

variable {s : I ⥤ Atlas} {t : J ⥤ Atlas}
  (P : Charts Y (s ⋙ Atlas.underlying)) (Q : Charts X (t ⋙ Atlas.underlying))

/-- The affine immersion of each tuple, compatible with arbitrary arrows
of the category of elements, including repetitions and degeneracies. -/
@[expose] def pieces : Charts Y (incidence s ⋙ Factor.rings) where
  chart x := (P.chart ((outer s).obj x)).principal (openPiece ((incidence s).obj x).label)
  comm {x y} g := by
    have h : Spec.map ((s ⋙ Atlas.underlying).map ((outer s).map g)).hom ≫
        (P.chart ((outer s).obj x)).j = (P.chart ((outer s).obj y)).j ≫ 𝟙 Y.obj :=
      (P.comm ((outer s).map g)).trans (Category.comp_id _).symm
    exact (Chart.principal_map h (Factor.selected ((incidence s).map g))).trans
      (Category.comp_id _)

theorem pieces_over (f : X.obj ⟶ Y.obj) (k : J ⥤ I) (u : k ⋙ s ⟶ t)
    (h : P.Over Q f k (Functor.whiskerRight u Atlas.underlying)) :
    P.pieces.Over Q.pieces f (reselect k u) (Functor.whiskerRight (moveFactors k u) Factor.rings) :=
  fun x => Chart.principal_map (h ((outer t).obj x)) (Factor.selected ((moveFactors k u).app x))

theorem pieces_le (x : Idx s) :
    ((P.pieces.chart x).support D).down ≤ ((P.chart ((outer s).obj x)).support D).down := by
  intro z hz
  obtain ⟨y, hy⟩ := hz
  exact ⟨Spec.map ((tupleBase s).app x).hom y, hy⟩

/-- Restriction along the augmentation inside a single formal site. -/
@[expose] def toPieces : outer s ⋙ P.opens D ⟶ P.pieces.opens D where
  app x := (homOfLE (P.pieces_le D x)).op
  naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

end Tuples

end Charts

variable {U : FiniteAffines Y.obj} {V : FiniteAffines X.obj}

/-- Use the actual rings of the given finite affine cover. -/
@[expose] def intersections (Y : SmSch) (U : FiniteAffines Y.obj) :
    Charts Y (rings Y U) where
  chart := Chart.intersection Y U
  comm := Chart.intersection_map Y U

theorem intersections_opens (D : QIntegralModel c Y) :
    (intersections Y U).opens D = formalCoverFun c Y U D := by
  refine CategoryTheory.Functor.ext (fun i => congrArg op (Chart.intersection_support D U i)) ?_
  intro _ _ _
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

variable (f : X ⟶ Y) (r : Refinement V U f.hom)
  (A : CoverDiagram (rings Y U)) (B : CoverDiagram (rings X V))
  (w : CoverDiagram.Change (r.ringMap f) (A.restrict r.reindex) B)

/-- The marked version of the affine chart diagram. -/
@[expose] def tupleCharts (A : CoverDiagram (rings Y U)) :
    Charts Y (incidence A.atlas ⋙ Factor.rings) :=
  Charts.pieces (s := A.atlas) (intersections Y U)

/-- Restrict the specified diagram of the outer cover to the tuple supports. -/
@[expose] def tupleAugment (A : CoverDiagram (rings Y U)) (D : QIntegralModel c Y) :
    outer A.atlas ⋙ formalCoverFun c Y U D ⟶ (tupleCharts A).opens D :=
  Functor.whiskerLeft (outer A.atlas) (eqToHom (intersections_opens (U := U) D).symm) ≫
    Charts.toPieces (s := A.atlas) D (intersections Y U)

local notation "a" => atlasMap f r A B w
local notation "k" => Refinement.reindex r
local notation "l" => Tuple.reselect k a
local notation "m" => Tuple.moveFactors k a

theorem tupleCharts_over :
    (tupleCharts A).Over (tupleCharts B) f.hom l (Functor.whiskerRight m Factor.rings) :=
  Charts.pieces_over (s := A.atlas) (t := B.atlas) (intersections Y U) (intersections X V)
    f.hom k a (r.square f)

/-- The refinement on ordered intersections in the original ambient models. -/
@[expose] def tupleRestriction (D : QIntegralModel c X) (E : QIntegralModel c Y)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom) :
    l ⋙ (tupleCharts A).opens E ⋙ (formalOpenMap v ha).op ⟶ (tupleCharts B).opens D :=
  Charts.restrict (tupleCharts A) E (tupleCharts B) D f.hom l
    (Functor.whiskerRight m Factor.rings) (tupleCharts_over f r A B w) v ha hπ

/-- The square with the named transformation of formal opens on the
outer intersections commutes before taking sections. -/
theorem tupleRestriction_square (D : QIntegralModel c X) (E : QIntegralModel c Y)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom) :
    Functor.whiskerLeft (outer B.atlas) (formalCoverRefinement c f r D E v ha hπ) ≫
      tupleAugment B D =
    Functor.whiskerLeft l (Functor.whiskerRight (tupleAugment A E) (formalOpenMap v ha).op) ≫
      tupleRestriction f r A B w D E v ha hπ :=
  NatTrans.ext (funext fun _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _))

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
