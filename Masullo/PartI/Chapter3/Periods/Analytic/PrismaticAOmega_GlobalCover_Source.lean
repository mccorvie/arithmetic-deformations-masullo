module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSource

/-!
# The named q-diagram pullback on the category of marked intersections

Paper: Complete I.3.5.3.2, pp. 103–104. Apply the simultaneous
principal refinement to the given map of smooth schemes. The restriction
of the augmentation is computed with the actual q-site pullback.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open IntegralQPeriod.Principal Tuple
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

variable {X Y : SmSch} {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
  (f : X ⟶ Y) (r : Refinement V U f.hom)
  (A : CoverDiagram (rings Y U)) (B : CoverDiagram (rings X V))

/-- Choose compatible principal data on the receiving intersections over
both the source system and its own original system. -/
theorem common :
    ∃ C : CoverDiagram (rings X V),
      Nonempty (CoverDiagram.Change (r.ringMap f) (A.restrict r.reindex) C) ∧
      Nonempty (CoverDiagram.Change (𝟙 (rings X V)) B C) :=
  CoverDiagram.common (r.ringMap f) (A.restrict r.reindex) B

variable (w : CoverDiagram.Change (r.ringMap f) (A.restrict r.reindex) B)

/-- Map of the atlas diagrams lying over the named map of coordinate rings. -/
@[expose] def atlasMap : r.reindex ⋙ A.atlas ⟶ B.atlas := w.transformation

theorem atlasMap_underlying :
    Functor.whiskerRight (atlasMap f r A B w) Atlas.underlying = r.ringMap f := rfl

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ N) t
local notation "D" t:max => Functor.mapDerivedCategory (W t)
local notation "cmp" t:max u:max => Functor.mapDerivedCategoryCompIso (W t) (W u)
local notation "a" => atlasMap f r A B w
local notation "k" => Refinement.reindex r
local notation "l" => Tuple.reselect k a
local notation "m" => Tuple.moveFactors k a
local notation "s" => CoverDiagram.atlas A
local notation "t" => CoverDiagram.atlas B
local notation "P" => qDiagram (QBase.period c) Y U

/-- The pullback on the q-site agrees with the chart map before augmentation. -/
theorem qPull_eq :
    qDiagramPullMap (.period c) f r =
      DiagramRoof.change k a (Atlas.underlying ⋙ qLowerComplex (.period c)) := rfl

/-- Paper: Complete I.3.5.3.2, p. 104. The q-to-Kummer augmentation
commutes with the given coherent pullback in the derived category
of the full receiving incidence diagram. -/
theorem qPull_square :
    (cmp k (outer t)).inv.app P ≫
        (D (outer t)).map (qDiagramPullMap (.period c) f r) ≫ qToRows c t =
      (cmp (outer s) l).inv.app P ≫
        (D l).map (qToRows c s) ≫ DiagramRoof.change l m (AtlasOpens.kummerOnFactors c) :=
  qToRows_change c k a

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
