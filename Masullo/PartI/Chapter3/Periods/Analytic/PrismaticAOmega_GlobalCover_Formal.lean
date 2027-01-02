module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Opens
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSections

/-!
# Formal sections on the incidence diagram

Paper: Complete I.3.5.3.2, pp. 103–104. Both the selected opens and
the coefficients use the given model. The square for pullback holds
in the derived category of diagrams over all the marked intersections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open IntegralQPeriod IntegralQPeriod.Principal Tuple PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
  (A : CoverDiagram (rings Y U)) (B : CoverDiagram (rings X V))

local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "ψ" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ N) t
local notation "D" t:max => Functor.mapDerivedCategory (W t)
local notation "cmp" t:max u:max => Functor.mapDerivedCategoryCompIso (W t) (W u)
local notation "s" => CoverDiagram.atlas A
local notation "t" => CoverDiagram.atlas B
local notation "Idx" a:max => (Functor.Elements (labels a))ᵒᵖ

/-- Sections of the ambient formal AΩ on all ordered tuples. -/
@[expose] def formalRows (E : QIntegralModel c Y) : DerivedCategory (Idx s ⥤ N) :=
  ((coverScalars R₀ ψ).functor.mapDerivedCategory).obj
    ((sectionsOn R₀ (formalZariski E.a) ((tupleCharts A).opens E)).obj (AΩ_formal c E.atlas))

/-- The actual augmentation from the prescribed finite affine cover. -/
@[expose] def formalToRows (E : QIntegralModel c Y) :
    (D (outer s)).obj (formalCoverDiagram c Y U E) ⟶ formalRows A E :=
  onSubopens ψ (formalZariski E.a) (outer s) (formalCoverFun c Y U E)
    ((tupleCharts A).opens E) (tupleAugment A E) (AΩ_formal c E.atlas)

variable (f : X ⟶ Y) (r : Refinement V U f.hom)
  (w : CoverDiagram.Change (r.ringMap f) (A.restrict r.reindex) B)
  (F : QIntegralModel c X) (E : QIntegralModel c Y) (v : F.Z ⟶ E.Z)

local notation "a" => atlasMap f r A B w
local notation "k" => Refinement.reindex r
local notation "l" => Tuple.reselect k a
local notation "P" => formalCoverDiagram c Y U E

/-- Pullback along the selected arrows between marked tuples. -/
@[expose] def formalRowsPull (ha : v ≫ E.a = F.a) (hπ : v ≫ E.π = F.π ≫ f.hom) :
    (D l).obj (formalRows A E) ⟶ formalRows B F :=
  onAcross ψ (formalZariski E.a) (formalZariski F.a) (formalOpenMap v ha)
    l ((tupleCharts A).opens E) ((tupleCharts B).opens F) (tupleRestriction f r A B w F E v ha hπ)
    (((formalPullAdjunction R₀ v ha).homEquiv _ _) (AΩ_formal_pullback c F.atlas E.atlas v ha))

theorem formalPull_square (ha : v ≫ E.a = F.a) (hπ : v ≫ E.π = F.π ≫ f.hom) :
    (cmp k (outer t)).inv.app P ≫
      (D (outer t)).map (formalCoverPull c f r F E v ha hπ) ≫ formalToRows B F =
    (cmp (outer s) l).inv.app P ≫
      (D l).map (formalToRows A E) ≫ formalRowsPull A B f r w F E v ha hπ := by
  have h := namedAcross ψ (formalZariski E.a) (formalZariski F.a) (formalOpenMap v ha)
    k (outer t) (formalCoverFun c Y U E) (formalCoverFun c X V F)
    (formalCoverRefinement c f r F E v ha hπ)
    (((formalPullAdjunction R₀ v ha).homEquiv _ _) (AΩ_formal_pullback c F.atlas E.atlas v ha))
    ((tupleCharts B).opens F) (tupleAugment B F) (l ⋙ (tupleCharts A).opens E)
    (Functor.whiskerLeft l (tupleAugment A E)) (tupleRestriction f r A B w F E v ha hπ)
    (fun _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  refine h.trans ?_
  have e := onSubopens_comp ψ (formalZariski E.a) (outer s) l (formalCoverFun c Y U E)
    ((tupleCharts A).opens E) (tupleAugment A E) (AΩ_formal c E.atlas)
    (l ⋙ (tupleCharts A).opens E) (𝟙 _) (Functor.whiskerLeft l (tupleAugment A E))
    (fun _ => Category.comp_id _)
  unfold formalRowsPull
  erw [onAcross_eq, ← e, Category.assoc, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
