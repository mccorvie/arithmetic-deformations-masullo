module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Formal

/-!
# Refinement pullbacks of the coherent diagrams

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Theorem 17.2, pp. 117–120.
A refinement of finite affine covers over a map of smooth schemes acts on the
coherent q-crystalline diagram by substitution, and on the coherent formal AΩ
diagram by transposing the pullback of formal AΩ to the direct image and then
restricting sections along the inclusions of cover opens.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory
open Stacks.DerivedFunctor
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section QSide

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)
  {X Y : SmSch} (f : X ⟶ Y) {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
  (r : Refinement V U f.hom)

/-- Paper: Complete I.3.5.3.2, p. 103. The action of a refinement on the coherent
q-diagram, read on the reindexed derived diagram. Reindexing commutes with
localization because it is exact. -/
@[expose] def qDiagramPullMap :
    ((Functor.whiskeringLeft V.intersections U.intersections (ModuleCat.{1} b.ring)).obj
      r.reindex).mapDerivedCategory.obj (qDiagram b Y U) ⟶ qDiagram b X V :=
  ((Functor.whiskeringLeft V.intersections U.intersections (ModuleCat.{1} b.ring)).obj
      r.reindex).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (rings Y U ⋙ qLowerComplex b)) ≫ qDiagramPull b f r

end QSide

end Masullo.Foundations.PrismaticSite

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.DerivedFunctor
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.PrismaticSite PullbackClosure
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section FormalPull

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {X Y : SmSch} (f : X ⟶ Y)
  {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj} (r : Refinement V U f.hom)
  (D : QIntegralModel c X) (E : QIntegralModel c Y) (v : D.Z ⟶ E.Z)

/-- A compatible map of integral models carries each formal cover open of the
source into the inverse image of the corresponding formal cover open. -/
theorem formalCoverOpen_le (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom)
    (s : V.intersections) :
    (formalCoverOpen c X V D s).down ≤
      ((formalOpenMap v ha).obj (formalCoverOpen c Y U E (r.reindex.obj s))).down := by
  intro z hz
  have h := r.meet_le s hz
  have he : E.π (v z.val) = f.hom (D.π z.val) := by
    rw [← Scheme.Hom.comp_apply, hπ, Scheme.Hom.comp_apply]
  change E.π (v z.val) ∈ U.meet (r.reindex.obj s)
  rw [he]
  exact h

/-- The inclusions of cover opens, as a transformation of diagrams of formal opens. -/
@[expose] def formalCoverRefinement (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom) :
    r.reindex ⋙ formalCoverFun c Y U E ⋙ (formalOpenMap v ha).op ⟶
      formalCoverFun c X V D where
  app s := (homOfLE (formalCoverOpen_le c f r D E v ha hπ s)).op
  naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Paper: Complete I.3.5.3.2, p. 103. The pullback of the coherent formal AΩ
diagram along a refinement and a compatible map of integral models: transpose
the pullback of formal AΩ to the direct image, take reindexed derived sections
and restrict along the inclusions of cover opens. -/
@[expose] def formalCoverPull (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom) :
    ((Functor.whiskeringLeft V.intersections U.intersections (ModuleCat.{1} (Ainf c))).obj
      r.reindex).mapDerivedCategory.obj (formalCoverDiagram c Y U E) ⟶
      formalCoverDiagram c X V D :=
  ((Functor.whiskeringLeft V.intersections U.intersections (ModuleCat.{1} (Ainf c))).obj
      r.reindex).mapDerivedCategory.map
    ((coverDerivedSections (formalZariski E.a) (ULift.{1} (Ainf c)) (formalCoverFun c Y U E)
      (ULift.ringEquiv (R := Ainf c)).symm).map
      (((formalPullAdjunction (ULift.{1} (Ainf c)) v ha).homEquiv _ _)
        (AΩ_formal_pullback c D.atlas E.atlas v ha))) ≫
  (coverPushMap (formalZariski E.a) (formalZariski D.a) (ULift.{1} (Ainf c))
    (formalOpenMap v ha) (formalCoverFun c Y U E) (formalCoverFun c X V D) r.reindex
    (formalCoverRefinement c f r D E v ha hπ) (ULift.ringEquiv (R := Ainf c)).symm).app
      (AΩ_formal c D.atlas)

/-- Compatibility of the existing pullback on formal sections with descent along
the coherent cover diagrams. This is a statement about the formal side only:
it compares `formalSections_pullback`, defined through the inverse image and
the section map `formalPullSections`, with the transposed construction
`formalCoverPull` on the cover diagrams. -/
@[expose] def FormalCoverPullbackCompatibility : Prop :=
  ∀ {X Y : SmSch} (f : X ⟶ Y) {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (r : Refinement V U f.hom) (D : QIntegralModel c X) (E : QIntegralModel c Y)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom),
    formalSections_pullback c D.atlas E.atlas v ha ≫ (formalCoverDescent c X V D).hom =
      (formalCoverDescent c Y U E).hom ≫
        (coverDerivedLimitPull (Ainf c) r.reindex).app (formalCoverDiagram c Y U E) ≫
        (coverDerivedLimit V.intersections (Ainf c)).map (formalCoverPull c f r D E v ha hπ)

end FormalPull

end Masullo.Foundations.PrismaticSite.AOmega
