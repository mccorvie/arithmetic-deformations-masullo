module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeLinear

/-!
# Families of compatible analytic embeddings

Paper: Complete I.3.5.3.1, pp. 102–103. Assemble the open immersions and their Kummer nerves
into a diagram. A change of family includes both a selection of factors and a map of spaces.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued
open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition CoverRows
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open Principal Principal.Tuple AtlasOpens PointwiseEta
attribute [local instance] uliftCategory
variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {R S : Space c} {s : I ⥤ Factor} {t : J ⥤ Factor}
local notation "Rows" U:max => (ULift (Uᵒᵖ) : Type 1)
local notation "Site" B:max => AnalyticProEtale (Space.space B) (Space.analytic B)

/-- An open immersion of every factor over the same ambient analytic space.
The relation on maps is required on the original indexing category. -/
structure Family (R : Space c) (s : I ⥤ Factor) where
  projection : ∀ i, Map c R (affine c (Factor.rings.obj (s.obj i)))
  opened : ∀ i, PreAdicSpace.IsOpenImmersion (projection i).hom.hom
  comm : ∀ {i j} (u : i ⟶ j), affineGenericMap c (Factor.rings.map (s.map u)) ≫
    (projection i).hom = (projection j).hom

namespace Family
variable {c} (A : Family c R s)

/-- A column of the family. -/
@[expose] def column (i : I) : Column c R where
  factor := s.obj i
  projection := A.projection i
  immersion := A.opened i

/-- The given restriction viewed over the identity. -/
@[expose] def along {i j : I} (g : i ⟶ j) :
    Column.Link (𝟙 R.space) (A.column i) (A.column j) :=
  ⟨s.map g, (A.comm g).trans (Category.comp_id _).symm⟩

/-- Change of family including the map on the base space. -/
structure Change (B : Family c S t) where
  site : Map c R S
  index : J ⥤ I
  selection : index ⋙ s ⟶ t
  square : ∀ i, affineGenericMap c (Factor.rings.map (selection.app i)) ≫
    (A.column (index.obj i)).incl = (B.column i).incl ≫ site.hom

/-- Lift to the site universe for the nerve construction. -/
@[expose] def choose (I : Type) [SmallCategory I] : I ⥤ (Rows I)ᵒᵖ :=
  opOp _ ⋙ ULift.upFunctor.op

/-- All the embedded nerves and their ordinary restriction maps. -/
@[expose] def diagram : Iᵒᵖ ⥤ SimplicialObject (Site R) where
  obj i := (A.column i.unop).chartNerve
  map u := (A.along u.unop).restrict
  map_id _ := Column.Link.restrict_id _ (s.map_id _)
  map_comp u v := (Column.Link.restrict_comp (A.along v.unop) (A.along u.unop)
    (A.along ((u ≫ v).unop)) (s.map_comp _ _).symm).symm

/-- The simplicial family with the full outer indexing. -/
@[expose] def nerves : SimplicialObject (Rows I ⥤ Site R) :=
  (ULift.downFunctor ⋙ A.diagram).flip

variable {A} {B : Family c S t} (w : Change A B)
local notation "U" => proChange (Map.hom (Change.site w)) (Space.analytic R) (Space.analytic S)
local notation "k" => Change.index w

/-- The pointwise change of columns. -/
@[expose] def Change.link (i : J) :
    Column.Link w.site.hom (A.column (w.index.obj i)) (B.column i) :=
  ⟨w.selection.app i, w.square i⟩

/-- Change on the lifted nerve index. -/
@[expose] def parent : Rows J ⥤ Rows I :=
  ULift.downFunctor ⋙ (k).op ⋙ ULift.upFunctor

/-- The parent agrees with the original change after lifting. -/
@[expose] def rowIndex : k ⋙ choose I ⟶ choose J ⋙ (parent w).op where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

theorem commutes {i j : J} (g : i ⟶ j) (n : SimplexCategoryᵒᵖ) :
    (B.along g).restrict.app n ≫ (w.link i).change.app n =
      (w.link j).change.app n ≫ (U).map ((A.along (w.index.map g)).restrict.app n) := by
  let l : Column.Link w.site.hom (A.column (w.index.obj i)) (B.column j) :=
    { arrow := w.selection.app i ≫ t.map g
      square := by
        erw [Factor.rings.map_comp, affineGenericMap_comp, Category.assoc, w.square i,
          ← Category.assoc, B.comm g]
        rfl }
  exact (Column.Link.change_after (w.link i) (B.along g) l rfl n).trans
    (Column.Link.change_before (A.along (w.index.map g)) (w.link j) l
      (w.selection.naturality g) n).symm

/-- The change of simplicial objects in the category of whole families. -/
@[expose] def changeNerves :
    B.nerves ⟶ pushFamily U (restrictFamily (parent w) A.nerves) where
  app n :=
    { app i := (w.link i.down.unop).change.app n
      naturality := fun _ _ u => commutes w (Quiver.Hom.unop (ULift.downFunctor.map u)) n }
  naturality _ _ g := NatTrans.ext (funext fun d => (w.link d.down.unop).change.naturality g)

end Family

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
