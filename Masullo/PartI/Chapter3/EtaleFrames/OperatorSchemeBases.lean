module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSelected
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeTest

/-!
# The augmented family and the actual sections on the analytic images

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the augmentations of the analytic nerves
with their maps to the ambient bases. The formulas include the unit of the open immersion.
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
local notation "Top" B:max => ProEtale.analyticTopology (Space.space B) (Space.analytic B)

namespace Family
variable {c} (A : Family c R s)

open Masullo.Complete.EInfinity
open AlgebraicTopology

variable (x : I ⥤ (Site R)ᵒᵖ)
  (a : ∀ i, (x.obj i).unop ≅ (A.column i).analyticProObject)

/-- Use the prescribed system of analytic opens as the base of the family. -/
@[expose] def bases : Rows I ⥤ Site R := ULift.downFunctor ⋙ x.leftOp

/-- The base evaluated on the original index. -/
@[expose] def pickedBase : choose I ⋙ (bases x).op ≅ x :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Augment all the nerves. -/
@[expose] def cover : Augments A.nerves (bases x) × CechCovering (Top R) (bases x) A.nerves :=
  columnRows c (fun d : Rows I => A.column d.down.unop) A.nerves (bases x)
    (fun _ => Iso.refl _) (fun d => a d.down.unop)

local notation "A₀" => LargeRing (Ainf c)
variable (H : Resolution c R)

/-- Passage from the presheaf to derived sections over the analytic opens. -/
@[expose] def analytic :
    A.raw ⟶ (sectionsOn A₀ (Top R) x).obj (period c R) :=
  selected (choose I) (bases x) x (pickedBase x).hom (mapToSections
    (Resolution.periodModel c H) (cover A x a).1 (cover A x a).2 (Resolution.arrow c H))

theorem analytic_iso : IsIso ((derived (periodMu c) I).map (analytic A x a H)) := by
  apply (eta_selected (periodMu c) (choose I) (bases x) x (pickedBase x).hom _).mpr
  intro i
  exact (A.column i).test H (cover A x a).1 (cover A x a).2 ((choose I).obj i).unop (Iso.refl _)

variable {A} {B : Family c S t} (w : Change A B)
  (y : J ⥤ (Site S)ᵒᵖ)
  (b : ∀ j, (y.obj j).unop ≅ (B.column j).analyticProObject)
local notation "U" => proChange (Map.hom (Change.site w)) (Space.analytic R) (Space.analytic S)

/-- The selected parent base is the reindexed diagram. -/
@[expose] def parentBase :
    choose J ⋙ (parent w ⋙ bases x).op ⟶ w.index ⋙ x where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The map of augmentation objects over the actual site change. -/
@[expose] def baseChange (l : (w.index ⋙ x) ⋙ (U).op ⟶ y) :
    bases y ⟶ (parent w ⋙ bases x) ⋙ U where
  app i := (l.app i.down.unop).unop
  naturality i j u := by
    let g : j.down.unop ⟶ i.down.unop := Quiver.Hom.unop (ULift.downFunctor.map u)
    exact congrArg Quiver.Hom.unop (l.naturality g).symm

theorem baseChange_augments (l : (w.index ⋙ x) ⋙ (U).op ⟶ y) (n : SimplexCategoryᵒᵖ) :
    (changeNerves w).app n ≫
        (pushAugment U (restrictAugment (parent w) (cover A x a).1)).app n =
      (cover B y b).1.app n ≫ baseChange x w y l := by
  apply NatTrans.ext
  funext i
  exact push_unique U ((cover A x a).2.unique ((parent w).obj i)) _ _ _

end Family

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
