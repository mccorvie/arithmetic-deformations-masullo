module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Products
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Period

/-!
# The two roofs and their augmentation

Paper: Complete I.3.5.3.1, pp. 102–103. Keep all maps of algebras in one
diagram. Its last span is literally the integral period roof.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory

inductive Node where
| startNode
| openTerms
| finiteNode
| envelope
| middleNode
| witt

inductive Step : Node → Node → Type where
| stay (x : Node) : Step x x
| augmentBase : Step .startNode .openTerms
| includeStage : Step .finiteNode .openTerms
| evaluate : Step .finiteNode .envelope
| includeCommon : Step .middleNode .envelope
| divide : Step .middleNode .witt

@[expose] def composeStep {a b d : Node} (f : Step a b) (g : Step b d) : Step a d := by
  cases f with
  | stay => exact g
  | _ => cases g; constructor

instance nodeCategory : SmallCategory Node where
  Hom := Step
  id := Step.stay
  comp := composeStep
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

open Principal.Tuple CechLimit

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "Ind" => Atlas × SimplexCategory

/-- The chain algebras before taking any limits over the atlas. -/
@[expose] def termAt : Node → Ind ⥤ ChainAlgebra RW
| .startNode => (CategoryTheory.Prod.fst Atlas SimplexCategory ⋙ Atlas.underlying) ⋙ ordinary c
| .openTerms => terms (Factor.rings ⋙ ordinary c)
| .finiteNode => terms (samples c Factor.allFrames)
| .envelope => envelopes c
| .middleNode => Tuple.common c
| .witt => dividedWitt c

/-- The specialization map and both legs of the original fraction. -/
@[expose] def stepAt {x y : Node} (f : Step x y) : termAt c x ⟶ termAt c y := by
  cases f with
  | stay => exact 𝟙 _
  | augmentBase => exact ordinaryAugmentation c
  | includeStage => exact insertRows c
  | evaluate => exact specializeRows c ≫ toRows c
  | includeCommon => exact toEnvelope c
  | divide => exact toWitt c

@[expose] def path : Node ⥤ Ind ⥤ ChainAlgebra RW where
  obj := termAt c
  map := stepAt c
  map_id _ := rfl
  map_comp f g := by
    change Step _ _ at f g
    cases f <;> cases g <;> exact (Category.id_comp _).symm

@[expose] def lastSpan : WalkingSpan ⥤ Node :=
  Limits.span (C := Node) Step.includeCommon Step.divide

theorem path_last : lastSpan ⋙ path c = Limits.span (toEnvelope c) (toWitt c) := by
  refine CategoryTheory.Functor.ext (fun x => by rcases x with _ | (_ | _) <;> rfl) ?_
  intro x y f
  change WidePushoutShape.Hom x y at f
  cases f
  · rcases x with _ | (_ | _) <;> erw [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl
  · rename_i i
    cases i <;> erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl

open scoped NormedField Valued
open ToricNerve
attribute [local instance] BlockEvaluation.blockEvalNonunit BlockEvaluation.blockEvalComplete

theorem path_completion (d : Ind) :
    Presents ![(p.val : Ainf c), xi p.val c.C c.ε c.roots] (DerivedCategory.Q.map
      ((Ev).map (((path c).map Step.evaluate).app d))) :=
  rows_completion c d

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
