module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeLinear

/-!
# Restriction with fixed ambient space

Paper: Complete I.3.5.3.1, pp. 102–103. Identify the Witt maps for a restriction within a
fixed ambient space. This makes the comparison compatible with arrows of the index category.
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

open Principal Principal.Tuple DirectComparison.Refinement Masullo.Foundations.ChartSite
attribute [local instance] analyticPowerLimits analyticPowerPreserves

namespace Column
variable {c} {R S T : Space c}
  {X : Column c R} {Y : Column c S} {Z : Column c T}
  (f : Map c R S)

open TiltedCech AlgebraicTopology AtlasOpens
open scoped Simplicial
local notation "M" B:max => siteAinfModules c B
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "alt" => alternatingCofaceMapComplex V

/-- Identity of the ambient space with its structural scalars. -/
@[expose] def identityMap (R : Space c) : Map c R R :=
  ⟨𝟙 _, by rw [op_id, adicPlus.map_id]; rfl⟩

/-- The identity inclusion from the given column to itself. -/
@[expose] def selfLink (X : Column c R) : Link (𝟙 R.space) X X :=
  ⟨𝟙 _, by rw [Factor.rings.map_id, affineGenericMap_id, Category.id_comp, Category.comp_id]⟩

variable {U : Column c R}

/-- Ordinary restriction on the presheaf values. -/
@[expose] def within (u : Link (𝟙 R.space) X U) : X.ambient ⟶ U.ambient :=
  Functor.whiskerRight (NatTrans.rightOp u.restrict) (M R)

theorem within_eq (u : Link (𝟙 R.space) X U) :
    ambientChange (identityMap R) (selfLink X) ≫ within u =
      ambientChange (identityMap R) u := by
  apply NatTrans.ext
  funext n
  have h := congrArg (fun a => (M R).map (Quiver.Hom.op a))
    (Link.change_after (selfLink X) u u (Category.id_comp _) (op n))
  erw [op_comp, Functor.map_comp] at h
  change (_ ≫ (M R).map ((selfLink X).change.app (op n)).op) ≫
    (M R).map (u.restrict.app (op n)).op = _ ≫ _
  erw [Category.assoc, h]
  rfl

theorem along_square (h : ∀ T, Marked.CoverCriterion c T) (u : Link f.hom X Y) :
    (alt).map (ambientChange f u) ≫ Y.toWitt =
      X.toWitt ≫ (localCoefficients c h).map u.arrow := by
  rw [localCoefficients_map]
  exact u.toWitt_change f

theorem within_square (h : ∀ T, Marked.CoverCriterion c T) (u : Link (𝟙 R.space) X U) :
    (alt).map (within u) ≫ U.toWitt = X.toWitt ≫ (localCoefficients c h).map u.arrow := by
  have := X.toWitt_iso h
  have hi : (alt).map (ambientChange (identityMap R) (selfLink X)) = 𝟙 _ := by
    erw [← cancel_mono X.toWitt, along_square (identityMap R) h (selfLink X)]
    erw [(localCoefficients c h).map_id X.factor, Category.id_comp, Category.comp_id]
  have hm := congrArg (alt).map (within_eq u)
  rw [CategoryTheory.Functor.map_comp, hi, Category.id_comp] at hm
  exact (congrArg (· ≫ U.toWitt) hm).trans (along_square (identityMap R) h u)

end Column

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
