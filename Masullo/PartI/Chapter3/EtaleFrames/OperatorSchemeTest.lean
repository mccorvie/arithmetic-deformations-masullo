module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeColumn
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitialCover

/-!
# Local detection on each ambient column

Paper: Complete I.3.5.3.1, pp. 102–103. Restrict the ambient comparison to the nerve of one
open immersion and use the local Kummer cover to test the resulting morphism.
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

open Principal Principal.Tuple
open scoped Simplicial
variable {E : Space c}
local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "Site" B:max => AnalyticProEtale (Space.space B) (Space.analytic B)
local notation "J" B:max => ProEtale.analyticTopology (Space.space B) (Space.analytic B)

namespace Column
variable {c} (X : Column c E)
local notation "R" => Factor.rings.obj (Column.factor X)
local notation "F" => Factor.frames (Column.factor X)
local notation "j" => Column.incl X
local notation "hX" => Space.analytic E
local notation "post" => analyticProPost j hX (hA R)

open PointwiseEta OpenRows
local notation "endpt" => Functor.obj (ν (ProEtale.analyticData (affineGeneric c R) (hA R)))
  (AnalyticEtale.base (hA R))
local notation "diag" => TiltedCech.periodDiagram c (E := R) F ⊥
local notation "top" => TiltedCech.periodNerveCover c (E := R) F ⊥
local notation "μ" => periodMu c
local notation "V" => (ModuleCat (LargeRing (Ainf c)) : Type 2)
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ V) t
local notation "der" t:max => Functor.mapDerivedCategory t
local notation "L" => onAffine c R

variable {D : Type 1} [Category.{0} D]

local notation "ct" => (Functor.const D)
local notation "base" => Functor.obj ct endpt
local notation "localFamily" => (Functor.leftOp diag ⋙ ct)

private def pieceAugment : Augments (localFamily) (base) where
  app _ := (ct).map ((top).top.from _)
  naturality _ := NatTrans.ext (funext fun _ => (top).top.hom_ext _ _)

private def pieceCover : CechCovering (ProEtale.analyticTopology (affineGeneric c R) (hA R)) (base) (localFamily) where
  cover _ := periodObject c (E := R) F ⊥
  toBase _ := ProEtale.periodCover c (E := R) F ⊥
  covers _ := (top).covers
  proj _ n := (top).proj ⦋n⦌
  nerve _ :=
    { power := fun n => (top).power ⦋n⦌
      map := fun σ i => (top).natural σ i }
  unique _ _ := (top).top.hom_ext

/-- On an individual embedded chart the criterion applies to the actual
ambient comparison. This includes the case of an empty generic fibre. -/
theorem test (H : Resolution c E)
    {P : SimplicialObject (D ⥤ Site E)} {T : D ⥤ Site E}
    (b : Augments P T) (h : CechCovering (J E) T P) (z : D)
    (e : nerveAt P z ≅ X.chartNerve) :
    IsIso ((moduleLEta μ).map ((der (ev (op z))).map
      (mapToSections (Resolution.periodModel c H) b h (Resolution.arrow c H)))) := by
  let T₁ : D ⥤ AnalyticProEtale (affineGeneric c R) (hA R) := base
  let P₁ : SimplicialObject (D ⥤ AnalyticProEtale (affineGeneric c R) (hA R)) := localFamily
  let t : ∀ d : D, (T₁ ⋙ post).obj d ≅ X.analyticProObject :=
    fun _ => analyticProPostTerminal j hX (hA R) (top).top
  let hp := (columnRows c (fun _ : D => X) (pushFamily post P₁) (T₁ ⋙ post)
    (fun _ => Iso.refl _) t).2
  let b₁ : Augments P₁ T₁ := pieceAugment X
  let h₁ : CechCovering (ProEtale.analyticTopology (affineGeneric c R) (hA R)) T₁ P₁ :=
    pieceCover X
  have ht := test_local c (openPiece X.factor.label) ⊥ (Marked.coverCriterion c)
  have hl := (mapToSections_value_iff (Resolution.periodModel c L) b₁ h₁
    (Resolution.arrow c L) z (moduleLEta μ)).mpr ht
  have hw := wittOnOpen j hX (hA R) c E.scalars (affineGenericScalars c R) X.projection.scalar
  have hr := test_post c X.projection H L hw b₁ h₁ hp z hl
  exact (mapToSections_value_iff (Resolution.periodModel c H) b h (Resolution.arrow c H) z
    (moduleLEta μ)).mpr ((nerveValuesMap_iff (Resolution.arrow c H) e (moduleLEta μ)).mpr
      ((mapToSections_value_iff (Resolution.periodModel c H) (pushAugment post b₁) hp
        (Resolution.arrow c H) z (moduleLEta μ)).mp hr))

end Column

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
