module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenNerve_Post
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenNerve_Values
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChartNerve

/-!
# The comparison on one framed piece

Paper: Complete I.3.5.3.1, pp. 102–103. After postcomposition with the open immersion the augmented diagram has the same module test as the local Kummer diagram for purposes of invertibility.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued

namespace CoverRows


open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {R : smoothZ.FullSubcategory} (Z : Principal.Piece R)
    (s : Set.Ici (Z.frame.completedUnits (.period c)))

open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition PointwiseEta OpenRows
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

open affineGeneric

local instance pieceOpen : PreAdicSpace.IsOpenImmersion (affineGenericMap c Z.base).hom :=
  isOpenImmersion_toAway c R Z.a

local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "Site" B:max => AnalyticProEtale (affineGeneric c B) (hA B)
local notation "J" B:max => ProEtale.analyticTopology (affineGeneric c B) (hA B)
local notation "scl" B:max => affineGenericScalars c B
local notation "q" => (p : ℕ)
local notation "A" => LargeRing (Ainf c)
local notation "m" => affineGenericMap c Z.base
local notation "post" => analyticProPost m (hA R) (hA Z.ring)
local notation "endpt" => Functor.obj (ν (ProEtale.analyticData (affineGeneric c Z.ring) (hA Z.ring)))
  (AnalyticEtale.base (hA Z.ring))
local notation "diag" => TiltedCech.periodDiagram c (E := Z.ring) Z.frame s
local notation "top" => TiltedCech.periodNerveCover c (E := Z.ring) Z.frame s
local notation "μ" => periodMu c
local notation "cmp" X:max => siteComparison c (E := X) (unitRepresentative c X)
local notation "mdl" X:max => PrincipalCech.periodModel c X
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
local notation "der" t:max => Functor.mapDerivedCategory t

variable {D : Type 1} [Category.{0} D]

local notation "ct" => (Functor.const D)
local notation "base" => Functor.obj ct endpt
local notation "localFamily" => (Functor.leftOp diag ⋙ ct)

private def pieceAugment : Augments (localFamily) (base) where
  app _ := (ct).map ((top).top.from _)
  naturality _ := NatTrans.ext (funext fun _ => (top).top.hom_ext _ _)

private def pieceCover : CechCovering (J Z.ring) (base) (localFamily) where
  cover _ := periodObject c (E := Z.ring) Z.frame s
  toBase _ := ProEtale.periodCover c (E := Z.ring) Z.frame s
  covers _ := (top).covers
  proj _ n := (top).proj ⦋n⦌
  nerve _ :=
    { power := fun n => (top).power ⦋n⦌
      map := fun σ i => (top).natural σ i }
  unique _ _ := (top).top.hom_ext

theorem test_piece (hw : WittOnOpen c m (hA R) (hA Z.ring) (scl R) (scl Z.ring)
      (affineGenericScalars_natural c Z.base))
    (ht : IsIso ((moduleLEta μ).map (Q.map (cechTotal.map
      (nerveValuesMap (Functor.leftOp diag) (cmp Z.ring))))))
    {P : SimplicialObject (D ⥤ Site R)} {T : D ⥤ Site R}
    (b : Augments P T) (h : CechCovering (J R) T P) (z : D)
    (e : nerveAt P z ≅ Z.chartNerve c s) :
    IsIso ((moduleLEta μ).map ((der (ev (op z))).map
      (mapToSections (mdl R) b h (cmp R)))) := by
  let T₁ : D ⥤ Site Z.ring := base
  let P₁ : SimplicialObject (D ⥤ Site Z.ring) := localFamily
  let t : ∀ d : D, (T₁ ⋙ post).obj d ≅ Z.analyticProObject c :=
    fun _ => analyticProPostTerminal m (hA R) (hA Z.ring) (top).top
  let hp := (chartRows c (fun _ : D => Z) (fun _ => s) (pushFamily post P₁) (T₁ ⋙ post)
    (fun _ => Iso.refl _) t).2
  let b₁ : Augments P₁ T₁ := pieceAugment c Z s
  let h₁ : CechCovering (J Z.ring) T₁ P₁ := pieceCover c Z s
  have hl := (mapToSections_value_iff (mdl Z.ring) b₁ h₁ (cmp Z.ring) z
    (moduleLEta μ)).mpr ht
  have hr := test_post c Z.base hw b₁ h₁ hp z hl
  exact (mapToSections_value_iff (mdl R) b h (cmp R) z (moduleLEta μ)).mpr
    ((nerveValuesMap_iff (cmp R) e (moduleLEta μ)).mpr
      ((mapToSections_value_iff (mdl R) (pushAugment post b₁) hp (cmp R) z
        (moduleLEta μ)).mp hr))

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
