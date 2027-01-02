module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_SourceEdges

/-!
# Reading the coherent source arrows on alternating cochains

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.1.1, p. 98. A strict map
of cosimplicial algebras gives the same map on arity one as its map
of alternating cochains. In particular this applies to the entire
triangle over the Habiro ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "Sm" => smoothZ.FullSubcategory

local notation "SB" => Affine.commonFunctor
local notation "HB" => Hab.commonFunctor habiroData
local notation "res(" f ")" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras f)
open SSet SSet.HomotopyCategory AlgebraRoof.Family
local notation "Down" => ULiftHom.down

open OperatorSingleton CechLimit

section

variable {R : Type} [CommRing R]
variable (F : Sm ⥤ SimplexCategory ⥤ CommAlgCat.{0} R)

local notation "r" => CommRingCat.of R
local notation "U" => AlgebraRoof.forget r
local notation "A" => RelativeAlgebra.functor R
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor
  (ModuleCat R : Type 1) ⋙ DerivedCategory.Q)

@[expose] def alternatingMark :
    read (realization F) ⋙ U ≅ Down ⋙ F ⋙ AC :=
  realizationMark (Down ⋙ F ⋙ A) ≪≫
    Functor.isoWhiskerLeft (Down ⋙ F)
      ((Functor.isoWhiskerLeft (A) (forgetIso r)).symm ≪≫ OperatorOrdinal.alternatingIso R)

variable {F} {G : Sm ⥤ SimplexCategory ⥤ CommAlgCat.{0} R}

theorem alternatingMark_natural (u : F ⟶ G) :
    Rows.readOver (realizeEdge u) ≫ (alternatingMark G).hom =
      (alternatingMark F).hom ≫ Functor.whiskerLeft Down (Functor.whiskerRight u (AC)) := by
  let w := Functor.whiskerRight (Functor.whiskerLeft Down u) (A)
  let m := (Functor.isoWhiskerLeft (A) (forgetIso r)).symm ≪≫ OperatorOrdinal.alternatingIso R
  have h := realizationMark_natural w
  change Rows.readOver (realizeEdge u) ≫
      (realizationMark (Down ⋙ G ⋙ A)).hom ≫ (Functor.isoWhiskerLeft (Down ⋙ G) m).hom =
    ((realizationMark (Down ⋙ F ⋙ A)).hom ≫ (Functor.isoWhiskerLeft (Down ⋙ F) m).hom) ≫ _
  erw [← Category.assoc, h, Category.assoc (realizationMark (Down ⋙ F ⋙ A)).hom,
    Category.assoc (realizationMark (Down ⋙ F ⋙ A)).hom]
  refine congrArg ((realizationMark (Down ⋙ F ⋙ A)).hom ≫ ·) ?_
  refine NatTrans.ext (funext fun i => ?_)
  exact m.hom.naturality (u.app i.objDown)

end

theorem expansion_read :
    Rows.readOver expansionEdge ≫ (alternatingMark (SB ⋙ res(taylor))).hom =
      (alternatingMark HB).hom ≫ Functor.whiskerLeft Down (Functor.whiskerRight expand
        (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor
          (ModuleCat Habiro : Type 1) ⋙ DerivedCategory.Q)) :=
  alternatingMark_natural expand

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
