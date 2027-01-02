module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenChart_Across

/-!
# The unit on each open piece of the ambient smooth affine

Paper: Complete I.3.5.3.1, pp. 102–103. The formal-post functor identifies the top open on a piece with its ambient principal open. Apply the localized period comparison and the local criterion to that piece.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace OpenRows


open FixedCech ConstantsArrow CoverRows PullbackClosure ProperPullback FormalLeg
open TauCeti.AdicSpace ProEtale TauCeti GlobalComparison AnalyticSite Analytification AnalyticEtale
open DirectComparison.Refinement
open scoped NormedField Valued
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck towerLimitAdditive
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open Stacks.DerivedFunctor PullbackFinal PrincipalOpens ConstantsAssembly
variable {I : Type} [SmallCategory I]

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E : smoothZ.FullSubcategory} (Z : Principal.Piece E)

local notation "X" => affineGeneric c E
local notation "Y" => affineGeneric c (Principal.Piece.ring Z)
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hY" => affineGeneric_isLocallyNoetherianAnalytic c (Principal.Piece.ring Z)
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c (Principal.Piece.ring Z)
local notation "hD" => rigid_analytic D
local notation "hD'" => rigid_analytic D'
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology X hX
local notation "K" => ProEtale.analyticTopology Y hY
local notation "L" => ProEtale.analyticTopology (ModelCover.rigid D) hD
local notation "L'" => ProEtale.analyticTopology (ModelCover.rigid D') hD'
local notation "a" => affineGenericScalars c E
local notation "a'" => affineGenericScalars c (Principal.Piece.ring Z)
local notation "b" => Specialization.scalars D
local notation "b'" => Specialization.scalars D'
local notation "m" => Iso.hom (smoothModelRigidIso c E)
local notation "m'" => Iso.hom (smoothModelRigidIso c (Principal.Piece.ring Z))
local notation "n" => smoothFormalMap c (Principal.Piece.base Z)
local notation "r" => affineGenericMap c (Principal.Piece.base Z)
local notation "hn" => formalMap_scalars c D' D (smoothModelMap c (Principal.Piece.base Z)) (smoothModelMap_over c (Principal.Piece.base Z))
local notation "u" => proChange r hX hY
local notation "v" => proChange n hD hD'


open scoped TensorProduct
local notation "O" => 𝒪[Cyclo.C c]
local notation "B₁" => Analytification.sp (algebraMap O (O ⊗[ℤ] E.obj))
local notation "B₂" => Analytification.sp (algebraMap O (O ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (Principal.Piece.ring Z))))
local notation "J₁" => formalZariski B₁
local notation "J₂" => formalZariski B₂
local notation "U" => formalOpenMap (smoothModelMap c (Principal.Piece.base Z)) (smoothModelMap_over c (Principal.Piece.base Z))
local notation "ν" => ν_formal D
local notation "ν'" => ν_formal D'

local notation "M₁" => FormalOpens (formalSpace B₁)
local notation "M₂" => FormalOpens (formalSpace B₂)
local notation "P₁" => AnalyticProEtale (ModelCover.rigid D) hD
local notation "P₂" => AnalyticProEtale (ModelCover.rigid D') hD'
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "ρ" w0:max => Functor.obj (Functor.whiskeringLeft _ _ V) w0
local notation "der" F:max => Functor.mapDerivedCategory F

open PointwiseEta
local notation "M" => Principal.Piece.formalPost c Z
local notation "fa" => Principal.Piece.formalPostAdj c Z
local notation "pa" => analyticProPostAdj n hD hD'

/-- Test the actual unit at a principal piece. Its ambient affine requires no frame. -/
theorem piece_unit (hw : WittOnOpen c n hD hD' b b' hn) (h : PrincipalMayerVietoris c D') :
    IsIso (((CategoryTheory.evaluation _ V).obj (Z.formalObj c)).mapDerivedCategory.map
      ((derivedSheafificationAdj J₁ R₀).unit.app (formalDecalage c D))) := by
  have hp : Supported pa := post_supported n hD hD'
  have ha : Supported fa := fun {_ _} g => Z.formalPost_counit_iso c g
  have hi : IsIso ((derivedPull L L' R₀ v).map
      (formalPeriodComplex_pullback c D' D (smoothModelMap c Z.base)
        (smoothModelMap_over c Z.base))) := by
    erw [smooth_completionAcross c Z.base]
    exact completedOnOpen c n hD hD' b b' hn hw
  let k := formalOpenIso c Z.base pa hp (Z.formalPostνIso c) hi
  exact formal_chart_unit c Z.base fa ha (Z.formalObj c).unop
    (eqToIso (Z.formalPost_top_unop c).symm) k h

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
