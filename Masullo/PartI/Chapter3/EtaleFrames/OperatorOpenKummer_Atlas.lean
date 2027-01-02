module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenKummer_Piece
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenDetection_Atlas

/-!
# Invertibility on the atlas of marked intersections

Paper: Complete I.3.5.3.1, pp. 102–103. The family of actual Kummer nerves gives the comparison in the derived category of diagrams, subject to the two Witt restriction properties and the criterion for marked covers.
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

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (A : Principal.Atlas)
open PointwiseEta Principal.AtlasOpens

local notation "D₀" z:max => smoothModel c z
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "rig" z:max => rigid_analytic (D₀ z)
local notation "gnd" z:max => Specialization.scalars (D₀ z)
local notation "r" => Principal.Atlas.base A
local notation "μ" => periodMu c
open scoped TensorProduct
local notation "O" => 𝒪[Cyclo.C c]
local notation "B" => Analytification.sp (algebraMap O
  (O ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj r)))
local notation "J" => formalZariski B
local notation "P" => Functor.obj (RνFormal R₀ (D₀ r)) (formalPeriodComplex c (D₀ r))

open PrincipalCech DerivedCech DirectComparison
open CechLimit
variable {D : Type 1} [Category.{0} D]
local notation "Idx" => (Functor.Elements
  (TupleSupport.labels (Principal.Cover.ι (Principal.Atlas.cover A))))ᵒᵖ
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c r
local notation "AX" => affineGeneric c r
local notation "JX" => ProEtale.analyticTopology AX hX
local notation "ev" t:max => Functor.obj
  (CategoryTheory.evaluation _ (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)) t
local notation "der" F:max => Functor.mapDerivedCategory F
local notation "cmp" => siteComparison c (E := r) (unitRepresentative c r)
local notation "Iₓ" => PrincipalCech.periodModel c r

theorem chart_coverToEta (hw : ∀ Z : Principal.Piece A.base,
      WittOnOpen c (smoothFormalMap c Z.base) (rig r) (rig Z.ring) (gnd r) (gnd Z.ring)
        (formalMap_scalars c (D₀ Z.ring) (D₀ r) (smoothModelMap c Z.base)
          (smoothModelMap_over c Z.base)))
    (hw' : ∀ Z : Principal.Piece A.base,
      WittOnOpen c (affineGenericMap c Z.base) hX
        (affineGeneric_isLocallyNoetherianAnalytic c Z.ring) (affineGenericScalars c r)
        (affineGenericScalars c Z.ring) (affineGenericScalars_natural c Z.base))
    (h : ∀ W, Marked.CoverCriterion c W) (v : Idx ⥤ Dᵒᵖ)
    {N : SimplicialObject (D ⥤ AnalyticProEtale AX hX)} {T : D ⥤ AnalyticProEtale AX hX}
    (b : Augments N T) (hc : CechCovering JX T N) (a : v ⋙ T.op ⟶ xA c A) [IsIso a]
    (e : ∀ i, nerveAt N (v.obj i).unop ≅
      (Principal.AtlasOpens.X A i).chartNerve c ⊥) :
    IsIso (coverToEta c A.base v (xA c A) b hc a (tA c A)
      (Principal.AtlasOpens.comparison c A).hom) :=
  atlas_coverToEta c A hw h v b hc a
    (fun i => CoverRows.test_chart c (Principal.AtlasOpens.X A i) ⊥
      (hw' _) h b hc (v.obj i).unop (e i))

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
