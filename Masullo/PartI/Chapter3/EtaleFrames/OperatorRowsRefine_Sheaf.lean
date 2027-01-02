module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRefine_Formal
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsSite_Marked

/-!
# Décalage on the formal diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Keep the sheafification unit explicit when transporting the comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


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
    {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')

local notation "X" => affineGeneric c E
local notation "Y" => affineGeneric c E'
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hY" => affineGeneric_isLocallyNoetherianAnalytic c E'
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "hD" => rigid_analytic D
local notation "hD'" => rigid_analytic D'
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology X hX
local notation "K" => ProEtale.analyticTopology Y hY
local notation "L" => ProEtale.analyticTopology (ModelCover.rigid D) hD
local notation "L'" => ProEtale.analyticTopology (ModelCover.rigid D') hD'
local notation "a" => affineGenericScalars c E
local notation "a'" => affineGenericScalars c E'
local notation "b" => Specialization.scalars D
local notation "b'" => Specialization.scalars D'
local notation "m" => Iso.hom (smoothModelRigidIso c E)
local notation "m'" => Iso.hom (smoothModelRigidIso c E')
local notation "n" => smoothFormalMap c f
local notation "r" => affineGenericMap c f
local notation "hn" => formalMap_scalars c D' D (smoothModelMap c f) (smoothModelMap_over c f)
local notation "u" => proChange r hX hY
local notation "v" => proChange n hD hD'


open scoped TensorProduct
local notation "O" => 𝒪[Cyclo.C c]
local notation "B₁" => Analytification.sp (algebraMap O (O ⊗[ℤ] E.obj))
local notation "B₂" => Analytification.sp (algebraMap O (O ⊗[ℤ] E'.obj))
local notation "J₁" => formalZariski B₁
local notation "J₂" => formalZariski B₂
local notation "U" => formalOpenMap (smoothModelMap c f) (smoothModelMap_over c f)
local notation "ν" => ν_formal D
local notation "ν'" => ν_formal D'
local notation "Δ" => Iso.symm (formalMap_νChange D' D (smoothModelMap c f) (smoothModelMap_over c f))

variable {I' : Type} [SmallCategory I']
local notation "ind" k:max => Functor.mapDerivedCategory
  (Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R₀ : Type 2)) k)

local notation "P₁" => Functor.obj (RνFormal R₀ D) (formalPeriodComplex c D)
local notation "P₂" => Functor.obj (RνFormal R₀ D') (formalPeriodComplex c D')
local notation "η₁" => sheafifiedEta J₁ R₀ (periodMu c)
local notation "η₂" => sheafifiedEta J₂ R₀ (periodMu c)
local notation "μ" => periodMu c

variable (E) in
/-- Sections of the sheafified décalage on the smooth formal model. -/
@[expose] def etaRows (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ) :=
  (sectionsOn R₀ J₁ t).obj ((η₁).obj P₁)

/-- The direct-image arrow in the definition of the geometric transfer. -/
@[expose] def etaAlong
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ) (t' : I ⥤ (FormalOpens (formalSpace B₂))ᵒᵖ)
    (k : t ⋙ (U).op ⟶ t') :
    etaRows c E t ⟶ etaRows c E' t' :=
  PointwiseEta.sectionsAcross J₁ J₂ U t t' k
    ((η₁).map (beforeEtaPush c D' D (smoothModelMap c f) (smoothModelMap_over c f)) ≫
      (sheafifiedEtaPush J₁ J₂ R₀ μ U).app P₂)

variable (E) in
/-- First pass from the affine generic fibre to the formal model, then sheafify. -/
@[expose] def chartEta
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (g : x ⋙ (proChange m hX hD).op ⟶ t ⋙ (ν).op) [IsIso g] :
    (derived μ I).obj ((sectionsOn R₀ J x).obj (analyticPeriodComplex c a hX)) ⟶
      etaRows c E t :=
  (derived μ I).map (toFormalRows c E x t g).hom ≫ siteUnit μ J₁ t P₁

variable (E) in
theorem chartEta_isIso
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (g : x ⋙ (proChange m hX hD).op ⟶ t ⋙ (ν).op) [IsIso g]
    (h : IsIso (siteUnit μ J₁ t P₁)) :
    IsIso (chartEta c E x t g) := by
  exact IsIso.comp_isIso' ((derived μ I).mapIso (toFormalRows c E x t g)).isIso_hom h

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
