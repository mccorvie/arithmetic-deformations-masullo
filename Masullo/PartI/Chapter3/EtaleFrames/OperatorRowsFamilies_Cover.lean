module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsFamilies_Restriction
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRefine_Change
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Periods

/-!
# Witt cochains and the sheafified formal décalage

Paper: Complete I.3.5.3.1, pp. 102–103. Use the actual unit representative on the affine analytic site throughout.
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

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  [PeriodPair c] {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')

local notation "q" => (p : ℕ)
local notation "A" => LargeRing (Ainf c)
local notation "X" => affineGeneric c E
local notation "Y" => affineGeneric c E'
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hY" => affineGeneric_isLocallyNoetherianAnalytic c E'
local notation "m" => affineGenericMap c f
local notation "F₀" => proChange m hX hY
local notation "aₓ" => affineGenericScalars c E
local notation "aᵧ" => affineGenericScalars c E'
local notation "SX" => ProEtale.analyticData X hX
local notation "SY" => ProEtale.analyticData Y hY
local notation "JX" => ProEtale.analyticTopology X hX
local notation "JY" => ProEtale.analyticTopology Y hY
local notation "Int" => integralChange m hX hY
local notation "W" => specialTilt q ⋙ fullWitt q
local notation "Pₓ" => completedColimit SX (analyticPlus X) q ⋙ W
local notation "Pᵧ" => completedColimit SY (analyticPlus Y) q ⋙ W

local notation "wc" => wittModuleChange c m hX hY aₓ aᵧ (affineGenericScalars_natural c f)

open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive
variable {D : Type 1} [Category.{0} D]

local notation "cmpₓ" => siteComparison c (E := E) (unitRepresentative c E)
local notation "cmpᵧ" => siteComparison c (E := E') (unitRepresentative c E')
local notation "Iₓ" => PrincipalCech.periodModel c E
local notation "Iᵧ" => PrincipalCech.periodModel c E'


variable {I : Type} [SmallCategory I]
local notation "ρ" v:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) v
local notation "der" t:max => Functor.mapDerivedCategory t
open PointwiseEta


open scoped TensorProduct
local notation "O" => 𝒪[Cyclo.C c]
local notation "B₁" => Analytification.sp (algebraMap O (O ⊗[ℤ] E.obj))
local notation "B₂" => Analytification.sp (algebraMap O (O ⊗[ℤ] E'.obj))
local notation "D₁" => smoothModel c E
local notation "D₂" => smoothModel c E'
local notation "U" => formalOpenMap (smoothModelMap c f) (smoothModelMap_over c f)
local notation "ν₁" => ν_formal D₁
local notation "ν₂" => ν_formal D₂
local notation "r₁" => proChange (Iso.hom (smoothModelRigidIso c E)) hX (rigid_analytic D₁)
local notation "r₂" => proChange (Iso.hom (smoothModelRigidIso c E')) hY (rigid_analytic D₂)
local notation "μ" => periodMu c
variable (E) in
/-- Cochains on the selected analytic covers, before applying décalage. -/
@[expose] def pickedCochains (v : I ⥤ Dᵒᵖ)
    (P : SimplicialObject (D ⥤ AnalyticProEtale X hX)) :=
  (der (ρ v)).obj (Q.obj (cochains (siteAinfModules c E) P))

variable (E) in
/-- The actual map from the décalage of Witt cochains to the rows of the formal model. -/
@[expose] def coverToEta
    (v : I ⥤ Dᵒᵖ) (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    (b : Augments P T) (h : CechCovering JX T P) (a : v ⋙ T.op ⟶ x)
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (g : x ⋙ (r₁).op ⟶ t ⋙ (ν₁).op) [IsIso g] :
    (derived μ I).obj (pickedCochains c E v P) ⟶ etaRows c E t :=
  (derived μ I).map (selected v T x a (mapToSections Iₓ b h cmpₓ)) ≫ chartEta c E x t g

/-- Witt base change followed by the given map of the entire simplicial family. -/
@[expose] def pickedChange (v : I ⥤ Dᵒᵖ)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} (u : P' ⟶ pushFamily F₀ P) :
    pickedCochains c E v P ⟶ pickedCochains c E' v P' :=
  (der (ρ v)).map (Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
    Q.map (along (siteAinfModules c E') u))

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
