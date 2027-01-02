module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRefine_Sheaf

/-!
# Functoriality of the comparison with the sheafified décalage

Paper: Complete I.3.5.3.1, pp. 102–103. This square uses the actual pushforward of the geometric pullback on the entire diagram.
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

theorem chartEta_natural
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (x' : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ) (t' : I ⥤ (FormalOpens (formalSpace B₂))ᵒᵖ)
    (g : x ⋙ (proChange m hX hD).op ⟶ t ⋙ (ν).op) [IsIso g]
    (g' : x' ⋙ (proChange m' hY hD').op ⟶ t' ⋙ (ν').op) [IsIso g']
    (j : x ⋙ (u).op ⟶ x') (k : t ⋙ (U).op ⟶ t')
    (hx : ∀ i, IsSubterminal (x.obj i).unop) :
    (derived μ I).map
        (periodAcross c r hX hY a a' (affineGenericScalars_natural c f) x x' j) ≫
        chartEta c E' x' t' g' =
      chartEta c E x t g ≫ etaAlong c f t t' k := by
  have h := toFormalRows_natural c f x x' t t' g g' j k hx
  have he := siteUnit_across μ J₁ J₂ U t t' k
    (beforeEtaPush c D' D (smoothModelMap c f) (smoothModelMap_over c f))
  unfold chartEta etaAlong
  erw [← Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp, Category.assoc, he]
  exact (Category.assoc _ _ _).symm

variable (E) in
theorem chartEta_refine
    (k : I' ⥤ I)
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (x' : I' ⥤ (AnalyticProEtale X hX)ᵒᵖ)
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ) (t' : I' ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (g : x ⋙ (proChange m hX hD).op ⟶ t ⋙ (ν).op) [IsIso g]
    (g' : x' ⋙ (proChange m hX hD).op ⟶ t' ⋙ (ν).op) [IsIso g']
    (j : k ⋙ x ⟶ x') (l : k ⋙ t ⟶ t') (hx : ∀ i, IsSubterminal (x.obj i).unop) :
    (reindex μ k).hom.app ((sectionsOn R₀ J x).obj (analyticPeriodComplex c a hX)) ≫
      (derived μ I').map (refineRows R₀ J k x x' j (analyticPeriodComplex c a hX)) ≫
        chartEta c E x' t' g' =
      (ind k).map (chartEta c E x t g) ≫ refineRows R₀ J₁ k t t' l ((η₁).obj P₁) := by
  have h := toFormalRows_refine c E k x x' t t' g g' j l hx
  have hidx := (reindex μ k).hom.naturality (toFormalRows c E x t g).hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at hidx
  have hs := siteUnit_refinement μ J₁ t k t' l P₁
  unfold chartEta
  erw [← Category.assoc ((derived μ I').map _), ← (derived μ I').map_comp, ← h,
    (derived μ I').map_comp, Category.assoc ((derived μ I').map _), ← Category.assoc, ← hidx,
    Category.assoc, hs, (ind k).map_comp ((derived μ I).map (toFormalRows c E x t g).hom) (siteUnit μ J₁ t P₁)]
  exact (Category.assoc _ _ _).symm

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
