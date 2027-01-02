module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRefine_Model

/-!
# Restriction of the analytic and formal comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The isomorphisms on the two diagrams commute with simultaneous refinement of covers and labels.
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

private theorem slide {𝒰 𝒱 : Type*} [Category* 𝒰] [Category* 𝒱] (F : 𝒰 ⥤ 𝒱)
    {x y z : 𝒰} {x' y' z' : 𝒱} (a₁ : x ≅ y) (b₁ : z ≅ y) (c₁ : x' ≅ y') (d₁ : z' ≅ y')
    (r₁ : F.obj x ⟶ x') (s : F.obj y ⟶ y') (t : F.obj z ⟶ z')
    (h : F.map a₁.hom ≫ s = r₁ ≫ c₁.hom) (k : F.map b₁.hom ≫ s = t ≫ d₁.hom) :
    F.map (a₁ ≪≫ b₁.symm).hom ≫ t = r₁ ≫ (c₁ ≪≫ d₁.symm).hom := by
  rw [← cancel_mono d₁.hom, Category.assoc, ← k, Iso.trans_hom, Iso.symm_hom,
    F.map_comp, Category.assoc, ← Category.assoc (F.map b₁.inv), ← F.map_comp,
    Iso.inv_hom_id, F.map_id, Category.id_comp, h, Category.assoc, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (E) in
theorem toFormalRows_refine
    (k : I' ⥤ I)
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (x' : I' ⥤ (AnalyticProEtale X hX)ᵒᵖ)
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ) (t' : I' ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (g : x ⋙ (proChange m hX hD).op ⟶ t ⋙ (ν).op) [IsIso g]
    (g' : x' ⋙ (proChange m hX hD).op ⟶ t' ⋙ (ν).op) [IsIso g']
    (j : k ⋙ x ⟶ x') (l : k ⋙ t ⟶ t') (hx : ∀ i, IsSubterminal (x.obj i).unop) :
    (ind k).map (toFormalRows c E x t g).hom ≫
        refineRows R₀ J₁ k t t' l ((RνFormal R₀ D).obj (formalPeriodComplex c D)) =
      refineRows R₀ J k x x' j (analyticPeriodComplex c a hX) ≫
        (toFormalRows c E x' t' g').hom := by
  exact slide (ind k) _ _ _ _ _ _ _
    (smoothTransport_refine c E k x x' t t' g g' j l hx)
    (pushRows_refine ν k t t' l (formalPeriodComplex c D))

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
