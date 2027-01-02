module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Square
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Formal

/-!
# From the analytic site to the formal diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Identify the sections on an affine analytic chart with sections of the direct image on the selected formal opens. This identification uses the original specialization functor.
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

variable (E) in
/-- The analytic-to-formal identification for one small family of corresponding opens. -/
@[expose] def toFormalRows
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (g : x ⋙ (proChange m hX hD).op ⟶ t ⋙ (ν).op) [IsIso g] :
    (sectionsOn R₀ J x).obj (analyticPeriodComplex c a hX) ≅
      (sectionsOn R₀ J₁ t).obj ((RνFormal R₀ D).obj (formalPeriodComplex c D)) :=
  @asIso _ _ _ _ _ (smoothTransport_isIso c E x (t ⋙ (ν).op) g) ≪≫
    (pushRows J₁ L R₀ ν t (formalPeriodComplex c D)).symm

private theorem slide {V : Type*} [Category* V] {x y z x' y' z' : V}
    (a₁ : x ≅ y) (b₁ : z ≅ y) (c₁ : x' ≅ y') (d₁ : z' ≅ y') (r₁ : x ⟶ x')
    (s : y ⟶ y') (t : z ⟶ z')
    (h : a₁.hom ≫ s = r₁ ≫ c₁.hom) (k : b₁.hom ≫ s = t ≫ d₁.hom) :
    (a₁ ≪≫ b₁.symm).hom ≫ t = r₁ ≫ (c₁ ≪≫ d₁.symm).hom := by
  rw [← cancel_mono d₁.hom, Category.assoc, ← k, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, h, Category.assoc, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem toFormalRows_natural
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (x' : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ) (t' : I ⥤ (FormalOpens (formalSpace B₂))ᵒᵖ)
    (g : x ⋙ (proChange m hX hD).op ⟶ t ⋙ (ν).op) [IsIso g]
    (g' : x' ⋙ (proChange m' hY hD').op ⟶ t' ⋙ (ν').op) [IsIso g']
    (j : x ⋙ (u).op ⟶ x') (k : t ⋙ (U).op ⟶ t')
    (hx : ∀ i, IsSubterminal (x.obj i).unop) :
    (toFormalRows c E x t g).hom ≫
        PointwiseEta.sectionsAcross J₁ J₂ U t t' k
          (beforeEtaPush c D' D (smoothModelMap c f) (smoothModelMap_over c f)) =
      periodAcross c r hX hY a a' (affineGenericScalars_natural c f) x x' j ≫
        (toFormalRows c E' x' t' g').hom := by
  exact slide _ _ _ _ _ _ _
    (smoothTransport_square c f x x' _ _ g g' j
      (imageArrow ν v U ν' Δ t t' k) hx)
    (formalPushRows c D' D (smoothModelMap c f) (smoothModelMap_over c f) t t' k)

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
