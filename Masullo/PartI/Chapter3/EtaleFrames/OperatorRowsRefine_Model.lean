module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRefine_Image
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Affine

/-!
# Change of index across the model isomorphism

Paper: Complete I.3.5.3.1, pp. 102–103. Subterminality supplies compatibility of the maps on the analytic objects.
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
variable (E) in
theorem smoothTransport_refine
    (k : I' ⥤ I)
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (x' : I' ⥤ (AnalyticProEtale X hX)ᵒᵖ)
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ) (t' : I' ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (g : x ⋙ (proChange m hX hD).op ⟶ t ⋙ (ν).op) [IsIso g]
    (g' : x' ⋙ (proChange m hX hD).op ⟶ t' ⋙ (ν).op) [IsIso g']
    (j : k ⋙ x ⟶ x') (l : k ⋙ t ⟶ t') (hx : ∀ i, IsSubterminal (x.obj i).unop) :
    (ind k).map (periodAcross c m hX hD a b (smoothModelRigidIso_scalars c E)
      x (t ⋙ (ν).op) g) ≫
        refineRows R₀ L k (t ⋙ (ν).op) (t' ⋙ (ν).op) (refineImage ν k t t' l)
          (formalPeriodComplex c D) =
      refineRows R₀ J k x x' j (analyticPeriodComplex c a hX) ≫
        periodAcross c m hX hD a b (smoothModelRigidIso_scalars c E) x' (t' ⋙ (ν).op) g' := by
  refine sectionsAcross_refine (proChange m hX hD) k x _ x' _ g g' j (refineImage ν k t t' l)
    (completionAcross (proChange m hX hD)
      (wittModuleChange c m hX hD a b (smoothModelRigidIso_scalars c E)) p.val) ?_
  intro i
  apply Quiver.Hom.unop_inj
  exact push_unique (proChange m hX hD) (fun _ α β => hx (k.obj i) α β) _ _ _

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
