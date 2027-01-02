module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsFamilies_Cover

/-!
# Changing the analytic base and the Čech cover

Paper: Complete I.3.5.3.1, pp. 102–103. The arrow on the left is the specified Witt base change and the pullback along the simplicial map.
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

theorem coverToEta_natural
    (v : I ⥤ Dᵒᵖ) (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (y : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T' : D ⥤ AnalyticProEtale Y hY}
    (b : Augments P T) (h : CechCovering JX T P)
    (b' : Augments P' T') (h' : CechCovering JY T' P')
    (u : P' ⟶ pushFamily F₀ P) (r : T' ⟶ T ⋙ F₀)
    (e : ∀ n, u.app n ≫ (pushAugment F₀ b).app n = b'.app n ≫ r)
    (a : v ⋙ T.op ⟶ x) (d : v ⋙ T'.op ⟶ y) (s : x ⋙ (F₀).op ⟶ y)
    (k : ∀ i, (r.app (v.obj i).unop).op ≫ d.app i = (F₀).op.map (a.app i) ≫ s.app i)
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ) (t' : I ⥤ (FormalOpens (formalSpace B₂))ᵒᵖ)
    (g : x ⋙ (r₁).op ⟶ t ⋙ (ν₁).op) [IsIso g]
    (g' : y ⋙ (r₂).op ⟶ t' ⋙ (ν₂).op) [IsIso g']
    (j : t ⋙ (U).op ⟶ t') (hx : ∀ i, IsSubterminal (x.obj i).unop) :
    (derived μ I).map (pickedChange c f v u) ≫ coverToEta c E' v y b' h' d t' g' =
      coverToEta c E v x b h a t g ≫ etaAlong c f t t' j := by
  have h₁ := selected_periodRows c f v x y b h b' h' u r e a d s k
  have h₂ := chartEta_natural c f x y t t' g g' s j hx
  unfold coverToEta pickedChange
  erw [← Category.assoc, ← (derived μ I).map_comp, ← h₁, (derived μ I).map_comp,
    Category.assoc, h₂]
  exact (Category.assoc _ _ _).symm

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
