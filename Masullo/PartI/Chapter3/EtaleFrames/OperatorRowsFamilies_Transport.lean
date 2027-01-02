module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsFamilies_Select

/-!
# The comparison over the entire target diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The index, analytic site, Kummer nerve and formal opens may all change together.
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

variable {D' : Type 1} [Category.{0} D'] {I' : Type} [SmallCategory I']
local notation "J₁" => formalZariski B₁
local notation "P₁" => Functor.obj (RνFormal A D₁) (formalPeriodComplex c D₁)
local notation "η₁" => sheafifiedEta J₁ A μ

/-- Single map on the Witt cochains, with selection of the rows over the new site. -/
@[expose] def pickedTransport
    (r : D' ⥤ D) (v : I ⥤ Dᵒᵖ) (k : I' ⥤ I) (w : I' ⥤ D'ᵒᵖ)
    (z : k ⋙ v ⟶ w ⋙ r.op)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)}
    {P' : SimplicialObject (D' ⥤ AnalyticProEtale Y hY)}
    (u : P' ⟶ pushFamily F₀ (restrictFamily r P)) :
    (der (ρ k)).obj (pickedCochains c E v P) ⟶ pickedCochains c E' w P' :=
  sourceRestriction r v k w z (siteAinfModules c E) P ≫ pickedChange c f w u

/-- The corresponding map of the formal rows. -/
@[expose] def etaTransport (k : I' ⥤ I)
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (t' : I' ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (t'' : I' ⥤ (FormalOpens (formalSpace B₂))ᵒᵖ)
    (j : k ⋙ t ⟶ t') (l : t' ⋙ (U).op ⟶ t'') :
    (der (ρ k)).obj (etaRows c E t) ⟶ etaRows c E' t'' :=
  refineRows A J₁ k t t' j ((η₁).obj P₁) ≫ etaAlong c f t' t'' l

private theorem joined {𝒱 : Type*} [Category* 𝒱] {a b d e h : 𝒱}
    {i : a ⟶ b} {j : b ⟶ d} {k : d ⟶ e} {l : a ⟶ h} {q' : h ⟶ e}
    (H : i ≫ j ≫ k = l ≫ q') {w : 𝒱} (s : e ⟶ w) :
    i ≫ j ≫ k ≫ s = l ≫ q' ≫ s := by
  rw [← Category.assoc j, ← Category.assoc i, H, Category.assoc]

theorem coverToEta_transport
    (r : D' ⥤ D) (v : I ⥤ Dᵒᵖ) (k : I' ⥤ I) (w : I' ⥤ D'ᵒᵖ)
    (z : k ⋙ v ⟶ w ⋙ r.op)
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (y : I' ⥤ (AnalyticProEtale X hX)ᵒᵖ)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    (b : Augments P T) (h : CechCovering JX T P)
    (a : v ⋙ T.op ⟶ x) (d : w ⋙ (r ⋙ T).op ⟶ y) (s : k ⋙ x ⟶ y)
    (hs : ∀ i, a.app (k.obj i) ≫ s.app i = T.op.map (z.app i) ≫ d.app i)
    (t : I ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ) (t' : I' ⥤ (FormalOpens (formalSpace B₁))ᵒᵖ)
    (g : x ⋙ (r₁).op ⟶ t ⋙ (ν₁).op) [IsIso g]
    (g' : y ⋙ (r₁).op ⟶ t' ⋙ (ν₁).op) [IsIso g']
    (j : k ⋙ t ⟶ t') (hx : ∀ i, IsSubterminal (x.obj i).unop)
    (x' : I' ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    {P' : SimplicialObject (D' ⥤ AnalyticProEtale Y hY)} {T' : D' ⥤ AnalyticProEtale Y hY}
    (b' : Augments P' T') (h' : CechCovering JY T' P')
    (u : P' ⟶ pushFamily F₀ (restrictFamily r P)) (i : T' ⟶ (r ⋙ T) ⋙ F₀)
    (e : ∀ n, u.app n ≫ (pushAugment F₀ (restrictAugment r b)).app n = b'.app n ≫ i)
    (a' : w ⋙ T'.op ⟶ x') (s' : y ⋙ (F₀).op ⟶ x')
    (hs' : ∀ j₀, (i.app (w.obj j₀).unop).op ≫ a'.app j₀ = (F₀).op.map (d.app j₀) ≫ s'.app j₀)
    (t'' : I' ⥤ (FormalOpens (formalSpace B₂))ᵒᵖ)
    (g'' : x' ⋙ (r₂).op ⟶ t'' ⋙ (ν₂).op) [IsIso g'']
    (j' : t' ⋙ (U).op ⟶ t'') (hy : ∀ i, IsSubterminal (y.obj i).unop) :
    (PointwiseEta.reindex μ k).hom.app (pickedCochains c E v P) ≫
      (derived μ I').map (pickedTransport c f r v k w z u) ≫ coverToEta c E' w x' b' h' a' t'' g'' =
        (der (ρ k)).map (coverToEta c E v x b h a t g) ≫ etaTransport c f k t t' t'' j j' := by
  have h₁ := coverToEta_restrict c E r v k w z x y b h a d s hs t t' g g' j hx
  have h₂ := coverToEta_natural c f w y x' (restrictAugment r b) (restrictCover r h) b' h'
    u i e d a' s' hs' t' t'' g' g'' j' hy
  unfold pickedTransport etaTransport
  erw [(derived μ I').map_comp (sourceRestriction r v k w z (siteAinfModules c E) P)
    (pickedChange c f w u), Category.assoc ((derived μ I').map _), h₂]
  exact joined h₁ _

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
