module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeWitt
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeResolution

/-!
# Functoriality of the comparison on a family of nerves

Paper: Complete I.3.5.3.1, pp. 102–103. Use the resolution of the period sheaf to form the
simultaneous period map. Restriction to a selection of rows preserves the completion
morphism.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued
open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition CoverRows
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

variable {E E₂ : Space c} (f : Map c E E₂)
local notation "q" => (p : ℕ)
local notation "A" => LargeRing (Ainf c)
local notation "X" => Space.space E
local notation "Y" => Space.space E₂
local notation "hX" => Space.analytic E
local notation "hY" => Space.analytic E₂
local notation "m" => Map.hom f
local notation "F₀" => proChange m hX hY
local notation "aₓ" => Space.scalars E
local notation "aᵧ" => Space.scalars E₂
local notation "JX" => ProEtale.analyticTopology X hX
local notation "JY" => ProEtale.analyticTopology Y hY

local notation "wc" => wittModuleChange c m hX hY aₓ aᵧ (Map.scalar f)
variable (L : Resolution c E) (H : Resolution c E₂)

variable {D : Type 1} [Category.{0} D]

/-- The completed period object with the coefficient universe of the rows. -/
@[expose] def period (B : Space c) : DerivedCategory (Sheaf (ProEtale.analyticTopology
    B.space B.analytic) (ModuleCat.{1} A)) :=
  analyticPeriodComplex c B.scalars B.analytic

/-- Write the resolution over the same scalar presentation as the rows. -/
@[expose] def Resolution.periodModel : InjectiveModel (period c E) := L.model

/-- The single comparison map from Witt coefficients to the chosen resolution. -/
@[expose] def Resolution.arrow :
    (HomologicalComplex.single _ (.up ℤ) 0).obj (siteAinfModules c E) ⟶ (Resolution.periodModel c L).presheaves :=
  (HomologicalComplex.single _ (.up ℤ) 0).map L.comparison ≫ presheafLift L.rep

local notation "cmpₓ" => Resolution.arrow c L
local notation "cmpᵧ" => Resolution.arrow c H
local notation "Iₓ" => Resolution.periodModel c L
local notation "Iᵧ" => Resolution.periodModel c H

theorem periodRows_completed
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    (b : Augments P T) (h : CechCovering JX T P)
    (h' : CechCovering JY (T ⋙ F₀) (pushFamily F₀ P)) :
    mapToSections Iₓ b h cmpₓ ≫ sectionsAcross F₀ T (completionAcross F₀ wc q) =
      Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
        mapToSections Iᵧ (pushAugment F₀ b) h' cmpᵧ :=
  mapToSections_completed F₀ (L.comparison) (H.comparison) (siteWittBase c f) wc
    q Iₓ Iᵧ b h h' (L.rep) (H.rep) (siteWitt_square c f L H)
    (L.unit) (H.unit)

private theorem combine {V : Type*} [Category* V] {x y z a b d : V}
    {i : x ⟶ y} {j : y ⟶ z} {s : z ⟶ a} {g : x ⟶ b} {l : b ⟶ d} {k : d ⟶ a}
    {t : b ⟶ z} (h : i ≫ j = g ≫ t) (r : l ≫ k = t ≫ s) :
    i ≫ j ≫ s = g ≫ l ≫ k := by
  rw [← Category.assoc, h, r, Category.assoc]

theorem periodRows_natural
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T' : D ⥤ AnalyticProEtale Y hY}
    (b : Augments P T) (h : CechCovering JX T P)
    (b' : Augments P' T') (h' : CechCovering JY T' P')
    (u : P' ⟶ pushFamily F₀ P) (r : T' ⟶ T ⋙ F₀)
    (e : ∀ n, u.app n ≫ (pushAugment F₀ b).app n = b'.app n ≫ r) :
    mapToSections Iₓ b h cmpₓ ≫ sectionsAcross F₀ T (completionAcross F₀ wc q) ≫
        sectionsRestrict JY A r (period c E₂) =
      Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
        Q.map (along (siteAinfModules c E₂) u) ≫ mapToSections Iᵧ b' h' cmpᵧ := by
  let h₁ : CechCovering JY (T ⋙ F₀) (pushFamily F₀ P) := push_covering F₀ h
  exact combine (periodRows_completed c f L H b h h₁)
    (mapToSections_change Iᵧ (pushAugment F₀ b) h₁ cmpᵧ b' h' u r e)

variable {I : Type} [SmallCategory I]
local notation "ρ" v:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) v
local notation "der" t:max => Functor.mapDerivedCategory t
open PointwiseEta

theorem selected_periodRows
    (v : I ⥤ Dᵒᵖ) (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (y : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T' : D ⥤ AnalyticProEtale Y hY}
    (b : Augments P T) (h : CechCovering JX T P)
    (b' : Augments P' T') (h' : CechCovering JY T' P')
    (u : P' ⟶ pushFamily F₀ P) (r : T' ⟶ T ⋙ F₀)
    (e : ∀ n, u.app n ≫ (pushAugment F₀ b).app n = b'.app n ≫ r)
    (a : v ⋙ T.op ⟶ x) (d : v ⋙ T'.op ⟶ y) (s : x ⋙ (F₀).op ⟶ y)
    (k : ∀ i, (r.app (v.obj i).unop).op ≫ d.app i = (F₀).op.map (a.app i) ≫ s.app i) :
    selected v T x a (mapToSections Iₓ b h cmpₓ) ≫
        periodAcross c m hX hY aₓ aᵧ f.scalar x y s =
      (der (ρ v)).map (Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
        Q.map (along (siteAinfModules c E₂) u)) ≫ selected v T' y d (mapToSections Iᵧ b' h' cmpᵧ) := by
  refine selected_natural F₀ v T T' x y r a d s (completionAcross F₀ wc q) k _ _ _ ?_
  exact (periodRows_natural c f L H b h b' h' u r e).trans (Category.assoc _ _ _).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
