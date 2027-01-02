module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeNerve
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenKummer_Atlas

/-!
# Detection on the postcomposition of an open nerve

Paper: Complete I.3.5.3.1, pp. 102–103. Test equality after restricting to the given open
immersion and evaluating the Witt coefficients. This also compares images of the local maps.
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
local notation "SX" => ProEtale.analyticData X hX
local notation "SY" => ProEtale.analyticData Y hY
local notation "JX" => ProEtale.analyticTopology X hX
local notation "JY" => ProEtale.analyticTopology Y hY
local notation "W" => specialTilt q ⋙ fullWitt q
local notation "Pₓ" => completedColimit SX (analyticPlus X) q ⋙ W
local notation "Pᵧ" => completedColimit SY (analyticPlus Y) q ⋙ W

variable (L : Resolution c E) (H : Resolution c E₂)
variable {D : Type 1} [Category.{0} D]
local notation "cmpₓ" => Resolution.arrow c L
local notation "cmpᵧ" => Resolution.arrow c H
local notation "Iₓ" => Resolution.model L
local notation "Iᵧ" => Resolution.model H

variable {I : Type} [SmallCategory I]
local notation "ρ" v:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) v
local notation "der" t:max => Functor.mapDerivedCategory t
open PointwiseEta

open OpenRows
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
local notation "μ" => periodMu c

variable (E) in
/-- Cochains on the selected analytic covers, before applying décalage. -/
@[expose] def pickedCochains (v : I ⥤ Dᵒᵖ)
    (P : SimplicialObject (D ⥤ AnalyticProEtale X hX)) :=
  (der (ρ v)).obj (Q.obj (cochains (siteAinfModules c E) P))

/-- Witt base change followed by the given map of the entire simplicial family. -/
@[expose] def pickedChange (v : I ⥤ Dᵒᵖ)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} (u : P' ⟶ pushFamily F₀ P) :
    pickedCochains c E v P ⟶ pickedCochains c E₂ v P' :=
  (der (ρ v)).map (Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
    Q.map (along (siteAinfModules c E₂) u))

theorem test_change [PreAdicSpace.IsOpenImmersion (m).hom]
    (hw : WittOnOpen c m hX hY aₓ aᵧ f.scalar)
    (v : I ⥤ Dᵒᵖ) (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (y : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T' : D ⥤ AnalyticProEtale Y hY}
    (b : Augments P T) (h : CechCovering JX T P)
    (b' : Augments P' T') (h' : CechCovering JY T' P')
    (u : P' ⟶ pushFamily F₀ P) (r : T' ⟶ T ⋙ F₀)
    (e : ∀ n, u.app n ≫ (pushAugment F₀ b).app n = b'.app n ≫ r)
    (a : v ⋙ T.op ⟶ x) (d : v ⋙ T'.op ⟶ y) (s : x ⋙ (F₀).op ⟶ y)
    (k : ∀ i, (r.app (v.obj i).unop).op ≫ d.app i = (F₀).op.map (a.app i) ≫ s.app i)
    [IsIso a] [IsIso d] [IsIso s]
    (hx : ∀ i, ∃ W₀, Nonempty ((x.obj i).unop ⟶ (analyticProPost m hX hY).obj W₀))
    (hu : IsIso (pickedChange c f v u))
    (ht : ∀ i, IsIso ((moduleLEta μ).map ((der (ev (v.obj i))).map
      (mapToSections Iᵧ b' h' cmpᵧ)))) :
    ∀ i, IsIso ((moduleLEta μ).map ((der (ev (v.obj i))).map
      (mapToSections Iₓ b h cmpₓ))) := by
  apply (eta_selected μ v T x a (mapToSections Iₓ b h cmpₓ)).mp
  have ht' := (eta_selected μ v T' y d (mapToSections Iᵧ b' h' cmpᵧ)).mpr ht
  have hp := periodAcross_open c m hX hY aₓ aᵧ f.scalar hw x hx y s
  have he := selected_periodRows c f L H v x y b h b' h' u r e a d s k
  apply (isIso_comp_right_iff _ ((derived μ I).map
    (periodAcross c m hX hY aₓ aᵧ f.scalar x y s))).mp
  erw [← Functor.map_comp, he, Functor.map_comp]
  exact IsIso.comp_isIso' ((derived μ I).mapIso (@asIso _ _ _ _ _ hu)).isIso_hom ht'

theorem test_change_at [PreAdicSpace.IsOpenImmersion (m).hom]
    (hw : WittOnOpen c m hX hY aₓ aᵧ f.scalar)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T' : D ⥤ AnalyticProEtale Y hY}
    (b : Augments P T) (h : CechCovering JX T P)
    (b' : Augments P' T') (h' : CechCovering JY T' P')
    (u : P' ⟶ pushFamily F₀ P) (r : T' ⟶ T ⋙ F₀)
    (e : ∀ n, u.app n ≫ (pushAugment F₀ b).app n = b'.app n ≫ r)
    (z : D) [IsIso (r.app z)]
    (hz : ∃ W₀, Nonempty (T.obj z ⟶ (analyticProPost m hX hY).obj W₀))
    (hu : IsIso (Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
      Q.map (along (siteAinfModules c E₂) u)))
    (ht : IsIso ((moduleLEta μ).map ((der (ev (op z))).map
      (mapToSections Iᵧ b' h' cmpᵧ)))) :
    IsIso ((moduleLEta μ).map ((der (ev (op z))).map (mapToSections Iₓ b h cmpₓ))) := by
  let v : Discrete Unit ⥤ Dᵒᵖ := (Functor.const _).obj (op z)
  let s : (v ⋙ T.op) ⋙ (F₀).op ⟶ v ⋙ T'.op := Functor.whiskerLeft v (NatTrans.op r)
  have : IsIso s := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ s fun _ => ?_
    exact inferInstanceAs (IsIso (r.app z).op)
  have hk (i : Discrete Unit) :
      (r.app (v.obj i).unop).op ≫ NatTrans.app (𝟙 (v ⋙ T'.op)) i =
      (F₀).op.map (NatTrans.app (𝟙 (v ⋙ T.op)) i) ≫ s.app i := by
    erw [NatTrans.id_app, NatTrans.id_app, Category.comp_id, (F₀).op.map_id, Category.id_comp]
    rfl
  have hu' : IsIso (pickedChange c f v u) := by
    unfold pickedChange
    exact ((der (ρ v)).mapIso (@asIso _ _ _ _ _ hu)).isIso_hom
  exact test_change c f L H hw v _ _ b h b' h' u r e (𝟙 _) (𝟙 _) s hk (fun _ => hz)
    hu' (fun _ => ht) (Discrete.mk ())

open scoped Simplicial

local notation "post" => analyticProPost (m) hX hY
local notation "adj" => analyticProPostAdj (m) hX hY

variable [PreAdicSpace.IsOpenImmersion f.hom.hom]

theorem wittBase_post (Z : AnalyticProEtale Y hY) :
    IsIso ((siteWittBase c f).app (op ((post).obj Z)) ≫
      (siteAinfModules c E₂).map ((adj).unit.app Z).op) := by
  let h : (Pₓ).obj (op ((post).obj Z)) ⟶ (Pᵧ).obj (op Z) :=
    (wittRestriction c f).app (op ((post).obj Z)) ≫ (Pᵧ).map ((adj).unit.app Z).op
  have ht : IsIso h := wittPost_iso m hX hY Z q
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (Equiv.ulift.symm.bijective.comp
    ((ConcreteCategory.bijective_of_isIso h).comp Equiv.ulift.bijective))

theorem test_post
    (hw : WittOnOpen c m hX hY aₓ aᵧ f.scalar)
    {N : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T : D ⥤ AnalyticProEtale Y hY}
    (b : Augments N T) (h : CechCovering JY T N)
    (hp : CechCovering JX (T ⋙ post) (pushFamily post N)) (z : D)
    (ht : IsIso ((moduleLEta μ).map ((der (ev (op z))).map
      (mapToSections Iᵧ b h cmpᵧ)))) :
    IsIso ((moduleLEta μ).map ((der (ev (op z))).map
      (mapToSections Iₓ (pushAugment post b) hp cmpₓ))) := by
  let r : T ⟶ (T ⋙ post) ⋙ F₀ := Functor.whiskerLeft T (adj).unit
  have : IsIso (r.app z) := inferInstanceAs (IsIso ((adj).unit.app (T.obj z)))
  exact test_change_at c f L H hw (pushAugment post b) hp b h (familyUnit post F₀ adj N) r
    (fun n => NatTrans.ext (funext fun d => ((adj).unit.naturality ((b.app n).app d)).symm))
    z ⟨T.obj z, ⟨𝟙 _⟩⟩ (siteCochains_unit_iso post F₀ adj N (siteWittBase c f)
      (wittBase_post c f)) ht

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
