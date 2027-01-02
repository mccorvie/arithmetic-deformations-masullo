module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenDetection_Change

/-!
# A single open change in a family of covers

Paper: Complete I.3.5.3.1, pp. 102–103. If the change of the cochains is invertible and the base of the cover is recovered by restriction, the module test on the open implies the corresponding test on the ambient family.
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


open OpenRows
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t

theorem test_change_at [PreAdicSpace.IsOpenImmersion (m).hom]
    (hw : WittOnOpen c m hX hY aₓ aᵧ (affineGenericScalars_natural c f))
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T' : D ⥤ AnalyticProEtale Y hY}
    (b : Augments P T) (h : CechCovering JX T P)
    (b' : Augments P' T') (h' : CechCovering JY T' P')
    (u : P' ⟶ pushFamily F₀ P) (r : T' ⟶ T ⋙ F₀)
    (e : ∀ n, u.app n ≫ (pushAugment F₀ b).app n = b'.app n ≫ r)
    (z : D) [IsIso (r.app z)]
    (hz : ∃ W₀, Nonempty (T.obj z ⟶ (analyticProPost m hX hY).obj W₀))
    (hu : IsIso (Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
      Q.map (along (siteAinfModules c E') u)))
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
  exact test_change c f hw v _ _ b h b' h' u r e (𝟙 _) (𝟙 _) s hk (fun _ => hz)
    hu' (fun _ => ht) (Discrete.mk ())

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
