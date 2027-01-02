module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenNerve_Unit
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittPost

/-!
# Testing the comparison after postcomposition with an open immersion

Paper: Complete I.3.5.3.1, pp. 102–103. The mate on integral sections is invertible before completion. Its Witt vector map with the prescribed scalars gives the change of cochains on an entire cover.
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

open scoped Simplicial

local notation "post" => analyticProPost (m) hX hY
local notation "adj" => analyticProPostAdj (m) hX hY

variable [PreAdicSpace.IsOpenImmersion (affineGenericMap c f).hom]

theorem wittBase_post (Z : AnalyticProEtale Y hY) :
    IsIso ((siteWittBase c f).app (op ((post).obj Z)) ≫
      (siteAinfModules c E').map ((adj).unit.app Z).op) := by
  let h : (Pₓ).obj (op ((post).obj Z)) ⟶ (Pᵧ).obj (op Z) :=
    (wittRestriction c f).app (op ((post).obj Z)) ≫ (Pᵧ).map ((adj).unit.app Z).op
  have ht : IsIso h := wittPost_iso m hX hY Z q
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (Equiv.ulift.symm.bijective.comp
    ((ConcreteCategory.bijective_of_isIso h).comp Equiv.ulift.bijective))

theorem test_post
    (hw : WittOnOpen c m hX hY aₓ aᵧ (affineGenericScalars_natural c f))
    {N : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T : D ⥤ AnalyticProEtale Y hY}
    (b : Augments N T) (h : CechCovering JY T N)
    (hp : CechCovering JX (T ⋙ post) (pushFamily post N)) (z : D)
    (ht : IsIso ((moduleLEta μ).map ((der (ev (op z))).map
      (mapToSections Iᵧ b h cmpᵧ)))) :
    IsIso ((moduleLEta μ).map ((der (ev (op z))).map
      (mapToSections Iₓ (pushAugment post b) hp cmpₓ))) := by
  let r : T ⟶ (T ⋙ post) ⋙ F₀ := Functor.whiskerLeft T (adj).unit
  have : IsIso (r.app z) := inferInstanceAs (IsIso ((adj).unit.app (T.obj z)))
  exact test_change_at c f hw (pushAugment post b) hp b h (familyUnit post F₀ adj N) r
    (fun n => NatTrans.ext (funext fun d => ((adj).unit.naturality ((b.app n).app d)).symm))
    z ⟨T.obj z, ⟨𝟙 _⟩⟩ (siteCochains_unit_iso post F₀ adj N (siteWittBase c f)
      (wittBase_post c f)) ht

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
