module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Restriction
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Powers
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Imports

/-!
# The pro-object of a frame over a principal open

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.5 and Proposition 9.14. Let `F` be a very
small frame of `E` and let `f` be an arbitrary element of `𝒪_C ⊗ E`. The pro-étale object `frameObject`
is the formal limit of the Kummer tower. We compute its restriction to the generic fibre of the
principal open `D(f)`. It is the pro-object of the tower of generic fibres of the localized levels
`LocalStage`.

* `towerMap`, `mappedTowerIso`: maps of towers and functors on formal limits, with their projections.
* `localObject`: the pro-étale object of the localized tower.
* `restrictObjectIso`: the comparison with the restriction of `frameObject`.
* `restrictObjectIso_stage`, `restrictObjectIso_twist`: compatibility with the projections to the
  finite levels and with the action of the limit of the Kummer groups.
* `localCover_mem`: the localized tower covers the generic fibre of `D(f)`.

The statement is about the pro-objects. It contains no assertion on the acyclicity of their sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open AOmega AOmega.GlobalComparison
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Towers

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]

/-- The map of formal limits given by a map of towers. -/
def towerMap {V V' : ℕᵒᵖ ⥤ C} (a : V ⟶ V') : Pro.ofDiagram V ⟶ Pro.ofDiagram V' :=
  (sequenceStages V').lim.map (Cone.mk _ (sequenceStages V).π) (Functor.whiskerRight a (constPro C))

theorem towerMap_represents {V V' : ℕᵒᵖ ⥤ C} (a : V ⟶ V') :
    (sequenceStages V).Represents (sequenceStages V') (towerMap a) a := fun i =>
  (sequenceStages V').lim.map_π (Cone.mk _ (sequenceStages V).π)
    (Functor.whiskerRight a (constPro C)) i

variable (H : C ⥤ B) {V V' : ℕᵒᵖ ⥤ C} {W W' : ℕᵒᵖ ⥤ B} (e : V ⋙ H ≅ W) (e' : V' ⋙ H ≅ W')

/-- A functor applied to a formal limit is computed on the levels. -/
def mappedTowerIso : (Pro.map H).obj (Pro.ofDiagram V) ≅ Pro.ofDiagram W :=
  IsLimit.conePointsIsoOfNatIso (mappedStages H (sequenceStages V)).lim (sequenceStages W).lim
    (Functor.isoWhiskerRight e (constPro B))

theorem mappedTowerIso_represents :
    (mappedStages H (sequenceStages V)).Represents (sequenceStages W) (mappedTowerIso H e).hom
      e.hom := fun i =>
  IsLimit.conePointsIsoOfNatIso_hom_comp (mappedStages H (sequenceStages V)).lim
    (sequenceStages W).lim (Functor.isoWhiskerRight e (constPro B)) i

/-- The comparison is natural for maps of towers. -/
theorem mappedTowerIso_natural (a : V ⟶ V') (a' : W ⟶ W')
    (h : Functor.whiskerRight a H ≫ e'.hom = e.hom ≫ a') :
    (Pro.map H).map (towerMap a) ≫ (mappedTowerIso H e').hom =
      (mappedTowerIso H e).hom ≫ towerMap a' := by
  apply (sequenceStages W').lim.hom_ext
  intro i
  have h₁ := mappedTowerIso_represents H e' i
  have h₂ := mappedRepresents H (towerMap_represents a) i
  have h₃ := mappedTowerIso_represents H e i
  have h₄ := towerMap_represents a' i
  have h₅ := congrArg (constPro B).map (NatTrans.congr_app h i)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) h₄).symm.trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _) h₃).symm.trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((constPro B).map_comp _ _).symm.trans
    (h₅.trans ((constPro B).map_comp _ _)))

end Towers

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj) (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hV" => openFibre_noetherian c f
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Dᵥ" => ProEtale.analyticData (openFibre c f) hV

section Object

/-- The transition maps of the localized tower are finite étale and surjective. -/
theorem localTower_step (n : ℕ) :
    (Dᵥ).transition ((localTower c F f).map (homOfLE n.le_succ).op) := by
  have := analyticTransitionChange (openFibre c f) hV
  have h := transition_change (openInclusion c f) hX hV (frameStep c F n)
  exact ((Dᵥ).transition.arrow_mk_iso_iff (Arrow.isoMk ((restrictTowerIso c F f).app _)
    ((restrictTowerIso c F f).app _)
      ((restrictTowerIso c F f).hom.naturality (homOfLE n.le_succ).op).symm)).mp h

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The pro-étale object over the
generic fibre of `D(f)` given by the tower of the localized levels `LocalStage`. -/
@[expose] def localObject : AnalyticProEtale (openFibre c f) (openFibre_noetherian c f) :=
  ofTower Dᵥ (localTower c F f) (sequence_transitions Dᵥ _ (localTower_step c F f))

/-- Restriction of pro-étale objects to the generic fibre of `D(f)`. -/
@[expose] def proRestriction : AnalyticProEtale (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E) ⥤
      AnalyticProEtale (openFibre c f) (openFibre_noetherian c f) :=
  proChange (openInclusion c f) hX hV

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The restriction of the pro-object
of a very small frame to the generic fibre of `D(f)` is the pro-object of the localized tower. -/
def restrictObjectIso : (proRestriction c f).obj (frameObject c F) ≅ localObject c F f :=
  ObjectProperty.isoMk _ (mappedTowerIso (restriction c f) (restrictTowerIso c F f))

/-- The comparison commutes with the projections to all finite levels. -/
theorem restrictObjectIso_stage :
    (mappedStages (restriction c f) (sequenceStages (frameTower c F))).Represents
      (sequenceStages (localTower c F f)) (restrictObjectIso c F f).hom.hom
        (restrictTowerIso c F f).hom :=
  mappedTowerIso_represents (restriction c f) (restrictTowerIso c F f)

/-- The limit of the Kummer groups acts on the tower of the frame. -/
def frameTowerTwist (t : gamma q F.d O) : frameTower c F ⟶ frameTower c F where
  app n := frameTwist c F n.unop (t.val n.unop)
  naturality _ _ a := frameTwist_step c F t (leOfHom a.unop)

/-- The limit of the Kummer groups acts on the localized tower. -/
def localTowerTwist (t : gamma q F.d O) : localTower c F f ⟶ localTower c F f where
  app n := localTwist c F f n.unop (t.val n.unop)
  naturality _ _ a := localTwist_step c F f t (leOfHom a.unop)

/-- The action of the limit of the Kummer groups on the pro-object of the frame. -/
def frameObjectTwist (t : gamma q F.d O) : frameObject c F ⟶ frameObject c F :=
  ObjectProperty.homMk (towerMap (frameTowerTwist c F t))

/-- The action of the limit of the Kummer groups on the localized pro-object. -/
def localObjectTwist (t : gamma q F.d O) : localObject c F f ⟶ localObject c F f :=
  ObjectProperty.homMk (towerMap (localTowerTwist c F f t))

/-- The comparison is equivariant for the action of the limit of the Kummer groups. -/
theorem restrictObjectIso_twist (t : gamma q F.d O) :
    (proRestriction c f).map (frameObjectTwist c F t) ≫ (restrictObjectIso c F f).hom =
      (restrictObjectIso c F f).hom ≫ localObjectTwist c F f t := by
  apply InducedCategory.hom_ext
  exact mappedTowerIso_natural (restriction c f) (restrictTowerIso c F f) (restrictTowerIso c F f)
    (frameTowerTwist c F t) (localTowerTwist c F f t)
    (NatTrans.ext (funext fun n => restrictTowerIso_twist c F f n.unop (t.val n.unop)))

/-- The projection of level zero of the localized tower to the generic fibre of `D(f)`. -/
@[expose] def localBaseMap : (localTower c F f).obj (op 0) ⟶ AnalyticEtale.base hV :=
  (AnalyticEtale.baseIsTerminal hV).from _

/-- The projection of the localized pro-object to the generic fibre of `D(f)`. -/
@[expose] def localCover : localObject c F f ⟶ (ν_X (openFibre c f) hV).obj (AnalyticEtale.base hV) :=
  sequenceProjection Dᵥ (localTower c F f) (localTower_step c F f) ≫ (ν Dᵥ).map (localBaseMap c F f)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The localized tower covers the generic fibre of `D(f)`
in the analytic pro-étale topology. This includes the empty principal open. -/
theorem localCover_mem : Sieve.generate (Presieve.singleton (localCover c F f)) ∈
    ProEtale.analyticTopology (openFibre c f) hV
      ((ν_X (openFibre c f) hV).obj (AnalyticEtale.base hV)) := by
  have := AnalyticEtale.finiteLimits hV
  refine sequence_cover_base Dᵥ (localTower c F f) (localTower_step c F f) (localBaseMap c F f)
    (AnalyticEtale.etale_map hV _) ((Data.covering_iff _ _).mpr fun x => ?_)
  have hw : (AnalyticEtale.toAdic _).map (localBaseMap c F f) = (localLevel c F f 0).π :=
    (Category.comp_id _).symm.trans (AnalyticEtale.w (localBaseMap c F f))
  obtain ⟨y, hy⟩ := (frameModel c F 0).π_surj (frameMap_faithfullyFlat c F 0)
    ((openInclusion c f).hom.base x)
  obtain ⟨z, hz, -⟩ := exists_pullback_point (towerSquare c F f 0) hV
    ((frameTower c F).obj (op 0)).etale x y hy.symm
  refine ⟨z, ?_⟩
  change ((AnalyticEtale.toAdic _).map (localBaseMap c F f)).hom.base z = x
  rw [hw]
  exact hz

/-- The action of `localTowerTwist` at level `n` is `localTwist`. -/
theorem localTowerTwist_app (t : gamma q F.d O) (n : ℕ) :
    (localTowerTwist c F f t).app (op n) = localTwist c F f n (t.val n) := by rfl

/-- The underlying morphism of `localObjectTwist` is `towerMap (localTowerTwist c F f t)`. -/
theorem localObjectTwist_hom (t : gamma q F.d O) :
    (localObjectTwist c F f t).hom = towerMap (localTowerTwist c F f t) := by rfl

end Object

end Masullo.Foundations.PrismaticSite.LocalizedTower
