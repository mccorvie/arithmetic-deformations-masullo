module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Levels
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Open
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Site
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Restriction_Imports

/-!
# The Kummer tower over a principal open

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Let `f` be an arbitrary element
of `𝒪_C ⊗ E`. The generic fibre of `D(f)` is the open `|f| = 1` of the affine generic fibre. We
identify the base change of the finite levels of the Kummer tower of a very small frame to this open
with the generic fibres of the localized levels `LocalStage`.

* `openFibre`, `openInclusion`: the open `|f| = 1`.
* `localSquare`: the cartesian square of adic spaces at level `n`.
* `localInclusion_image`: the localized level is the open `|f| = 1` of level `n`.
* `localTower`, `localTwist`: the tower of localized levels and its Kummer action.
* `restrictTowerIso`: base change of the Kummer tower is the tower of localized levels. The
  isomorphism is compatible with the projections and the Kummer action.
* `openFibre_empty`, `localLevel_empty`: the case of an empty principal open.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open AOmega.GlobalComparison
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Transport

variable (p : ℕ) {B W : Type} [CommRing B] [CommRing W]

/-- Strong noetherianity of generic fibres is invariant under isomorphisms of integral models. -/
theorem generic_noetherian_equiv (e : B ≃+* W) (h : IsStronglyNoetherian (GenericRing p B)) :
    IsStronglyNoetherian (GenericRing p W) := by
  have h₁ : (genericHom p e.symm.toRingHom).comp (genericHom p e.toRingHom) = Pair.Hom.id _ :=
    (genericHom_comp p _ _).symm.trans ((genericHom_congr p
      (RingHom.ext fun x => e.symm_apply_apply x)).trans (genericHom_id p))
  have h₂ : (genericHom p e.toRingHom).comp (genericHom p e.symm.toRingHom) = Pair.Hom.id _ :=
    (genericHom_comp p _ _).symm.trans ((genericHom_congr p
      (RingHom.ext fun x => e.apply_symm_apply x)).trans (genericHom_id p))
  let E : GenericRing p B ≃+* GenericRing p W :=
    RingEquiv.ofRingHom (genericHom p e.toRingHom).toRingHom (genericHom p e.symm.toRingHom).toRingHom
      (by rw [← Pair.Hom.toRingHom_comp, h₂, Pair.Hom.toRingHom_id])
      (by rw [← Pair.Hom.toRingHom_comp, h₁, Pair.Hom.toRingHom_id])
  exact (isStronglyNoetherian_congr E (genericHom p e.toRingHom).continuous_toRingHom
    (genericHom p e.symm.toRingHom).continuous_toRingHom).mp h

end Transport

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj) (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "S" n:max => Aux(q, c, b, U, n)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "μ" n:max => (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O)
local notation "s₀" => modelTensor c E f
local notation "L" n:max => LocalStage c (VerySmallFrame.d F) (VerySmallFrame.torus F) f n
local notation "Pairₒ" => Chart.localizedPair (chart c E) (coefficient c E s₀)

section Base

/-- Sheafiness of the open `|f| = 1`. -/
theorem openFibre_sheafy : IsSheafyForEveryPresentation (Pairₒ).plus :=
  Chart.localized_sheafy (chart c E) (coefficient c E s₀) (affinePair_sheafy c E)

/-- The generic fibre of the principal open `D(f)`, for an arbitrary `f` in `𝒪_C ⊗ E`. -/
@[expose] def openFibre : AdicSpace.{0} := AdicSpace.ofPair Pairₒ (openFibre_sheafy c f)

/-- The inclusion of the open `|f| = 1` in the affine generic fibre. -/
@[expose] def openInclusion : openFibre c f ⟶ affineGeneric c E := principalAdicMap c E s₀

theorem openInclusion_open : PreAdicSpace.IsOpenImmersion (openInclusion c f).hom :=
  isOpenImmersion_principalAdicMap c E s₀

theorem openInclusion_image : Set.range (openInclusion c f).hom.base =
    affineGenericPoints c E ⁻¹' (principalDomain c E s₀ : Set _) :=
  range_principalAdicMap c E s₀

theorem openInclusion_etale : IsEtaleLocalDescription (openInclusion c f) :=
  have := openInclusion_open c f
  .of_isOpenImmersion _ (affineGeneric_isAnalytic c E)

theorem openFibre_noetherian : (openFibre c f).IsLocallyNoetherianAnalytic :=
  (openInclusion_etale c f).isLocallyNoetherianAnalytic_source
    (affineGeneric_isLocallyNoetherianAnalytic c E)

end Base

section Level

/-- The localized level is the completed localization of the integral model of level `n`. -/
def localEquiv (n : ℕ) : AwayRing q (frameFunction c F f n) ≃+* L n :=
  (awayTransport (p := q) (frameEquiv c F n) (frameEquiv_stageMapS c F f n)).symm

theorem localEquiv_apply (n : ℕ) (x : Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, n)) :
    localEquiv c F f n (toAway q (frameFunction c F f n) (frameEquiv c F n x)) =
      toLocalStage c F.d F.torus f n x :=
  (RingEquiv.symm_apply_eq _).mpr (awayTransport_apply (p := q) (frameEquiv c F n)
    (frameEquiv_stageMapS c F f n) x).symm

theorem levelMap_function (n : ℕ) : levelMap c F n s₀ = frameFunction c F f n := by
  rw [levelMap_apply, frameFunction, ← zeroModelEquiv_stageMapS c E F.d F.torus f]
  refine congrArg (base c b U n) ?_
  change (EnlargedKummer.formalEquiv c F).symm (groundEquiv c F.d F.torus _) = _
  rw [← EnlargedKummer.formalEquiv_eq]
  exact (EnlargedKummer.formalEquiv c F).symm_apply_apply _

/-- The structure map of the period model to level `n` of the original Kummer tower. -/
def stageBase (n : ℕ) : Model →+* Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, n) :=
  (step c F.d F.torus (Nat.zero_le n)).comp (EnlargedKummer.formalEquiv c F).symm.toRingHom

theorem frameEquiv_stageBase (n : ℕ) (x : Model) :
    frameEquiv c F n (stageBase c F n x) = levelMap c F n x :=
  (frameEquiv_base c F n _).trans (levelMap_apply c F n x).symm

theorem stageBase_function (n : ℕ) : stageBase c F n s₀ = stageMapS c F.d F.torus n f :=
  (frameEquiv c F n).injective (by
    rw [frameEquiv_stageBase, levelMap_function, frameEquiv_stageMapS])

/-- The structure map from the completed localization of the period model at `f`. -/
def localBase (n : ℕ) : AwayRing q s₀ →+* L n :=
  awayChange (p := q) (stageBase c F n) (toAway_map_unit (stageBase_function c F f n))

theorem localBase_apply (n : ℕ) (x : Model) :
    localBase c F f n (toAway q s₀ x) = toLocalStage c F.d F.torus f n (stageBase c F n x) :=
  awayChange_apply _ (toAway_map_unit (stageBase_function c F f n)) x

theorem localBase_level (n : ℕ) (x : Model) : localBase c F f n (toAway q s₀ x) =
    localEquiv c F f n (toAway q (frameFunction c F f n) (levelMap c F n x)) := by
  rw [localBase_apply, ← frameEquiv_stageBase, localEquiv_apply]

theorem stage_regular (n : ℕ) : (q : L n) ∈ (L n)⁰ :=
  localStage_regular c F.d F.torus f F.torus_etale n

theorem stage_noetherian (n : ℕ) : IsStronglyNoetherian (GenericRing q (L n)) :=
  generic_noetherian_equiv q (localEquiv c F f n)
    (away_noetherian q (frameFunction c F f n) (frameAux_regular c F n) (level_noetherian c F n))

/-- The complete Tate chart of the localized level. Its ring is `LocalStage[1/p]` and its plus ring
is the integral closure of `LocalStage`. -/
@[expose] def localChart (n : ℕ) : TateChart.{0} :=
  integralChart q (L n) (stage_regular c F f n) (stage_noetherian c F f n)

/-- The projection of the localized level to the open `|f| = 1`. -/
@[expose] def localProjection (n : ℕ) : (localChart c F f n).space ⟶ openFibre c f :=
  AdicSpace.comapOfPair (openFibre_sheafy c f) (localChart c F f n).sheaf
    (squareHom q s₀ (localBase c F f n) (affineModel_regular c E))

/-- The inclusion of the localized level in level `n` of the Kummer tower. -/
@[expose] def localInclusion (n : ℕ) : (localChart c F f n).space ⟶ (levelChart c F n).space :=
  AdicSpace.comapOfPair (levelChart c F n).sheaf (localChart c F f n).sheaf
    (awayHom q (frameFunction c F f n) (localEquiv c F f n))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The generic fibre of the
localized level is the fibre product of level `n` with the open `|f| = 1`. -/
theorem localSquare (n : ℕ) : IsPullback (localProjection c F f n) (localInclusion c F f n)
    (openInclusion c f) (integralLevelModel c F n).π :=
  rational_isPullback q (levelMap c F n) s₀ (localEquiv c F f n) (localBase c F f n)
    (affineModel_regular c E) (frameAux_regular c F n) (levelMap_function c F f n)
    (localBase_level c F f n) (affinePair_sheafy c E) (levelChart c F n).sheaf
    (openFibre_sheafy c f) (localChart c F f n).sheaf

theorem localInclusion_open (n : ℕ) : PreAdicSpace.IsOpenImmersion (localInclusion c F f n).hom :=
  awayHom_open q _ (localEquiv c F f n) (frameAux_regular c F n) (levelChart c F n).sheaf
    (localChart c F f n).sheaf

/-- The localized level is the open `|f| = 1` of level `n`. -/
theorem localInclusion_image (n : ℕ) : Set.range (localInclusion c F f n).hom.base =
    {x | (AdicSpace.ofPairHomeomorph (GenericRing.pair q (S n)) (levelChart c F n).sheaf
      x).val.valuation (algebraMap (S n) (GenericRing q (S n)) (frameFunction c F f n)) = 1} :=
  awayHom_image q _ (localEquiv c F f n) (frameAux_regular c F n) (levelChart c F n).sheaf
    (localChart c F f n).sheaf

end Level

section Tower

/-- The localized level as an étale space over the open `|f| = 1`. -/
@[expose] def localLevel (n : ℕ) : AnalyticEtale (openFibre c f) :=
  AnalyticEtale.mk (localProjection c F f n)
    (etale_baseChange (localSquare c F f n) (openFibre_noetherian c f)
      (integralLevelModel c F n).obj.etale)

/-- A morphism of localized levels given by a map of integral models under the base. -/
def localArrow {n m : ℕ} (u : L n →+* L m)
    (h : ∀ x, u (localBase c F f n x) = localBase c F f m x) :
    localLevel c F f m ⟶ localLevel c F f n :=
  AnalyticEtale.homMk
    (show (AnalyticEtale.toAdic _).obj (localLevel c F f m) ⟶
        (AnalyticEtale.toAdic _).obj (localLevel c F f n) from
      AdicSpace.comapOfPair (localChart c F f n).sheaf (localChart c F f m).sheaf (genericHom q u))
    ((AdicSpace.comapOfPair_comp (openFibre_sheafy c f) (localChart c F f n).sheaf
      (localChart c F f m).sheaf _ _).symm.trans
        (congrArg (AdicSpace.comapOfPair (openFibre_sheafy c f) (localChart c F f m).sheaf)
          (squareHom_change q s₀ _ (affineModel_regular c E) _ u h)))

/-- On adic spaces a morphism of localized levels is given by the map of Huber pairs on generic
fibres. -/
theorem localArrow_map {n m : ℕ} (u : L n →+* L m)
    (h : ∀ x, u (localBase c F f n x) = localBase c F f m x) :
    (AnalyticEtale.toAdic _).map (localArrow c F f u h) =
      AdicSpace.comapOfPair (localChart c F f n).sheaf (localChart c F f m).sheaf
        (genericHom q u) := by rfl

theorem localArrow_id {n : ℕ} (u : L n →+* L n)
    (h : ∀ x, u (localBase c F f n x) = localBase c F f n x) (hu : u = RingHom.id _) :
    localArrow c F f u h = 𝟙 _ := by
  apply (AnalyticEtale.toAdic _).map_injective
  subst hu
  rw [localArrow_map, genericHom_id, CategoryTheory.Functor.map_id]
  exact AdicSpace.comapOfPair_id _ _

theorem localArrow_comp {n m k : ℕ} (u : L n →+* L m) (v : L m →+* L k) (w : L n →+* L k)
    (hu : ∀ x, u (localBase c F f n x) = localBase c F f m x)
    (hv : ∀ x, v (localBase c F f m x) = localBase c F f k x)
    (hw : ∀ x, w (localBase c F f n x) = localBase c F f k x) (e : w = v.comp u) :
    localArrow c F f w hw = localArrow c F f v hv ≫ localArrow c F f u hu := by
  apply (AnalyticEtale.toAdic _).map_injective
  subst e
  rw [Functor.map_comp, localArrow_map, localArrow_map, localArrow_map, genericHom_comp]
  exact AdicSpace.comapOfPair_comp _ (localChart c F f m).sheaf _ _ _

theorem localStep_base {m n : ℕ} (h : m ≤ n) (x : AwayRing q s₀) :
    localStep c F.d F.torus f h (localBase c F f m x) = localBase c F f n x := by
  have := affineModel_complete c E
  refine DFunLike.congr_fun (away_ext (p := q) (f := s₀)
    (u := (localStep c F.d F.torus f h).comp (localBase c F f m)) (v := localBase c F f n)
    fun y => ?_) x
  rw [RingHom.comp_apply, localBase_apply, localBase_apply, localStep_apply]
  exact congrArg (toLocalStage c F.d F.torus f n)
    (DFunLike.congr_fun (step_comp c F.d F.torus (Nat.zero_le m) h) _)

theorem localAction_base (n : ℕ) (t : μ n) (x : AwayRing q s₀) :
    localStageAction c F.d F.torus f n t (localBase c F f n x) = localBase c F f n x := by
  refine DFunLike.congr_fun (away_ext (p := q) (f := s₀)
    (u := (localStageAction c F.d F.torus f n t).toAlgHom.toRingHom.comp (localBase c F f n))
    (v := localBase c F f n) fun y => ?_) x
  change localStageAction c F.d F.torus f n t (localBase c F f n (toAway q s₀ y)) = _
  rw [localBase_apply, localStageAction_apply]
  refine congrArg (toLocalStage c F.d F.torus f n) ((frameEquiv c F n).injective ?_)
  rw [frameEquiv_action, frameEquiv_stageBase]
  exact DFunLike.congr_fun (levelMap_twist c F n t) y

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The tower of the generic fibres
of the localized levels `LocalStage`, over the generic fibre of the principal open `D(f)`. -/
@[expose] def localTower : ℕᵒᵖ ⥤ AnalyticEtale (openFibre c f) where
  obj n := localLevel c F f n.unop
  map a := localArrow c F f (localStep c F.d F.torus f (leOfHom a.unop))
    (localStep_base c F f (leOfHom a.unop))
  map_id n := localArrow_id c F f _ _ (localStep_id c F.d F.torus f n.unop)
  map_comp a a' := localArrow_comp c F f _ _ _ _ _ _
    (localStep_comp c F.d F.torus f (leOfHom a'.unop) (leOfHom a.unop)).symm

/-- The Kummer action on the localized level, given by the action on `LocalStage`. -/
@[expose] def localTwist (n : ℕ) (t : μ n) :
    (localTower c F f).obj (op n) ⟶ (localTower c F f).obj (op n) :=
  localArrow c F f (localStageAction c F.d F.torus f n t).toAlgHom.toRingHom
    (localAction_base c F f n t)

theorem localTwist_one (n : ℕ) : localTwist c F f n 1 = 𝟙 _ :=
  localArrow_id c F f _ _ (RingHom.ext fun x => by
    change localStageAction c F.d F.torus f n 1 x = x
    rw [map_one, AlgEquiv.one_apply])

theorem localTwist_mul (n : ℕ) (t u : μ n) :
    localTwist c F f n (t * u) = localTwist c F f n t ≫ localTwist c F f n u :=
  localArrow_comp c F f _ _ _ _ _ _ (RingHom.ext fun x => by
    change localStageAction c F.d F.torus f n (t * u) x =
      localStageAction c F.d F.torus f n t (localStageAction c F.d F.torus f n u x)
    rw [map_mul, AlgEquiv.mul_apply])

/-- A compatible sequence of roots of unity acts on the tower of localized levels. -/
theorem localTwist_step (t : gamma q F.d O) {m n : ℕ} (h : m ≤ n) :
    (localTower c F f).map (homOfLE h).op ≫ localTwist c F f m (t.val m) =
      localTwist c F f n (t.val n) ≫ (localTower c F f).map (homOfLE h).op := by
  let w := (localStageAction c F.d F.torus f n (t.val n)).toAlgHom.toRingHom.comp
    (localStep c F.d F.torus f h)
  have hw (x) : w (localBase c F f m x) = localBase c F f n x :=
    (congrArg (localStageAction c F.d F.torus f n (t.val n)) (localStep_base c F f h x)).trans
      (localAction_base c F f n (t.val n) x)
  exact (localArrow_comp c F f (localStageAction c F.d F.torus f m (t.val m)).toAlgHom.toRingHom
    (localStep c F.d F.torus f h) w (localAction_base c F f m (t.val m))
    (localStep_base c F f h) hw (RingHom.ext fun x => localStageAction_step c F.d F.torus f t h
      x)).symm.trans
      (localArrow_comp c F f _ _ w (localStep_base c F f h)
        (localAction_base c F f n (t.val n)) hw rfl)

end Tower

section Compare

local notation "Xₐ" => affineGeneric c E
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hV" => openFibre_noetherian c f
local notation "K" n:max => Kn(q, c, b, U, n)

private theorem inclusion_natural {m n : ℕ} (u : L m →+* L n)
    (h : ∀ x, u (localBase c F f m x) = localBase c F f n x) (r : K m →+* K n)
    (hr : r.comp (frameMap c F m) = frameMap c F n) (a : S m →+* S n)
    (ha : (integralLevelModel c F m).pairMap (integralLevelModel c F n) r hr = genericHom q a)
    (e : ∀ x, u (localEquiv c F f m (toAway q _ x)) = localEquiv c F f n (toAway q _ (a x))) :
    (AnalyticEtale.toAdic _).map (localArrow c F f u h) ≫ localInclusion c F f m =
      localInclusion c F f n ≫ (AnalyticEtale.toAdic _).map
        ((integralLevelModel c F m).arrow (integralLevelModel c F n) r hr) := by
  have hc : (genericHom q u).comp (awayHom q (frameFunction c F f m) (localEquiv c F f m)) =
      (awayHom q (frameFunction c F f n) (localEquiv c F f n)).comp (genericHom q a) :=
    genericPair_ext q fun x => by
      rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, RingHom.comp_apply, RingHom.comp_apply,
        awayHom_apply, genericHom_apply, genericHom_apply, awayHom_apply, e]
  have h₁ := AdicSpace.comapOfPair_comp (levelChart c F m).sheaf (localChart c F f m).sheaf
    (localChart c F f n).sheaf (awayHom q (frameFunction c F f m) (localEquiv c F f m))
    (genericHom q u)
  have h₂ := AdicSpace.comapOfPair_comp (levelChart c F m).sheaf (levelChart c F n).sheaf
    (localChart c F f n).sheaf (genericHom q a)
    (awayHom q (frameFunction c F f n) (localEquiv c F f n))
  have h₃ : (AnalyticEtale.toAdic _).map
      ((integralLevelModel c F m).arrow (integralLevelModel c F n) r hr) =
      AdicSpace.comapOfPair (levelChart c F m).sheaf (levelChart c F n).sheaf (genericHom q a) :=
    ((integralLevelModel c F m).arrow_map (integralLevelModel c F n) r hr).trans
      (congrArg (AdicSpace.comapOfPair (levelChart c F m).sheaf (levelChart c F n).sheaf) ha)
  exact (h₁.symm.trans ((congrArg (AdicSpace.comapOfPair (levelChart c F m).sheaf
    (localChart c F f n).sheaf) hc).trans h₂)).trans (congrArg (localInclusion c F f n ≫ ·) h₃.symm)

/-- The inclusion of the localized level in the finite étale level of the tower of the frame. -/
@[expose] def towerInclusion (n : ℕ) : (AnalyticEtale.toAdic _).obj (localLevel c F f n) ⟶
    (AnalyticEtale.toAdic _).obj ((frameTower c F).obj (op n)) :=
  localInclusion c F f n ≫ (AnalyticEtale.toAdic _).map (frameModelIso c F n).inv

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The localized level is the fibre
product of level `n` of the tower of the frame with the open `|f| = 1`. -/
theorem towerSquare (n : ℕ) : IsPullback (localLevel c F f n).π (towerInclusion c F f n)
    (openInclusion c f) ((frameTower c F).obj (op n)).π :=
  (localSquare c F f n).of_iso (Iso.refl _) (Iso.refl _)
    ((AnalyticEtale.toAdic _).mapIso (frameModelIso c F n).symm) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (AnalyticEtale.w (frameModelIso c F n).inv).symm)

theorem localOver_etale (n : ℕ) :
    IsEtaleLocalDescription ((localLevel c F f n).π ≫ openInclusion c f) :=
  have := openInclusion_open c f
  (localLevel c F f n).etale.comp_isOpenImmersion _ (affineGeneric_isAnalytic c E)

/-- The localized level as an étale space over the affine generic fibre. -/
@[expose] def localOver (n : ℕ) : AnalyticEtale (affineGeneric c E) :=
  AnalyticEtale.mk ((localLevel c F f n).π ≫ openInclusion c f) (localOver_etale c F f n)

/-- The open `|f| = 1` as an étale space over the affine generic fibre. -/
@[expose] def openObject : AnalyticEtale (affineGeneric c E) :=
  AnalyticEtale.mk (openInclusion c f) (openInclusion_etale c f)

/-- The projection of the localized level to the open `|f| = 1`, over the affine generic fibre. -/
@[expose] def overProjection (n : ℕ) : localOver c F f n ⟶ openObject c f :=
  AnalyticEtale.homMk (localLevel c F f n).π rfl

/-- The inclusion of the localized level in level `n`, over the affine generic fibre. -/
@[expose] def overInclusion (n : ℕ) : localOver c F f n ⟶ (frameTower c F).obj (op n) :=
  AnalyticEtale.homMk (towerInclusion c F f n) (towerSquare c F f n).w.symm

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. On the small étale site of the affine generic fibre
the localized level is the product of level `n` with the open `|f| = 1`. -/
theorem towerSquare_over (n : ℕ) :
    IsPullback (overProjection c F f n) (overInclusion c F f n)
      ((AnalyticEtale.baseIsTerminal hX).from (openObject c f))
      ((AnalyticEtale.baseIsTerminal hX).from ((frameTower c F).obj (op n))) :=
  AnalyticEtale.isPullback_over (openInclusion c f) hX (towerSquare c F f n)
    (openInclusion_etale c f) (localOver_etale c F f n)

private theorem towerInclusion_natural {m n : ℕ} (u : L m →+* L n)
    (h : ∀ x, u (localBase c F f m x) = localBase c F f n x) (r : K m →+* K n)
    (hr : r.comp (frameMap c F m) = frameMap c F n) (a : S m →+* S n)
    (ha : (integralLevelModel c F m).pairMap (integralLevelModel c F n) r hr = genericHom q a)
    (e : ∀ x, u (localEquiv c F f m (toAway q _ x)) = localEquiv c F f n (toAway q _ (a x))) :
    (AnalyticEtale.toAdic _).map (localArrow c F f u h) ≫ towerInclusion c F f m =
      towerInclusion c F f n ≫ (AnalyticEtale.toAdic _).map
        ((frameModel c F m).arrow (frameModel c F n) r hr) := by
  have h₁ := (frameModel c F m).compareIso_arrow (integralLevelModel c F m) (frameModel c F n)
    (integralLevelModel c F n) r hr
  have h₂ : (integralLevelModel c F m).arrow (integralLevelModel c F n) r hr ≫
      (frameModelIso c F m).inv = (frameModelIso c F n).inv ≫
        (frameModel c F m).arrow (frameModel c F n) r hr :=
    (Iso.comp_inv_eq _).mpr ((Category.assoc _ _ _).trans
      ((congrArg ((frameModelIso c F n).inv ≫ ·) h₁).trans
        (Iso.inv_hom_id_assoc (frameModelIso c F n) _))).symm
  have h₃ := inclusion_natural c F f u h r hr a ha e
  have h₄ := congrArg (AnalyticEtale.toAdic _).map h₂
  rw [Functor.map_comp, Functor.map_comp] at h₄
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (AnalyticEtale.toAdic _).map
    (frameModelIso c F m).inv) h₃).trans ((Category.assoc _ _ _).trans
      ((congrArg (localInclusion c F f n ≫ ·) h₄).trans (Category.assoc _ _ _).symm)))

/-- The inclusions of the localized levels commute with the transition maps. -/
theorem towerInclusion_step {m n : ℕ} (h : m ≤ n) :
    (AnalyticEtale.toAdic _).map ((localTower c F f).map (homOfLE h).op) ≫ towerInclusion c F f m =
      towerInclusion c F f n ≫ (AnalyticEtale.toAdic _).map ((frameTower c F).map (homOfLE h).op) :=
  towerInclusion_natural c F f _ (localStep_base c F f h) _ (frameMap_transition c F h)
    (advance c b U h) (integralLevelModel_transition c F h) (fun x => by
      obtain ⟨y, rfl⟩ := (frameEquiv c F m).surjective x
      rw [localEquiv_apply, localStep_apply, ← frameEquiv_step, localEquiv_apply])

/-- The inclusions of the localized levels are equivariant for the Kummer action. -/
theorem towerInclusion_twist (n : ℕ) (t : μ n) :
    (AnalyticEtale.toAdic _).map (localTwist c F f n t) ≫ towerInclusion c F f n =
      towerInclusion c F f n ≫ (AnalyticEtale.toAdic _).map (frameTwist c F n t) :=
  towerInclusion_natural c F f _ (localAction_base c F f n t) _ (twistK_frameMap c F n t)
    (finiteTwist c b U n t).toAlgHom.toRingHom (integralLevelModel_twist c F n t) (fun x => by
      obtain ⟨y, rfl⟩ := (frameEquiv c F n).surjective x
      change localStageAction c F.d F.torus f n t _ =
        localEquiv c F f n (toAway q _ (finiteTwist c b U n t (frameEquiv c F n y)))
      rw [localEquiv_apply, localStageAction_apply, ← frameEquiv_action, localEquiv_apply])

/-- Restriction of étale spaces over the affine generic fibre to the open `|f| = 1`. -/
@[expose] def restriction : AnalyticEtale (affineGeneric c E) ⥤ AnalyticEtale (openFibre c f) :=
  AnalyticEtale.baseChange (openInclusion c f) hV

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The restriction of the Kummer
tower of the frame to the generic fibre of `D(f)` is the tower of the localized levels. -/
def restrictTowerIso : frameTower c F ⋙ restriction c f ≅ localTower c F f :=
  NatIso.ofComponents
    (fun n => AnalyticEtale.changeIso (openInclusion c f) hV (towerSquare c F f n.unop))
    (fun {n m} a => AnalyticEtale.changeIso_natural (openInclusion c f) hV
      (towerSquare c F f n.unop) (towerSquare c F f m.unop) ((frameTower c F).map a)
      ((localTower c F f).map a) (towerInclusion_step c F f (leOfHom a.unop)))

/-- The comparison commutes with the projections to the levels of the original tower. -/
theorem restrictTowerIso_proj (n : ℕ) :
    (AnalyticEtale.toAdic _).map ((restrictTowerIso c F f).hom.app (op n)) ≫
        towerInclusion c F f n =
      AnalyticEtale.proj (openInclusion c f) hV ((frameTower c F).obj (op n)) :=
  AnalyticEtale.changeIso_proj (openInclusion c f) hV (towerSquare c F f n)

/-- The comparison commutes with the projections to the open `|f| = 1`. -/
theorem restrictTowerIso_base (n : ℕ) :
    (AnalyticEtale.toAdic _).map ((restrictTowerIso c F f).hom.app (op n)) ≫
        localProjection c F f n =
      ((restriction c f).obj ((frameTower c F).obj (op n))).π :=
  AnalyticEtale.w ((restrictTowerIso c F f).hom.app (op n))

/-- The comparison is equivariant for the Kummer action. -/
theorem restrictTowerIso_twist (n : ℕ) (t : μ n) :
    (restriction c f).map (frameTwist c F n t) ≫ (restrictTowerIso c F f).hom.app (op n) =
      (restrictTowerIso c F f).hom.app (op n) ≫ localTwist c F f n t :=
  AnalyticEtale.changeIso_natural (openInclusion c f) hV (towerSquare c F f n)
    (towerSquare c F f n) (frameTwist c F n t) (localTwist c F f n t)
    (towerInclusion_twist c F f n t)

end Compare

section Empty

private theorem empty_points {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] (P : Pair A) (hP : IsSheafyForEveryPresentation P.plus) (h : Subsingleton A) :
    IsEmpty (AdicSpace.ofPair P hP).obj :=
  ⟨fun x => (inferInstance : IsEmpty (Spv A)).false (AdicSpace.ofPairHomeomorph P hP x).val⟩

private theorem generic_subsingleton (B : Type) [CommRing B] (h : Subsingleton B) :
    Subsingleton (GenericRing q B) :=
  (algebraMap B (GenericRing q B)).codomain_trivial

/-- If `f` is nilpotent modulo `p` the generic fibre of `D(f)` is empty. -/
theorem openFibre_empty (N : ℕ) (h : (q : O ⊗[ℤ] E.obj) ∣ f ^ N) : IsEmpty (openFibre c f).obj := by
  have h₁ : Subsingleton (AwayRing q s₀) := away_subsingleton N (by
    simpa only [map_natCast, map_pow] using map_dvd (modelTensor c E) h)
  have h₂ := generic_subsingleton (p := p) _ h₁
  exact empty_points _ (openFibre_sheafy c f)
    (awayRationalRingEquiv q s₀ (affineModel_regular c E)).symm.toEquiv.subsingleton

/-- If `f` is nilpotent modulo `p` all localized levels are empty. -/
theorem localLevel_empty (N : ℕ) (h : (q : O ⊗[ℤ] E.obj) ∣ f ^ N) (n : ℕ) :
    IsEmpty ((AnalyticEtale.toAdic _).obj (localLevel c F f n)).obj :=
  empty_points _ (localChart c F f n).sheaf
    (generic_subsingleton (p := p) _ ((local_empty c F.d F.torus f N h).1 n))

/-- If `f` is nilpotent modulo `p` all localized levels are initial objects of the étale site. -/
theorem localLevel_initial (N : ℕ) (h : (q : O ⊗[ℤ] E.obj) ∣ f ^ N) (n : ℕ) :
    Nonempty (Limits.IsInitial (localLevel c F f n)) :=
  AnalyticEtale.emptyIsInitial (openFibre_noetherian c f) _ (localLevel_empty c F f N h n)

/-- The empty principal open, given by `f = 0`. -/
theorem openFibre_zero : IsEmpty (openFibre c (0 : O ⊗[ℤ] E.obj)).obj :=
  openFibre_empty c 0 1 (by rw [pow_one]; exact dvd_zero _)

end Empty

end Masullo.Foundations.PrismaticSite.LocalizedTower
