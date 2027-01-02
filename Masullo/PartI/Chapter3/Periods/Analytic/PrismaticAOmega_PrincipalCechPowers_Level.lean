module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Stage
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Frame
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Level

/-!
# Functions on the finite levels of the localized Čech powers

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5, Lemma 5.5 and Proposition 9.14. Let `f` be an
arbitrary element of `𝒪_C ⊗ E`. The finite level `n` of the Čech power with `k + 1` factors of the
localized tower is the generic fibre of the finite product of copies of `LocalStage`, indexed by the
tuples of `k` elements of the Kummer group of level `n`. Its integral functions are the elements of
this product.

* `localPi`: the completed localization of the integral model of the power of the frame.
* `tupleChart`, `tupleSquare`: its generic fibre is the restriction to the open `|f| = 1`.
* `tupleObject`, `tupleLeg`, `tupleLeg_power`: it is a power of the localized level.
* `levelPoint`, `levelPoint_bijective`: integral functions on the finite level of the Čech power are
  arbitrary families of functions on the localized level, given by evaluation at the tuples.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Ideal PiTensorProduct
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open KummerTorus EtaleKummerTower EnlargedKummer LocalizedTower AOmega.GlobalComparison
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj) (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj) (k n : ℕ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "S" n:max => Aux(q, c, b, U, n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "μ" n:max => (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O)
local notation "J" k:max n:max => (Fin k → (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O))
local notation "L" n:max => LocalStage c (VerySmallFrame.d F) (VerySmallFrame.torus F) f n
local notation "s₀" => modelTensor c E f
local notation "Xₐ" => affineGeneric c E
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Γₓ" => analyticPlus (affineGeneric c E)

local instance levelPower (n : ℕ) : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance levelLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Rings

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The completed localization at
`f` of the integral model of the power is the product of the localized levels. -/
def localPi : AwayRing q (fun _ : J k n => frameFunction c F f n) ≃+* (J k n → L n) :=
  (awayPi q (J k n) (frameFunction c F f n)).trans (RingEquiv.piCongrRight fun _ => localEquiv c F f n)

theorem localPi_of (x : J k n → S n) (h : J k n) :
    localPi c F f k n (toAway q _ x) h = localEquiv c F f n (toAway q _ (x h)) :=
  congrArg (localEquiv c F f n) (awayPi_of q (J k n) _ x h)

/-- The structure map of the product over the open `|f| = 1`. -/
@[expose] def tupleBase : AwayRing q s₀ →+* (J k n → L n) :=
  (Pi.constRingHom (J k n) (L n)).comp (localBase c F f n)

theorem tupleBase_apply (x : AwayRing q s₀) (h : J k n) :
    tupleBase c F f k n x h = localBase c F f n x := rfl

theorem tuple_complete : IsAdicComplete (span {(q : J k n → L n)}) (J k n → L n) :=
  pi_complete q (J k n)

theorem tuple_regular : (q : J k n → L n) ∈ (J k n → L n)⁰ :=
  pi_regular q (J k n) (stage_regular c F f n)

theorem tuple_noetherian : IsStronglyNoetherian (GenericRing q (J k n → L n)) :=
  generic_noetherian_equiv q (localPi c F f k n)
    (away_noetherian q _ (auxPower_regular c F k n) (auxPower_noetherian c F k n))

theorem tuple_closed : IsIntegrallyClosedIn (J k n → L n) (GenericRing q (J k n → L n)) :=
  have := localStage_closed c F.d F.torus f F.torus_etale n
  pi_closed q (J k n) (stage_regular c F f n)

/-- The projection to the factor `t` on the localized integral models. -/
@[expose] def tupleRing (t : Fin (k+1)) : L n →+* (J k n → L n) :=
  RingHom.pi fun h => (localStageAction c F.d F.torus f n (Fin.partialProd h t)).toAlgHom.toRingHom

theorem tupleRing_apply (t : Fin (k+1)) (x : L n) (h : J k n) :
    tupleRing c F f k n t x h = localStageAction c F.d F.torus f n (Fin.partialProd h t) x := rfl

/-- The Kummer action on a localized level comes from the action on the model of the frame. -/
theorem localEquiv_twist (t : μ n) (x : S n) :
    localEquiv c F f n (toAway q _ (finiteTwist c b U n t x)) =
      localStageAction c F.d F.torus f n t (localEquiv c F f n (toAway q _ x)) := by
  obtain ⟨y, rfl⟩ := (frameEquiv c F n).surjective x
  rw [localEquiv_apply, localStageAction_apply, ← frameEquiv_action, localEquiv_apply]

theorem tupleRing_pair (t : Fin (k+1)) (x : S n) :
    tupleRing c F f k n t (localEquiv c F f n (toAway q _ x)) =
      localPi c F f k n (toAway q _ (pairLeg c F k n t x)) :=
  funext fun h => (localEquiv_twist c F f n _ x).symm.trans
    (localPi_of c F f k n (pairLeg c F k n t x) h).symm

theorem tupleBase_level (x : Model) : tupleBase c F f k n (toAway q s₀ x) =
    localPi c F f k n (toAway q _ (pairBase c F k n x)) :=
  funext fun h => (localBase_level c F f n x).trans
    (localPi_of c F f k n (pairBase c F k n x) h).symm

end Rings

section Chart

/-- The complete Tate chart of the product of the localized levels. -/
@[expose] def tupleChart : TateChart.{0} :=
  letI := tuple_complete c F f k n
  integralChart q (J k n → L n) (tuple_regular c F f k n) (tuple_noetherian c F f k n)

/-- The projection to the open `|f| = 1`. -/
@[expose] def tupleProjection : (tupleChart c F f k n).space ⟶ openFibre c f :=
  AdicSpace.comapOfPair (openFibre_sheafy c f) (tupleChart c F f k n).sheaf
    (squareHom q s₀ (tupleBase c F f k n) (affineModel_regular c E))

/-- The inclusion in the finite level of the power of the frame. -/
@[expose] def tupleInclusion : (tupleChart c F f k n).space ⟶ (powerChart c F k n).space :=
  AdicSpace.comapOfPair (powerChart c F k n).sheaf (tupleChart c F f k n).sheaf
    (awayHom q (fun _ : J k n => frameFunction c F f n) (localPi c F f k n))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The generic fibre of the product
of the localized levels is the restriction of the finite level of the power of the frame to the open
`|f| = 1`. -/
theorem tupleSquare : IsPullback (tupleProjection c F f k n) (tupleInclusion c F f k n)
    (openInclusion c f) (powerModel c F k n).π :=
  rational_isPullback q (pairBase c F k n) s₀ (localPi c F f k n) (tupleBase c F f k n)
    (affineModel_regular c E) (auxPower_regular c F k n) (funext fun _ => levelMap_function c F f n)
    (tupleBase_level c F f k n)
    (affinePair_sheafy c E) (powerChart c F k n).sheaf
    (openFibre_sheafy c f) (tupleChart c F f k n).sheaf

theorem tupleProjection_etale : IsEtaleLocalDescription (tupleProjection c F f k n) :=
  etale_baseChange (tupleSquare c F f k n) (openFibre_noetherian c f) (powerModel c F k n).obj.etale

/-- The generic fibre of the product as an étale space over the open `|f| = 1`. -/
@[expose] def tupleLevel : AnalyticEtale (openFibre c f) :=
  AnalyticEtale.mk (tupleProjection c F f k n) (tupleProjection_etale c F f k n)

theorem tupleObject_etale : IsEtaleLocalDescription (tupleProjection c F f k n ≫ openInclusion c f) :=
  have := openInclusion_open c f
  (tupleProjection_etale c F f k n).comp_isOpenImmersion _ (affineGeneric_isAnalytic c E)

/-- The generic fibre of the product of the localized levels over the affine generic fibre. -/
@[expose] def tupleObject : AnalyticEtale (affineGeneric c E) :=
  AnalyticEtale.mk (tupleProjection c F f k n ≫ openInclusion c f) (tupleObject_etale c F f k n)

/-- The projection to the open `|f| = 1`, over the affine generic fibre. -/
@[expose] def tupleToOpen : tupleObject c F f k n ⟶ openObject c f :=
  AnalyticEtale.homMk (tupleProjection c F f k n) rfl

/-- The inclusion in the finite level of the power, over the affine generic fibre. -/
@[expose] def tupleToModel : tupleObject c F f k n ⟶ (powerModel c F k n).obj :=
  AnalyticEtale.homMk (tupleInclusion c F f k n) (tupleSquare c F f k n).w.symm

theorem tupleSquare_over : IsPullback (tupleToOpen c F f k n) (tupleToModel c F f k n)
    ((AnalyticEtale.baseIsTerminal hX).from _) ((AnalyticEtale.baseIsTerminal hX).from _) :=
  AnalyticEtale.isPullback_over («L» := tupleLevel c F f k n)
    («U» := (powerModel c F k n).obj)
    (openInclusion c f) hX (tupleSquare c F f k n)
    (openInclusion_etale c f) (tupleObject_etale c F f k n)

/-- The structure map from the period model to the product of the localized levels. -/
@[expose] def tupleModelBase : Model →+* (J k n → L n) :=
  (Pi.constRingHom (J k n) (L n)).comp (modelBase c F f n)

theorem tupleObject_map : (tupleObject c F f k n).π =
    AdicSpace.comapOfPair (affinePair_sheafy c E) (tupleChart c F f k n).sheaf
      (genericHom q (tupleModelBase c F f k n)) := by
  have e : (squareHom q s₀ (tupleBase c F f k n) (affineModel_regular c E)).comp
      (rationalMap q s₀) = genericHom q (tupleModelBase c F f k n) := by
    refine (squareHom_comp q (pairBase c F k n) s₀ (localPi c F f k n) (tupleBase c F f k n)
      (affineModel_regular c E) (tupleBase_level c F f k n)).trans (genericPair_ext q fun x => ?_)
    rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, genericHom_apply, awayHom_apply,
      genericHom_apply]
    refine congrArg (algebraMap _ _) ((tupleBase_level c F f k n x).symm.trans ?_)
    exact funext fun _ => localBase_apply c F f n x
  exact (AdicSpace.comapOfPair_comp (affinePair_sheafy c E) (openFibre_sheafy c f)
    (tupleChart c F f k n).sheaf (rationalMap q s₀) _).symm.trans
      (congrArg (AdicSpace.comapOfPair (affinePair_sheafy c E) (tupleChart c F f k n).sheaf) e)

end Chart

section Legs

theorem tupleRing_base (t : Fin (k+1)) :
    (tupleRing c F f k n t).comp (modelBase c F f n) = tupleModelBase c F f k n :=
  RingHom.ext fun x => funext fun h => localAction_model c F n (Fin.partialProd h t) x

/-- The projection of the generic fibre of the product to the localized level given by the action of
the products of the first `t` elements. -/
@[expose] def tupleLeg (t : Fin (k+1)) : tupleObject c F f k n ⟶ localOver c F f n :=
  AnalyticEtale.homMk
    (show (AnalyticEtale.toAdic _).obj (tupleObject c F f k n) ⟶
        (AnalyticEtale.toAdic _).obj (localOver c F f n) from
      AdicSpace.comapOfPair (localChart c F f n).sheaf (tupleChart c F f k n).sheaf
        (genericHom q (tupleRing c F f k n t)))
    ((congrArg (_ ≫ ·) (localOver_map c F f n)).trans
      ((AdicSpace.comapOfPair_comp (affinePair_sheafy c E) (localChart c F f n).sheaf
        (tupleChart c F f k n).sheaf _ _).symm.trans
          ((congrArg (AdicSpace.comapOfPair (affinePair_sheafy c E) (tupleChart c F f k n).sheaf)
            ((genericHom_comp q _ _).symm.trans (genericHom_congr q (tupleRing_base c F f k n t)))).trans
              (tupleObject_map c F f k n).symm)))

theorem tupleLeg_map (t : Fin (k+1)) : (AnalyticEtale.toAdic _).map (tupleLeg c F f k n t) =
    AdicSpace.comapOfPair (localChart c F f n).sheaf (tupleChart c F f k n).sheaf
      (genericHom q (tupleRing c F f k n t)) := by rfl

/-- The component of the product with index `h`. -/
@[expose] def tuplePoint (h : J k n) : localOver c F f n ⟶ tupleObject c F f k n :=
  AnalyticEtale.homMk
    (show (AnalyticEtale.toAdic _).obj (localOver c F f n) ⟶
        (AnalyticEtale.toAdic _).obj (tupleObject c F f k n) from
      AdicSpace.comapOfPair (tupleChart c F f k n).sheaf (localChart c F f n).sheaf
        (genericHom q (Pi.evalRingHom (fun _ : J k n => L n) h)))
    ((congrArg (_ ≫ ·) (tupleObject_map c F f k n)).trans
      ((AdicSpace.comapOfPair_comp (affinePair_sheafy c E) (tupleChart c F f k n).sheaf
        (localChart c F f n).sheaf _ _).symm.trans
          ((congrArg (AdicSpace.comapOfPair (affinePair_sheafy c E) (localChart c F f n).sheaf)
            ((genericHom_comp q _ _).symm.trans (genericHom_congr q (RingHom.ext fun _ => rfl)))).trans
              (localOver_map c F f n).symm)))

theorem tuplePoint_map (h : J k n) : (AnalyticEtale.toAdic _).map (tuplePoint c F f k n h) =
    AdicSpace.comapOfPair (tupleChart c F f k n).sheaf (localChart c F f n).sheaf
      (genericHom q (Pi.evalRingHom (fun _ : J k n => L n) h)) := by rfl

variable {n} in
/-- The action of an element of the Kummer group of level `n` on the localized level, over the affine
generic fibre. -/
@[expose] def stageTwist (s : μ n) : localOver c F f n ⟶ localOver c F f n :=
  overArrow c F (localStageAction c F.d F.torus f n s).toAlgHom.toRingHom (localAction_model c F n s)

/-- On the component `h` the projection to the factor `t` is the action of the product of the first
`t` elements of `h`. -/
theorem tuplePoint_leg (h : J k n) (t : Fin (k+1)) :
    tuplePoint c F f k n h ≫ tupleLeg c F f k n t = stageTwist c F f (Fin.partialProd h t) := by
  apply (AnalyticEtale.toAdic _).map_injective
  rw [Functor.map_comp, tupleLeg_map, tuplePoint_map, stageTwist, overArrow_map]
  refine (AdicSpace.comapOfPair_comp (localChart c F f n).sheaf (tupleChart c F f k n).sheaf
    (localChart c F f n).sheaf _ _).symm.trans (congrArg (AdicSpace.comapOfPair
      (localChart c F f n).sheaf (localChart c F f n).sheaf) ?_)
  exact (genericHom_comp q _ _).symm.trans (genericHom_congr q (RingHom.ext fun _ => rfl))

/-- The inclusion of the product in the finite level of the power of the frame. -/
@[expose] def tupleToFrame : tupleObject c F f k n ⟶ (frameFibrePowers c F k).W.F.obj (op n) :=
  tupleToModel c F f k n ≫ (powerStageIso c F k n).hom

theorem tupleToFrame_square : IsPullback (tupleToOpen c F f k n) (tupleToFrame c F f k n)
    ((AnalyticEtale.baseIsTerminal hX).from _) ((AnalyticEtale.baseIsTerminal hX).from _) :=
  (tupleSquare_over c F f k n).of_iso (Iso.refl _) (Iso.refl _) (powerStageIso c F k n) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
    ((AnalyticEtale.baseIsTerminal hX).hom_ext _ _) ((AnalyticEtale.baseIsTerminal hX).hom_ext _ _)

/-- The inclusion commutes with the projections. -/
theorem tupleToFrame_leg (t : Fin (k+1)) :
    tupleToFrame c F f k n ≫ ((frameFibrePowers c F k).leg t).app (op n) =
      tupleLeg c F f k n t ≫ overInclusion c F f n := by
  apply (AnalyticEtale.toAdic _).map_injective
  have h₁ := (frameModel c F n).arrow_comp_eq (integralLevelModel c F n) (powerModel c F k n)
    (RingHom.id _) _ _ (RingHom.id_comp _) (powerLeg_over c F k n t) (powerLeg_over c F k n t)
      (RingHom.comp_id _).symm
  have h₂ := ((Category.assoc _ _ _).trans (congrArg (tupleToModel c F f k n ≫ ·)
    ((powerStageIso_leg c F k n t).trans h₁)))
  refine (congrArg (AnalyticEtale.toAdic _).map h₂).trans ?_
  refine ((AnalyticEtale.toAdic _).map_comp _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((AnalyticEtale.toAdic _).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ ((AnalyticEtale.toAdic _).map_comp _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ (AnalyticEtale.toAdic _).map (frameModelIso c F n).inv) ?_
  have h₃ : (genericHom q (tupleRing c F f k n t)).comp
      (awayHom q (frameFunction c F f n) (localEquiv c F f n)) =
        (awayHom q (fun _ : J k n => frameFunction c F f n) (localPi c F f k n)).comp
          (genericHom q (pairLeg c F k n t)) := genericPair_ext q fun x => by
    rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, awayHom_apply, genericHom_apply,
      Pair.Hom.toRingHom_comp, RingHom.comp_apply, genericHom_apply, awayHom_apply, tupleRing_pair]
  have h₄ := (AdicSpace.comapOfPair_comp (levelChart c F n).sheaf (powerChart c F k n).sheaf
    (tupleChart c F f k n).sheaf (genericHom q (pairLeg c F k n t))
      (awayHom q (fun _ : J k n => frameFunction c F f n) (localPi c F f k n))).symm.trans
    ((congrArg (AdicSpace.comapOfPair (levelChart c F n).sheaf (tupleChart c F f k n).sheaf)
      h₃.symm).trans (AdicSpace.comapOfPair_comp (levelChart c F n).sheaf (localChart c F f n).sheaf
        (tupleChart c F f k n).sheaf _ _))
  refine Eq.trans ?_ h₄
  refine (congrArg (tupleInclusion c F f k n ≫ ·) ((integralLevelModel c F n).arrow_map
    (powerModel c F k n) _ (powerLeg_over c F k n t))).trans ?_
  exact congrArg (fun u => tupleInclusion c F f k n ≫ AdicSpace.comapOfPair
    (levelChart c F n).sheaf (powerChart c F k n).sheaf u) (powerModel_leg c F k n t)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The generic fibre of the product of the
localized levels is a power of the localized level in the étale site. -/
theorem tupleLeg_power : IsPower (tupleLeg c F f k n) :=
  have := openBase_mono c f
  power_of_square (towerSquare_over c F f n) (AnalyticEtale.baseIsTerminal hX)
    ((frameFibrePowers c F k).finitePower (op n)) (tupleToFrame_leg c F f k n)
      (tupleToFrame_square c F f k n)

/-- The finite level of the Čech power is the generic fibre of the product of the localized
levels. -/
@[expose] def levelIso : tupleObject c F f k n ≅ (overPowers c F f k).W.F.obj (op n) :=
  powerIso (tupleLeg_power c F f k n) ((overPowers c F f k).finitePower (op n))

theorem levelIso_leg (t : Fin (k+1)) : (levelIso c F f k n).hom ≫
    ((overPowers c F f k).leg t).app (op n) = tupleLeg c F f k n t := powerIso_proj _ _ t

/-- The map from the localized level to the finite level of the Čech power given by a tuple. -/
@[expose] def levelPoint (h : J k n) : localOver c F f n ⟶ (overPowers c F f k).W.F.obj (op n) :=
  tuplePoint c F f k n h ≫ (levelIso c F f k n).hom

theorem levelPoint_leg (h : J k n) (t : Fin (k+1)) :
    levelPoint c F f k n h ≫ ((overPowers c F f k).leg t).app (op n) =
      stageTwist c F f (Fin.partialProd h t) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (levelIso_leg c F f k n t)).trans
    (tuplePoint_leg c F f k n h t))

end Legs

section Functions

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 5.5. The integral functions on the generic
fibre of the product are the elements of the product. -/
@[expose] def tupleFunctions : (Γₓ).obj (op (tupleObject c F f k n)) ≃+* (J k n → L n) :=
  letI := tuple_complete c F f k n
  integralFunctions q (tuple_regular c F f k n) (tuple_noetherian c F f k n)
    (tuple_closed c F f k n)

theorem tupleFunctions_point (h : J k n) (x : (Γₓ).obj (op (tupleObject c F f k n))) :
    levelFunctions c F f n ((Γₓ).map (tuplePoint c F f k n h).op x) = tupleFunctions c F f k n x h := by
  have := tuple_complete c F f k n
  have e := integralFunctions_natural q (tuple_regular c F f k n) (tuple_noetherian c F f k n)
    (tuple_closed c F f k n) (stage_regular c F f n) (stage_noetherian c F f n)
    (localStage_closed c F.d F.torus f F.torus_etale n) (Pi.evalRingHom (fun _ : J k n => L n) h) x
  exact (congrArg (levelFunctions c F f n) (pull_congr (tuplePoint_map c F f k n h) x)).trans e

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5, Lemma 5.5 and Proposition 9.14. An integral
function on the finite level `n` of the Čech power with `k + 1` factors is the same as a family of
integral functions on the localized level, indexed by the tuples of `k` elements of the Kummer group
of level `n`. The element `f` is arbitrary. -/
theorem levelPoint_bijective : Function.Bijective
    fun (x : (Γₓ).obj (op ((overPowers c F f k).W.F.obj (op n)))) (h : J k n) =>
      (Γₓ).map (levelPoint c F f k n h).op x := by
  let e := ((Γₓ).mapIso (levelIso c F f k n).op).commRingCatIsoToRingEquiv.trans
    (tupleFunctions c F f k n)
  have he (x) (h : J k n) : levelFunctions c F f n ((Γₓ).map (levelPoint c F f k n h).op x) = e x h :=
    (congrArg (levelFunctions c F f n) (ConcreteCategory.congr_hom
      ((Γₓ).map_comp (levelIso c F f k n).hom.op (tuplePoint c F f k n h).op) x)).trans
        (tupleFunctions_point c F f k n h _)
  constructor
  · intro x y h
    exact e.injective (funext fun a => (he x a).symm.trans
      ((congrArg (levelFunctions c F f n) (congrFun h a)).trans (he y a)))
  · intro y
    obtain ⟨x, hx⟩ := e.surjective fun a => levelFunctions c F f n (y a)
    exact ⟨x, funext fun a => (levelFunctions c F f n).injective ((he x a).trans (congrFun hx a))⟩

end Functions

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
