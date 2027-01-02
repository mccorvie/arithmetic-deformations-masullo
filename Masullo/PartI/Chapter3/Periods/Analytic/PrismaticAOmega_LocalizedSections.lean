module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Object
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Level
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Coordinates

/-!
# The completed integral presheaf on the localized Kummer tower

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14, pp. 77–80. Let `F` be
a very small frame of `E` and let `f` be an arbitrary element of `𝒪_C ⊗ E`. The completed integral
presheaf `completedColimit`, before sheafification, takes the value `LocalLimit` on the pro-object
of the localized Kummer tower at `f`. The plus rings of the levels are integral closures. That they
agree with the rings `LocalStage` is proved in `localStage_closed` and is not assumed.

* `localSections`: the identification on the pro-étale site of the open `|f| = 1`, for
  `localObject`.
* `overSections`: the identification on the pro-étale site of the affine generic fibre, for
  `overObject`. The two are compared in `localOverSections`.
* `localSections_action`, `localSections_twist`, `overSections_twist`: the Kummer action.
* `localSections_scalars`, `overSections_scalars`: the scalars from `𝒪_C`.
* `overSections_restrict`: restriction from `D(f)` to `D(g)`.
* `localSections_empty`, `localSections_zero`, `overSections_empty`: empty opens.
* `overReduction`: the same identification modulo `p` for the uncompleted integral presheaf, in the
  form which the evaluation maps `tiltEvaluation` and `wittEvaluation` take as input.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open Masullo.ADI.Scholze AOmega AOmega.GlobalComparison AOmega.FormalLeg
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj) (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
  {g : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj}

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "L(" f "," n ")" => LocalStage c (VerySmallFrame.d F) (VerySmallFrame.torus F) f n
local notation "Lim(" f ")" => LocalLimit c (VerySmallFrame.d F) (VerySmallFrame.torus F) f
local notation "μ" n:max => (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O)
local notation "Xₐ" => affineGeneric c E
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hV" => openFibre_noetherian c f
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Dᵥ" => ProEtale.analyticData (openFibre c f) hV
local notation "Γₓ" => analyticPlus (affineGeneric c E)
local notation "Γᵥ" => analyticPlus (openFibre c f)

/-- Finite limits in the étale site of the open `|f| = 1`. -/
local instance openFibreLimits : HasFiniteLimits (AnalyticEtale (openFibre c f)) :=
  AnalyticEtale.finiteLimits (openFibre_noetherian c f)

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance overFibreLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Scalars

/-- The scalars of the integral presheaf on a constant pro-object. -/
theorem constant_scalar {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (b : O →+* Γ.obj (op (⊤_ C))) (V : C) :
    (integralBase S Γ c b).app (op ((ν S).obj V)) =
      (CommRingCat.ofHom b ≫ Γ.map (terminal.from V).op) ≫
        (Pro.atConstant Γ.rightOp V).unop := by
  let t := IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))
  have ht : t.from ((ν S).obj V) = (ν S).map (terminal.from V) := t.hom_ext _ _
  rw [integralBase_app]
  erw [ht, Category.assoc, Category.assoc]
  exact congrArg (fun g => CommRingCat.ofHom b ≫ g)
    (congrArg Quiver.Hom.unop ((Pro.extendConst Γ.rightOp).hom.naturality (terminal.from V)))

/-- The scalars of the integral presheaf come from every stage. -/
theorem base_leg {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (b : O →+* Γ.obj (op (⊤_ C)))
    {Y : (objects S).FullSubcategory} (V : Stages Y.obj ℕᵒᵖ) (n : ℕ) :
    (integralBase S Γ c b).app (op Y) =
      (CommRingCat.ofHom b ≫ Γ.map (terminal.from (V.F.obj (op n))).op) ≫ sectionLeg V Γ n := by
  let r : Y ⟶ (ν S).obj (V.F.obj (op n)) := ObjectProperty.homMk (V.π.app (op n))
  have he := (integralBase S Γ c b).naturality r.op
  rw [constant_scalar, Category.assoc] at he
  rw [sectionLeg_def]
  exact (Category.id_comp _).symm.trans he

/-- The scalars of the integral presheaf on an analytic pro-étale site come from every stage. -/
theorem analytic_leg {X : AdicSpace.{0}} (hn : X.IsLocallyNoetherianAnalytic)
    [HasFiniteLimits (AnalyticEtale X)] (b : O →+* adicPlus.obj (op X))
    {Y : AnalyticProEtale X hn} (V : Stages Y.obj ℕᵒᵖ) (n : ℕ) (a : O) :
    ((integralBase (ProEtale.analyticData X hn) (analyticPlus X) c (analyticScalars c b hn)).app
      (op Y)).hom a =
        sectionLeg V (analyticPlus X) n (adicPlus.map (V.F.obj (op n)).π.op (b a)) := by
  have h := base_leg c (ProEtale.analyticData X hn) (analyticPlus X) (analyticScalars c b hn) V n
  refine (ConcreteCategory.congr_hom h a).trans (congrArg (sectionLeg V (analyticPlus X) n) ?_)
  have e : adicPlus.map (⊤_ (AnalyticEtale X)).π.op ≫
      adicPlus.map ((AnalyticEtale.toAdic X).map (terminal.from (V.F.obj (op n)))).op =
        adicPlus.map (V.F.obj (op n)).π.op := by
    rw [← adicPlus.map_comp, ← op_comp, AnalyticEtale.w]
  exact ConcreteCategory.congr_hom e (b a)

/-- The constants of the tower are the constants of the period model. -/
theorem formalEquiv_constants (a : O) :
    EnlargedKummer.formalEquiv c F (coeff c F a) = modelTensor c E (ψ a) := by
  rw [EnlargedKummer.formalEquiv_eq, ← EnlargedKummer.evaluate_coeff q 0 (coeff c F)
    (frameUnits c F) a, EnlargedKummer.frame_evaluate]
  exact groundEquiv_coeff c F.d F.torus a

/-- The coordinate of a constant function on the affine generic fibre. -/
theorem affineCoordinate_scalars (F : VerySmallFrame E.obj) (a : O) :
    affineCoordinate c (E := E) (affineGenericScalars c E a) =
      affineGeneric.coefficient c E (modelTensor c E (ψ a)) := by
  rw [affineGenericScalars_coordinate, ← formalEquiv_constants c F a]
  exact TiltedCech.geometricCoordinate_eq_coeff c F a

/-- A function on the affine generic fibre with coordinate `x` in the period model restricts to the
image of `x` on every localized level. -/
theorem levelFunctions_model (n : ℕ) (y : adicPlus.obj (op Xₐ)) (x : Model)
    (h : affineCoordinate c (E := E) y = affineGeneric.coefficient c E x) :
    levelFunctions c F f n (adicPlus.map (localOver c F f n).π.op y) = modelBase c F f n x := by
  apply KummerTorus.away_injective (GenericRing q L(f, n)) (stage_regular c F f n)
  refine (levelFunctions_val c F f n _).trans ?_
  have h₁ := congrArg (fun z => (chartPlus (localChart c F f n) z).val)
    (pull_congr (localOver_map c F f n) y)
  have h₂ := chartPlus_natural (A := affineChart c E) (B := localChart c F f n)
    (genericHom q (modelBase c F f n)) y
  refine h₁.trans (h₂.trans ?_)
  exact (congrArg (genericHom q (modelBase c F f n)).toRingHom
    ((chartPlus_val (affineChart c E) y).trans h)).trans (genericHom_apply q _ x)

end Scalars

section Local

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The completed integral
presheaf, before sheafification, takes the value `LocalLimit` on the localized pro-object, for
every `f` in `𝒪_C ⊗ E`. -/
@[expose] def localSections : (completedColimit Dᵥ Γᵥ q).obj (op (localObject c F f)) ≃+* Lim(f) :=
  (localStageMaps c F f).completedSections

/-- The value on an integral function on the level `n`. -/
theorem localSections_leg (n : ℕ) (x : (Γᵥ).obj (op ((localTower c F f).obj (op n)))) :
    localSections c F f (algebraMap _ PComp(q, (integralPresheaf Dᵥ Γᵥ).obj (op (localObject c F f)))
      (sectionLeg («S» := Dᵥ) («Y» := localObject c F f) (sequenceStages (localTower c F f)) Γᵥ n x)) =
        localInto c F.d F.torus f n (levelFunctions c F f n x) :=
  (localStageMaps c F f).completedSections_leg n x

/-- An endomorphism of the localized pro-object which is the action of `t` on every level acts on
the sections through the Kummer action on `LocalLimit`. -/
theorem localSections_action (t : gamma q F.d O) (r : localObject c F f ⟶ localObject c F f)
    (a : localTower c F f ⟶ localTower c F f)
    (h : (sequenceStages (localTower c F f)).Represents (sequenceStages (localTower c F f)) r.hom a)
    (ha : ∀ n, a.app (op n) = localTwist c F f n (t.val n))
    (x : (completedColimit Dᵥ Γᵥ q).obj (op (localObject c F f))) :
    localSections c F f ((completedColimit Dᵥ Γᵥ q).map r.op x) =
      localLimitAction c F.d F.torus f t (localSections c F f x) := by
  refine (localStageMaps c F f).completedSections_natural (localStageMaps c F f) r a h
    (localLimitAction c F.d F.torus f t).toAlgHom.toRingHom (fun n y => ?_) x
  rw [ha n]
  exact localStageMaps_twist c F f t n y

/-- The equivariance for `localObjectTwist`. The two hypotheses describe this morphism on the levels
of the tower. They are the definitions of `localObjectTwist` and `localTowerTwist`, whose bodies are
not exposed by their module. -/
theorem localSections_twist (t : gamma q F.d O)
    (h : (localObjectTwist c F f t).hom = towerMap (localTowerTwist c F f t))
    (ha : ∀ n, (localTowerTwist c F f t).app (op n) = localTwist c F f n (t.val n))
    (x : (completedColimit Dᵥ Γᵥ q).obj (op (localObject c F f))) :
    localSections c F f ((completedColimit Dᵥ Γᵥ q).map (localObjectTwist c F f t).op x) =
      localLimitAction c F.d F.torus f t (localSections c F f x) :=
  localSections_action c F f t _ (localTowerTwist c F f t)
    (h ▸ towerMap_represents (localTowerTwist c F f t)) ha x

/-- The scalars from `𝒪_C` on the open `|f| = 1`. -/
@[expose] def openScalars : O →+* adicPlus.obj (op (openFibre c f)) :=
  (adicPlus.map (openInclusion c f).op).hom.comp (affineGenericScalars c E)

/-- A constant function on the affine generic fibre restricts to the constant on every level. -/
theorem levelFunctions_scalars (n : ℕ) (a : O) :
    levelFunctions c F f n (adicPlus.map (localOver c F f n).π.op (affineGenericScalars c E a)) =
      toLocalStage c F.d F.torus f n (stageMapS c F.d F.torus n (ψ a)) :=
  (levelFunctions_model c F f n _ _ (affineCoordinate_scalars c F a)).trans
    (modelBase_tensor c F f n (ψ a))

/-- The scalars from `𝒪_C` in the completed integral presheaf are the constants of `LocalLimit`. -/
theorem localSections_scalars (a : O) :
    localSections c F f (algebraMap _ PComp(q, (integralPresheaf Dᵥ Γᵥ).obj (op (localObject c F f)))
      (((integralBase Dᵥ Γᵥ c (analyticScalars c (openScalars c f) hV)).app
        (op (localObject c F f))).hom a)) =
          toLocalLimit c F.d F.torus f (limitMapS c F.d F.torus (ψ a)) := by
  rw [analytic_leg c hV (openScalars c f) (Y := localObject c F f) (sequenceStages (localTower c F f))
    0 a]
  refine (localSections_leg c F f 0 _).trans ?_
  have e : adicPlus.map (localLevel c F f 0).π.op (openScalars c f a) =
      adicPlus.map (localOver c F f 0).π.op (affineGenericScalars c E a) :=
    (ConcreteCategory.congr_hom (adicPlus.map_comp (openInclusion c f).op (localLevel c F f 0).π.op)
      (affineGenericScalars c E a)).symm
  refine (congrArg (fun y => localInto c F.d F.torus f 0 (levelFunctions c F f 0 y)) e).trans ?_
  refine (congrArg (localInto c F.d F.torus f 0) (levelFunctions_scalars c F f 0 a)).trans ?_
  refine (localInto_apply c F.d F.torus f 0 _).trans ?_
  exact congrArg (toLocalLimit c F.d F.torus f)
    (DFunLike.congr_fun (intoLimit_stageMapS c F.d F.torus 0) (ψ a))

/-- Over an open `D(f)` with `f` nilpotent modulo `p`, for example `f = 0`, the completed integral
presheaf takes the value zero. -/
theorem localSections_empty (N : ℕ) (h : (q : O ⊗[ℤ] E.obj) ∣ f ^ N) :
    Subsingleton ((completedColimit Dᵥ Γᵥ q).obj (op (localObject c F f))) :=
  have := (local_empty c F.d F.torus f N h).2
  (localSections c F f).injective.subsingleton

/-- For `f = 0` the completed integral presheaf takes the value zero on the localized pro-object. -/
theorem localSections_zero : Subsingleton ((completedColimit
    (ProEtale.analyticData (openFibre c (0 : O ⊗[ℤ] E.obj)) (openFibre_noetherian c 0))
      (analyticPlus (openFibre c 0)) q).obj (op (localObject c F 0))) :=
  localSections_empty c F 0 1 (by rw [pow_one]; exact dvd_zero _)

end Local

section Over

/-- The levels over the affine generic fibre exhibit `LocalLimit` as the completed colimit. -/
@[expose] def overStageMaps : StageMaps (Y := overObject c F f) (sequenceStages (overTower c F f)) Γₓ q
    Lim(f) where
  map n := (localStageMaps c F f).map n
  step a x := (congrArg (localInto c F.d F.torus f _) (levelFunctions_over c F _
    (localStep_model c F (leOfHom a)) x)).trans
      (DFunLike.congr_fun (localInto_step c F.d F.torus f (leOfHom a)) _)
  injective n := (localStageMaps c F f).injective n
  dvd n := (localStageMaps c F f).dvd n
  dense := (localStageMaps c F f).dense

theorem overStageMaps_map (n : ℕ) (x : (Γₓ).obj (op (localOver c F f n))) :
    (overStageMaps c F f).map n x = localInto c F.d F.torus f n (levelFunctions c F f n x) := by rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The completed integral
presheaf on the pro-étale site of the affine generic fibre takes the value `LocalLimit` on the
localized pro-object at `f`. -/
@[expose] def overSections : (completedColimit Dₓ Γₓ q).obj (op (overObject c F f)) ≃+* Lim(f) :=
  (overStageMaps c F f).completedSections

/-- The value on an integral function on the level `n`. -/
theorem overSections_leg (n : ℕ) (x : (Γₓ).obj (op (localOver c F f n))) :
    overSections c F f (algebraMap _ PComp(q, (integralPresheaf Dₓ Γₓ).obj (op (overObject c F f)))
      (sectionLeg («S» := Dₓ) («Y» := overObject c F f) (sequenceStages (overTower c F f)) Γₓ n x)) =
        localInto c F.d F.torus f n (levelFunctions c F f n x) :=
  (overStageMaps c F f).completedSections_leg n x

variable {f}

/-- Restriction from `D(f)` to `D(g)` on every level. -/
theorem overStageMaps_restrict (i : principalOpen ψ g ≤ principalOpen ψ f) (n : ℕ)
    (x : (Γₓ).obj (op (localOver c F f n))) :
    (overStageMaps c F g).map n ((Γₓ).map ((overTowerRestrict c F i).app (op n)).op x) =
      limitRestrict c F.d F.torus i ((overStageMaps c F f).map n x) :=
  (congrArg (localInto c F.d F.torus g n) (levelFunctions_over c F _
    (stageRestrict_model c F i n) x)).trans
      (DFunLike.congr_fun (limitRestrict_into c F.d F.torus i n) _).symm

/-- Paper: BMS Proposition 9.14. Restriction from `D(f)` to `D(g)` on the completed integral
presheaf is restriction of the completed localizations. -/
theorem overSections_restrict (i : principalOpen ψ g ≤ principalOpen ψ f)
    (x : (completedColimit Dₓ Γₓ q).obj (op (overObject c F f))) :
    overSections c F g ((completedColimit Dₓ Γₓ q).map (overRestrict c F i).op x) =
      limitRestrict c F.d F.torus i (overSections c F f x) := by
  exact (overStageMaps c F f).completedSections_natural (overStageMaps c F g) (overRestrict c F i)
    (overTowerRestrict c F i) (towerMap_represents _) (limitRestrict c F.d F.torus i)
      (overStageMaps_restrict c F i) x

/-- The Kummer action on the completed integral presheaf is the action on `LocalLimit`. -/
theorem overSections_twist (t : gamma q F.d O)
    (x : (completedColimit Dₓ Γₓ q).obj (op (overObject c F f))) :
    overSections c F f ((completedColimit Dₓ Γₓ q).map (overTwist c F t).op x) =
      localLimitAction c F.d F.torus f t (overSections c F f x) := by
  refine (overStageMaps c F f).completedSections_natural (overStageMaps c F f) (overTwist c F t)
    (overTowerTwist c F t) (towerMap_represents _)
      (localLimitAction c F.d F.torus f t).toAlgHom.toRingHom (fun n y => ?_) x
  exact (congrArg (localInto c F.d F.torus f n) (levelFunctions_over c F _
    (localAction_model c F n (t.val n)) y)).trans
      (localLimitAction_into c F.d F.torus f t n _).symm

/-- The scalars from `𝒪_C` in the completed integral presheaf are the constants of `LocalLimit`. -/
theorem overSections_scalars (a : O) :
    overSections c F f (algebraMap _ PComp(q, (integralPresheaf Dₓ Γₓ).obj (op (overObject c F f)))
      (((integralBase Dₓ Γₓ c (analyticScalars c (affineGenericScalars c E) hX)).app
        (op (overObject c F f))).hom a)) =
          toLocalLimit c F.d F.torus f (limitMapS c F.d F.torus (ψ a)) := by
  rw [analytic_leg c hX (affineGenericScalars c E) (Y := overObject c F f)
    (sequenceStages (overTower c F f)) 0 a]
  refine (overSections_leg c F f 0 _).trans ?_
  refine (congrArg (localInto c F.d F.torus f 0) (levelFunctions_scalars c F f 0 a)).trans ?_
  refine (localInto_apply c F.d F.torus f 0 _).trans ?_
  exact congrArg (toLocalLimit c F.d F.torus f)
    (DFunLike.congr_fun (intoLimit_stageMapS c F.d F.torus 0) (ψ a))

variable (f)

/-- The value modulo `p` of the uncompleted integral presheaf on the localized pro-object at `f`.
This is the input for the evaluation maps from the tilt and from Witt vectors to the sections of
the period sheaves. -/
@[expose] def overReduction : ModP Lim(f) q ≃+* ModP ((integralPresheaf Dₓ Γₓ).obj (op (overObject c F f))) q :=
  (overStageMaps c F f).reductionSections.symm

theorem overReduction_symm (x : (integralPresheaf Dₓ Γₓ).obj (op (overObject c F f))) :
    (overReduction c F f).symm (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (overSections c F f (algebraMap _
        PComp(q, (integralPresheaf Dₓ Γₓ).obj (op (overObject c F f))) x)) :=
  ((overStageMaps c F f).reductionSections_mk x).trans
    (congrArg (Ideal.Quotient.mk _) ((overStageMaps c F f).completedSections_of x).symm)

variable {f}

/-- Restriction from `D(f)` to `D(g)` modulo `p`. -/
theorem overReduction_restrict (i : principalOpen ψ g ≤ principalOpen ψ f) (z : ModP Lim(f) q) :
    overReduction c F g (ModP.map q (limitRestrict c F.d F.torus i) z) =
      ModP.map q ((integralPresheaf Dₓ Γₓ).map (overRestrict c F i).op).hom (overReduction c F f z) := by
  exact (overStageMaps c F f).reductionSections_symm_natural (overStageMaps c F g)
    (overRestrict c F i) (overTowerRestrict c F i) (towerMap_represents _)
      (limitRestrict c F.d F.torus i) (overStageMaps_restrict c F i) z

/-- The scalars from `𝒪_C` modulo `p`. -/
theorem overReduction_scalars (a : O) :
    overReduction c F f (Ideal.Quotient.mk _
      (toLocalLimit c F.d F.torus f (limitMapS c F.d F.torus (ψ a)))) =
        Ideal.Quotient.mk _ (((integralBase Dₓ Γₓ c
          (analyticScalars c (affineGenericScalars c E) hX)).app (op (overObject c F f))).hom a) := by
  refine (RingEquiv.symm_apply_eq (overStageMaps c F f).reductionSections).mpr ?_
  refine Eq.trans ?_ (overReduction_symm c F f _).symm
  rw [overSections_scalars]

variable (f)

/-- The completed integral presheaves over the open `|f| = 1` and over the affine generic fibre have
the same value on the localized pro-object. -/
@[expose] def localOverSections : (completedColimit Dᵥ Γᵥ q).obj (op (localObject c F f)) ≃+*
    (completedColimit Dₓ Γₓ q).obj (op (overObject c F f)) :=
  (localSections c F f).trans (overSections c F f).symm

theorem overSections_localOver (x : (completedColimit Dᵥ Γᵥ q).obj (op (localObject c F f))) :
    overSections c F f (localOverSections c F f x) = localSections c F f x :=
  (overSections c F f).apply_symm_apply _

/-- On every level the comparison of the two sites is the identity on integral functions. -/
theorem localOverSections_leg (n : ℕ) (x : (Γᵥ).obj (op ((localTower c F f).obj (op n)))) :
    localOverSections c F f (algebraMap _
      PComp(q, (integralPresheaf Dᵥ Γᵥ).obj (op (localObject c F f)))
        (sectionLeg («S» := Dᵥ) («Y» := localObject c F f) (sequenceStages (localTower c F f)) Γᵥ n
          x)) =
      algebraMap _ PComp(q, (integralPresheaf Dₓ Γₓ).obj (op (overObject c F f)))
        (sectionLeg («S» := Dₓ) («Y» := overObject c F f) (sequenceStages (overTower c F f)) Γₓ n
          (show (Γₓ).obj (op (localOver c F f n)) from x)) :=
  (overSections c F f).injective ((overSections_localOver c F f _).trans
    ((localSections_leg c F f n x).trans (overSections_leg c F f n x).symm))

/-- Over an open `D(f)` with `f` nilpotent modulo `p` the value is zero. -/
theorem overSections_empty (N : ℕ) (h : (q : O ⊗[ℤ] E.obj) ∣ f ^ N) :
    Subsingleton ((completedColimit Dₓ Γₓ q).obj (op (overObject c F f))) :=
  have := (local_empty c F.d F.torus f N h).2
  (overSections c F f).injective.subsingleton

end Over

end Masullo.Foundations.PrismaticSite.LocalizedTower
