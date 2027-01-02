module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry

/-!
# The localized towers on the site of the affine generic fibre

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Let `F` be a very small frame
of `E`. The localized objects `localObject c F f` live on different sites for different `f`. We
consider them on the pro-étale site of the generic fibre of `E`, where they form a functor on the
poset of all principal formal opens.

* `overArrow`: morphisms between localized levels at `f` and `g` given by maps of integral models.
* `overTower`, `overObject`: the localized tower at `f` and its pro-object, for every `f`.
* `stageRestrict`, `limitRestrict`: restriction from `D(f)` to `D(g)` on the localized rings.
* `overRestrict`, `overTwist`, `overToOpen`, `overToFrame`: restriction from `D(f)` to `D(g)`, the
  Kummer action and the projections to the open `|f| = 1` and to the pro-object of the frame.
* `overObjects`: the functor on the principal opens.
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

section Towers

variable {C : Type 1} [Category.{0} C]

theorem towerMap_congr {V V' : ℕᵒᵖ ⥤ C} {a b : V ⟶ V'} (h : a = b) : towerMap a = towerMap b := by
  rw [h]

theorem towerMap_id (V : ℕᵒᵖ ⥤ C) : towerMap (𝟙 V) = 𝟙 _ := by
  apply (sequenceStages V).lim.hom_ext
  intro i
  refine (towerMap_represents (𝟙 V) i).trans ?_
  exact (congrArg (_ ≫ ·) ((constPro C).map_id _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem towerMap_comp {V V' V'' : ℕᵒᵖ ⥤ C} (a : V ⟶ V') (b : V' ⟶ V'') :
    towerMap (a ≫ b) = towerMap a ≫ towerMap b := by
  apply (sequenceStages V'').lim.hom_ext
  intro i
  refine (towerMap_represents (a ≫ b) i).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (towerMap a ≫ ·) (towerMap_represents b i)).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (towerMap_represents a i)).trans (Category.assoc _ _ _))).symm
  exact congrArg (_ ≫ ·) ((constPro C).map_comp _ _)

end Towers

section Restrict

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R) {f h k : 𝒪[Cyclo.C c] ⊗[ℤ] R}

local notation "q" => (p : ℕ)
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)

/-- Restriction from `D(f)` to `D(h)` on the localized level `n`. -/
@[expose] def stageRestrict (i : principalOpen ψ h ≤ principalOpen ψ f) (n : ℕ) :
    LocalStage c d g f n →+* LocalStage c d g h n :=
  restrict (away_unit_of_le c (stageMapS c d g n) i)

/-- Restriction from `D(f)` to `D(h)` on the localized limit. -/
@[expose] def limitRestrict (i : principalOpen ψ h ≤ principalOpen ψ f) :
    LocalLimit c d g f →+* LocalLimit c d g h :=
  restrict (away_unit_of_le c (limitMapS c d g) i)

theorem stageRestrict_apply (i : principalOpen ψ h ≤ principalOpen ψ f) (n : ℕ)
    (x : Stage(q, c, d, g, n)) :
    stageRestrict c d g i n (toLocalStage c d g f n x) = toLocalStage c d g h n x :=
  restrict_apply _ x

theorem limitRestrict_apply (i : principalOpen ψ h ≤ principalOpen ψ f) (x : Limit(q, c, d, g)) :
    limitRestrict c d g i (toLocalLimit c d g f x) = toLocalLimit c d g h x := restrict_apply _ x

theorem stageRestrict_id (i : principalOpen ψ f ≤ principalOpen ψ f) (n : ℕ) :
    stageRestrict c d g i n = RingHom.id _ := restrict_id _

theorem stageRestrict_comp (i : principalOpen ψ h ≤ principalOpen ψ f)
    (j : principalOpen ψ k ≤ principalOpen ψ h) (n : ℕ) :
    (stageRestrict c d g j n).comp (stageRestrict c d g i n) = stageRestrict c d g (j.trans i) n :=
  restrict_comp _ _ _

theorem limitRestrict_id (i : principalOpen ψ f ≤ principalOpen ψ f) :
    limitRestrict c d g i = RingHom.id _ := restrict_id _

theorem limitRestrict_comp (i : principalOpen ψ h ≤ principalOpen ψ f)
    (j : principalOpen ψ k ≤ principalOpen ψ h) :
    (limitRestrict c d g j).comp (limitRestrict c d g i) = limitRestrict c d g (j.trans i) :=
  restrict_comp _ _ _

theorem stageRestrict_step (i : principalOpen ψ h ≤ principalOpen ψ f) {m n : ℕ} (e : m ≤ n) :
    (stageRestrict c d g i n).comp (localStep c d g f e) =
      (localStep c d g h e).comp (stageRestrict c d g i m) :=
  localStage_ext c d g f fun x => by
    rw [RingHom.comp_apply, localStep_apply, stageRestrict_apply, RingHom.comp_apply,
      stageRestrict_apply, localStep_apply]

theorem limitRestrict_into (i : principalOpen ψ h ≤ principalOpen ψ f) (n : ℕ) :
    (limitRestrict c d g i).comp (localInto c d g f n) =
      (localInto c d g h n).comp (stageRestrict c d g i n) :=
  localStage_ext c d g f fun x => by
    rw [RingHom.comp_apply, localInto_apply, limitRestrict_apply, RingHom.comp_apply,
      stageRestrict_apply, localInto_apply]

/-- Restriction commutes with the Kummer action on the localized levels. -/
theorem stageRestrict_action (i : principalOpen ψ h ≤ principalOpen ψ f) (n : ℕ)
    (t : Fin d → rootsOfUnity (q ^ n) 𝒪[Cyclo.C c]) (x : LocalStage c d g f n) :
    stageRestrict c d g i n (localStageAction c d g f n t x) =
      localStageAction c d g h n t (stageRestrict c d g i n x) := by
  suffices e : (stageRestrict c d g i n).comp (localStageAction c d g f n t).toAlgHom.toRingHom =
      (localStageAction c d g h n t).toAlgHom.toRingHom.comp (stageRestrict c d g i n) from
    DFunLike.congr_fun e x
  refine localStage_ext c d g f fun y => ?_
  change stageRestrict c d g i n (localStageAction c d g f n t _) =
    localStageAction c d g h n t (stageRestrict c d g i n _)
  rw [localStageAction_apply, stageRestrict_apply, stageRestrict_apply, localStageAction_apply]

/-- Restriction commutes with the Kummer action on the localized limit. -/
theorem limitRestrict_action (i : principalOpen ψ h ≤ principalOpen ψ f)
    (t : gamma q d 𝒪[Cyclo.C c]) (x : LocalLimit c d g f) :
    limitRestrict c d g i (localLimitAction c d g f t x) =
      localLimitAction c d g h t (limitRestrict c d g i x) := by
  suffices e : (limitRestrict c d g i).comp (localLimitAction c d g f t).toAlgHom.toRingHom =
      (localLimitAction c d g h t).toAlgHom.toRingHom.comp (limitRestrict c d g i) from
    DFunLike.congr_fun e x
  refine localLimit_ext c d g f fun y => ?_
  change limitRestrict c d g i (localLimitAction c d g f t _) =
    localLimitAction c d g h t (limitRestrict c d g i _)
  rw [localLimitAction_apply, limitRestrict_apply, limitRestrict_apply, localLimitAction_apply]

end Restrict

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj) (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
  {g h k : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj}

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "L(" f "," n ")" => LocalStage c (VerySmallFrame.d F) (VerySmallFrame.torus F) f n
local notation "μ" n:max => (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O)
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hV" => openFibre_noetherian c f
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Dᵥ" => ProEtale.analyticData (openFibre c f) hV

section Levels

/-- The structure map from the period model to the localized level. -/
@[expose] def modelBase (n : ℕ) : Model →+* L(f, n) :=
  (toLocalStage c F.d F.torus f n).comp (stageBase c F n)

theorem modelBase_apply (n : ℕ) (x : Model) :
    modelBase c F f n x = toLocalStage c F.d F.torus f n (stageBase c F n x) := rfl

/-- On `𝒪_C ⊗ E` the structure map is the structure map of the tower. -/
theorem modelBase_tensor (n : ℕ) (x : O ⊗[ℤ] E.obj) :
    modelBase c F f n (modelTensor c E x) =
      toLocalStage c F.d F.torus f n (stageMapS c F.d F.torus n x) :=
  congrArg (toLocalStage c F.d F.torus f n) (stageBase_function c F x n)

/-- The projection of the localized level to the affine generic fibre is given by the structure
map. -/
theorem localOver_map (n : ℕ) : (localOver c F f n).π =
    AdicSpace.comapOfPair (affinePair_sheafy c E) (localChart c F f n).sheaf
      (genericHom q (modelBase c F f n)) := by
  have e : (squareHom q (modelTensor c E f) (localBase c F f n) (affineModel_regular c E)).comp
      (rationalMap q (modelTensor c E f)) = genericHom q (modelBase c F f n) := by
    let e : AwayRing q (stageMapS c F.d F.torus n f) ≃+* L(f, n) := RingEquiv.refl _
    refine (squareHom_comp q (stageBase c F n) (modelTensor c E f) e (localBase c F f n)
      (affineModel_regular c E) (localBase_apply c F f n)).trans (genericPair_ext q fun x => ?_)
    rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, genericHom_apply, awayHom_apply,
      genericHom_apply]
    rfl
  exact (AdicSpace.comapOfPair_comp (affinePair_sheafy c E) (openFibre_sheafy c f)
    (localChart c F f n).sheaf (rationalMap q (modelTensor c E f)) _).symm.trans
      (congrArg (AdicSpace.comapOfPair (affinePair_sheafy c E) (localChart c F f n).sheaf) e)

variable {f}

/-- A morphism of localized levels over the affine generic fibre given by a map of integral models.
-/
@[expose] def overArrow {m n : ℕ} (u : L(f, m) →+* L(g, n))
    (e : ∀ x, u (modelBase c F f m x) = modelBase c F g n x) :
    localOver c F g n ⟶ localOver c F f m :=
  AnalyticEtale.homMk
    (show (AnalyticEtale.toAdic _).obj (localOver c F g n) ⟶
        (AnalyticEtale.toAdic _).obj (localOver c F f m) from
      AdicSpace.comapOfPair (localChart c F f m).sheaf (localChart c F g n).sheaf (genericHom q u))
    ((congrArg (_ ≫ ·) (localOver_map c F f m)).trans
      ((AdicSpace.comapOfPair_comp (affinePair_sheafy c E) (localChart c F f m).sheaf
        (localChart c F g n).sheaf _ _).symm.trans
          ((congrArg (AdicSpace.comapOfPair (affinePair_sheafy c E) (localChart c F g n).sheaf)
            ((genericHom_comp q _ _).symm.trans (genericHom_congr q (RingHom.ext e)))).trans
              (localOver_map c F g n).symm)))

theorem overArrow_map {m n : ℕ} (u : L(f, m) →+* L(g, n))
    (e : ∀ x, u (modelBase c F f m x) = modelBase c F g n x) :
    (AnalyticEtale.toAdic _).map (overArrow c F u e) =
      AdicSpace.comapOfPair (localChart c F f m).sheaf (localChart c F g n).sheaf
        (genericHom q u) := by rfl

theorem overArrow_id {n : ℕ} (u : L(f, n) →+* L(f, n))
    (e : ∀ x, u (modelBase c F f n x) = modelBase c F f n x) (hu : u = RingHom.id _) :
    overArrow c F u e = 𝟙 _ := by
  apply (AnalyticEtale.toAdic _).map_injective
  subst hu
  rw [overArrow_map, genericHom_id, CategoryTheory.Functor.map_id]
  exact AdicSpace.comapOfPair_id _ _

theorem overArrow_comp {l m n : ℕ} (u : L(f, l) →+* L(g, m)) (v : L(g, m) →+* L(h, n))
    (w : L(f, l) →+* L(h, n)) (hu : ∀ x, u (modelBase c F f l x) = modelBase c F g m x)
    (hv : ∀ x, v (modelBase c F g m x) = modelBase c F h n x)
    (hw : ∀ x, w (modelBase c F f l x) = modelBase c F h n x) (e : w = v.comp u) :
    overArrow c F w hw = overArrow c F v hv ≫ overArrow c F u hu := by
  apply (AnalyticEtale.toAdic _).map_injective
  subst e
  rw [Functor.map_comp, overArrow_map, overArrow_map, overArrow_map, genericHom_comp]
  exact AdicSpace.comapOfPair_comp _ (localChart c F g m).sheaf _ _ _

theorem localStep_model {m n : ℕ} (e : m ≤ n) (x : Model) :
    localStep c F.d F.torus f e (modelBase c F f m x) = modelBase c F f n x := by
  have e' := localStep_base c F f e (toAway q (modelTensor c E f) x)
  rwa [localBase_apply, localBase_apply] at e'

theorem localAction_model (n : ℕ) (t : μ n) (x : Model) :
    (localStageAction c F.d F.torus f n t).toAlgHom.toRingHom (modelBase c F f n x) =
      modelBase c F f n x := by
  have e' := localAction_base c F f n t (toAway q (modelTensor c E f) x)
  rwa [localBase_apply] at e'

theorem stageRestrict_model (i : principalOpen ψ g ≤ principalOpen ψ f) (n : ℕ) (x : Model) :
    stageRestrict c F.d F.torus i n (modelBase c F f n x) = modelBase c F g n x :=
  stageRestrict_apply c F.d F.torus i n _

end Levels

section Tower

/-- The localized tower at `f` as a tower of étale spaces over the affine generic fibre. -/
@[expose] def overTower : ℕᵒᵖ ⥤ AnalyticEtale (affineGeneric c E) where
  obj n := localOver c F f n.unop
  map a := overArrow c F (localStep c F.d F.torus f (leOfHom a.unop))
    (localStep_model c F (leOfHom a.unop))
  map_id n := overArrow_id c F _ _ (localStep_id c F.d F.torus f n.unop)
  map_comp a a' := overArrow_comp c F _ _ _ _ _ _
    (localStep_comp c F.d F.torus f (leOfHom a'.unop) (leOfHom a.unop)).symm

/-- The towers over the affine generic fibre and over the open `|f| = 1` have the same transition
maps of adic spaces. -/
theorem overTower_map {m n : ℕ} (a : m ⟶ n) :
    (AnalyticEtale.toAdic _).map ((overTower c F f).map a.op) =
      (AnalyticEtale.toAdic _).map ((localTower c F f).map a.op) := by
  exact (overArrow_map c F _ (localStep_model c F (leOfHom a))).trans (localArrow_map c F f _
    (localStep_base c F f (leOfHom a))).symm

theorem overTower_step (n : ℕ) :
    (Dₓ).transition ((overTower c F f).map (homOfLE n.le_succ).op) := by
  obtain ⟨h₁, h₂⟩ := localTower_step c F f n
  have e := overTower_map c F f (homOfLE n.le_succ)
  refine ⟨?_, (Data.covering_iff _ _).mpr ?_⟩
  · change AffinoidFiniteEtale ((AnalyticEtale.toAdic _).map _)
    rw [e]
    exact h₁
  · have h₃ := (Data.covering_iff _ _).mp h₂
    change Function.Surjective ((AnalyticEtale.toAdic _).map ((overTower c F f).map _)).hom.base
    rw [e]
    exact h₃

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The localized tower at an
arbitrary `f` as a pro-étale object over the affine generic fibre. -/
@[expose] def overObject : AnalyticProEtale (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E) :=
  ofTower Dₓ (overTower c F f) (sequence_transitions Dₓ _ (overTower_step c F f))

variable {f}

/-- Restriction from `D(f)` to `D(g)` on the towers. -/
@[expose] def overTowerRestrict (i : principalOpen ψ g ≤ principalOpen ψ f) :
    overTower c F g ⟶ overTower c F f where
  app n := overArrow c F (stageRestrict c F.d F.torus i n.unop) (stageRestrict_model c F i n.unop)
  naturality m n a := by
    have w (x : Model) : ((stageRestrict c F.d F.torus i m.unop).comp
        (localStep c F.d F.torus f (leOfHom a.unop))) (modelBase c F f n.unop x) =
          modelBase c F g m.unop x :=
      (congrArg (stageRestrict c F.d F.torus i m.unop)
        (localStep_model c F (leOfHom a.unop) x)).trans (stageRestrict_model c F i m.unop x)
    exact (overArrow_comp c F _ _ _ (stageRestrict_model c F i n.unop)
      (localStep_model c F (leOfHom a.unop)) w (stageRestrict_step c F.d F.torus i _)).symm.trans
        (overArrow_comp c F _ _ _ (localStep_model c F (leOfHom a.unop))
          (stageRestrict_model c F i m.unop) w rfl)

/-- The limit of the Kummer groups acts on the localized tower. -/
@[expose] def overTowerTwist (t : gamma q F.d O) : overTower c F f ⟶ overTower c F f where
  app n := overArrow c F (localStageAction c F.d F.torus f n.unop (t.val n.unop)).toAlgHom.toRingHom
    (localAction_model c F n.unop (t.val n.unop))
  naturality m n a := by
    let s := localStep c F.d F.torus f (leOfHom a.unop)
    have w (x : Model) : ((localStageAction c F.d F.torus f m.unop (t.val m.unop)).toAlgHom.toRingHom.comp
        s) (modelBase c F f n.unop x) = modelBase c F f m.unop x :=
      (congrArg (localStageAction c F.d F.torus f m.unop (t.val m.unop))
        (localStep_model c F (leOfHom a.unop) x)).trans (localAction_model c F m.unop _ x)
    exact (overArrow_comp c F _ _ _ (localAction_model c F n.unop (t.val n.unop))
      (localStep_model c F (leOfHom a.unop)) w
        (RingHom.ext fun x => localStageAction_step c F.d F.torus f t (leOfHom a.unop) x)).symm.trans
          (overArrow_comp c F _ _ _ (localStep_model c F (leOfHom a.unop))
            (localAction_model c F m.unop (t.val m.unop)) w rfl)

/-- Paper: BMS Proposition 9.14. Restriction from `D(f)` to `D(g)` on the localized pro-objects. -/
@[expose] def overRestrict (i : principalOpen ψ g ≤ principalOpen ψ f) :
    overObject c F g ⟶ overObject c F f := ObjectProperty.homMk (towerMap (overTowerRestrict c F i))

/-- The action of the limit of the Kummer groups on the localized pro-object. -/
@[expose] def overTwist (t : gamma q F.d O) : overObject c F f ⟶ overObject c F f :=
  ObjectProperty.homMk (towerMap (overTowerTwist c F t))

theorem overRestrict_id (i : principalOpen ψ f ≤ principalOpen ψ f) :
    overRestrict c F i = 𝟙 _ := by
  apply InducedCategory.hom_ext
  refine (towerMap_congr (NatTrans.ext (funext fun n => ?_))).trans (towerMap_id _)
  exact overArrow_id c F _ (stageRestrict_model c F i n.unop) (stageRestrict_id c F.d F.torus i n.unop)

theorem overRestrict_comp (i : principalOpen ψ g ≤ principalOpen ψ f)
    (j : principalOpen ψ h ≤ principalOpen ψ g) :
    overRestrict c F (j.trans i) = overRestrict c F j ≫ overRestrict c F i := by
  apply InducedCategory.hom_ext
  refine (towerMap_congr (NatTrans.ext (funext fun n => ?_))).trans (towerMap_comp _ _)
  exact overArrow_comp c F _ _ _ (stageRestrict_model c F i n.unop)
    (stageRestrict_model c F j n.unop) (stageRestrict_model c F (j.trans i) n.unop)
      (stageRestrict_comp c F.d F.torus i j n.unop).symm

/-- Restriction commutes with the Kummer action. -/
theorem overRestrict_twist (i : principalOpen ψ g ≤ principalOpen ψ f) (t : gamma q F.d O) :
    overTwist c F t ≫ overRestrict c F i = overRestrict c F i ≫ overTwist c F t := by
  apply InducedCategory.hom_ext
  refine (towerMap_comp _ _).symm.trans ((towerMap_congr (NatTrans.ext (funext fun n => ?_))).trans
    (towerMap_comp _ _))
  have w (x : Model) : ((stageRestrict c F.d F.torus i n.unop).comp
      (localStageAction c F.d F.torus f n.unop (t.val n.unop)).toAlgHom.toRingHom)
        (modelBase c F f n.unop x) = modelBase c F g n.unop x :=
    (congrArg (stageRestrict c F.d F.torus i n.unop) (localAction_model c F n.unop _ x)).trans
      (stageRestrict_model c F i n.unop x)
  have hr (y : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj) := localAction_model c F (f := y) n.unop (t.val n.unop)
  exact (overArrow_comp c F _ _ _ (stageRestrict_model c F i n.unop) (hr g) w
    (RingHom.ext fun x => stageRestrict_action c F.d F.torus i n.unop (t.val n.unop) x)).symm.trans
      (overArrow_comp c F _ _ _ (hr f) (stageRestrict_model c F i n.unop) w rfl)

end Tower

section Frame

/-- The inclusions of the localized levels in the levels of the frame commute with restriction. -/
theorem overArrow_inclusion (i : principalOpen ψ g ≤ principalOpen ψ f) (n : ℕ) :
    overArrow c F (stageRestrict c F.d F.torus i n) (stageRestrict_model c F i n) ≫
      overInclusion c F f n = overInclusion c F g n := by
  apply (AnalyticEtale.toAdic _).map_injective
  have e : (genericHom q (stageRestrict c F.d F.torus i n)).comp
      (awayHom q (frameFunction c F f n) (localEquiv c F f n)) =
        awayHom q (frameFunction c F g n) (localEquiv c F g n) := genericPair_ext q fun x => by
    obtain ⟨x, rfl⟩ := (frameEquiv c F n).surjective x
    rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, awayHom_apply, genericHom_apply, awayHom_apply,
      localEquiv_apply, localEquiv_apply, stageRestrict_apply]
  have e' := (AdicSpace.comapOfPair_comp (levelChart c F n).sheaf (localChart c F f n).sheaf
    (localChart c F g n).sheaf (awayHom q (frameFunction c F f n) (localEquiv c F f n))
      (genericHom q (stageRestrict c F.d F.torus i n))).symm.trans
    (congrArg (AdicSpace.comapOfPair (levelChart c F n).sheaf (localChart c F g n).sheaf) e)
  refine ((AnalyticEtale.toAdic _).map_comp _ _).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (AnalyticEtale.toAdic _).map (frameModelIso c F n).inv) e')

/-- The projections of the localized levels to the tower of the frame. -/
@[expose] def overTowerFrame : overTower c F f ⟶ frameTower c F where
  app n := overInclusion c F f n.unop
  naturality m n a := by
    apply (AnalyticEtale.toAdic _).map_injective
    have e := towerInclusion_step c F f (leOfHom a.unop)
    refine ((AnalyticEtale.toAdic _).map_comp _ _).trans (Eq.trans ?_
      ((AnalyticEtale.toAdic _).map_comp _ _).symm)
    exact (congrArg (· ≫ towerInclusion c F f n.unop) (overTower_map c F f a.unop)).trans e

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The projection of the localized pro-object to the
pro-object of the frame. On every level it is the projection in the fibre product with the open
`|f| = 1`. -/
@[expose] def overToFrame : overObject c F f ⟶ frameObject c F :=
  ObjectProperty.homMk (towerMap (overTowerFrame c F f))

theorem overToFrame_restrict (i : principalOpen ψ g ≤ principalOpen ψ f) :
    overRestrict c F i ≫ overToFrame c F f = overToFrame c F g := by
  apply InducedCategory.hom_ext
  refine (towerMap_comp _ _).symm.trans (towerMap_congr (NatTrans.ext (funext fun n => ?_)))
  exact overArrow_inclusion c F f i n.unop

end Frame

section Functor

local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))

theorem equation_le {b V : BasisOpens 𝓑} (i : V ⟶ b) :
    principalOpen ψ (equation c V) ≤ principalOpen ψ (equation c b) := by
  rw [equation_open, equation_open]
  exact basis_le i

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The localized pro-objects form
a functor from the poset of principal formal opens to the pro-étale site of the affine generic
fibre. -/
@[expose] def overObjects : BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E) where
  obj b := overObject c F (equation c b)
  map i := overRestrict c F (equation_le c i)
  map_id _ := overRestrict_id c F _
  map_comp i j := overRestrict_comp c F (equation_le c j) (equation_le c i)

/-- The Kummer action on the functor of localized pro-objects. -/
@[expose] def overObjectsTwist (t : gamma q F.d O) : overObjects c F ⟶ overObjects c F where
  app _ := overTwist c F t
  naturality _ _ i := (overRestrict_twist c F (equation_le c i) t).symm

end Functor

end Masullo.Foundations.PrismaticSite.LocalizedTower
