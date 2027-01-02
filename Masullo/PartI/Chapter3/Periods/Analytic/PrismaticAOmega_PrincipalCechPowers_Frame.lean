module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Powers

/-!
# The localized Čech powers as restrictions of the powers of the fixed frame

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5 and Proposition 9.14. Let `F` be a very small frame
of `E`. The Čech powers `cechObject c F f k` of the localized tower are compared with the powers of
the tower of the frame, which form the nerve `frameNerve c F`.

* `towerPullback`: a levelwise fibre product with a subobject of the base is a fibre product of
  pro-objects.
* `objectSquare`: `overObject c F f` is the restriction of `frameObject c F` to the open `|f| = 1`.
* `framePower`, `frameSelect`: the powers of the frame and the simplicial operators of its nerve.
* `cechFrame`, `cechSquare`, `levelSquare`: the localized powers are the restrictions of the powers
  of the frame, on the pro-objects and on every finite level.
* `cechFrame_map`, `cechFrameDiagram`, `cechDiagram_square`: the comparison is compatible with every
  simplicial operator and every inclusion of principal opens, also for the empty open.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber TopologicalSpace
open Masullo.ADI.Scholze
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric
open scoped TensorProduct NormedField Valued

section Towers

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C]

/-- A tower that is on every level the fibre product with a subobject `U` of a terminal object is the
fibre product of pro-objects. -/
theorem towerPullback {V V' : ℕᵒᵖ ⥤ C} (m : V ⟶ V') {U T : C} (hT : IsTerminal T) (u : U ⟶ T)
    [Mono u] (e : ∀ n, V.obj n ⟶ U) (h : ∀ n, IsPullback (e n) (m.app n) u (hT.from _))
    (x : Pro.ofDiagram V ⟶ (constPro C).obj U) (y : Pro.ofDiagram V' ⟶ (constPro C).obj T) :
    IsPullback x (towerMap m) ((constPro C).map u) y := by
  have ht : IsTerminal ((constPro C).obj T) := hT.isTerminalObj (constPro C) T
  have hu {W : Pro C} (v w : W ⟶ (constPro C).obj U) : v = w :=
    (cancel_mono ((constPro C).map u)).mp (ht.hom_ext _ _)
  have hc (n : ℕᵒᵖ) := (h n).map (constPro C)
  have hm (n : ℕᵒᵖ) := towerMap_represents m n
  refine IsPullback.mk' (ht.hom_ext _ _) (fun W v w _ h₂ => ?_) fun W v w _ => ?_
  · refine (sequenceStages V).lim.hom_ext fun n => (hc n).hom_ext (hu _ _) ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (v ≫ ·) (hm n)).symm.trans (Eq.trans ?_ (congrArg (w ≫ ·) (hm n)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))
  · let l (n : ℕᵒᵖ) : W ⟶ (constPro C).obj (V.obj n) :=
      (hc n).lift v (w ≫ (sequenceStages V').π.app n) (ht.hom_ext _ _)
    have hl (n : ℕᵒᵖ) : l n ≫ (constPro C).map (m.app n) = w ≫ (sequenceStages V').π.app n :=
      (hc n).lift_snd _ _ _
    let s : Cone ((sequenceStages V).F ⋙ constPro C) := Cone.mk W
      { app := l
        naturality := fun i j a => (Category.id_comp _).trans ((hc j).hom_ext (hu _ _) (by
          have w' := (Cone.mk _ (sequenceStages V').π).w a
          refine (hl j).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          refine (congrArg (w ≫ ·) w').symm.trans ((Category.assoc _ _ _).symm.trans ?_)
          refine (congrArg (· ≫ (constPro C).map (V'.map a)) (hl i)).symm.trans ?_
          refine (Category.assoc _ _ _).trans (congrArg (l i ≫ ·) ?_)
          exact ((constPro C).map_comp _ _).symm.trans
            ((congrArg (constPro C).map (m.naturality a)).symm.trans ((constPro C).map_comp _ _)))) }
    refine ⟨(sequenceStages V).lim.lift s, hu _ _, (sequenceStages V').lim.hom_ext fun n => ?_⟩
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hm n)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((sequenceStages V).lim.fac s n)).trans (hl n))

end Towers

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "Xₐ" => affineGeneric c E
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance frameLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Object

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

theorem openBase_mono : Mono ((AnalyticEtale.baseIsTerminal hX).from (openObject c f)) :=
  ⟨fun v w _ => (constPro _).map_injective
    (congrArg (objects Dₓ).ι.map (proOpen_unique c ((ν_X Xₐ hX).map v) ((ν_X Xₐ hX).map w)))⟩

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The localized pro-object is the
restriction of the pro-object of the frame to the open `|f| = 1`. -/
theorem objectSquare : IsPullback (overToOpen c F f) (overToFrame c F f) (openToBase c f)
    (frameCover c F) := by
  have := openBase_mono c f
  exact IsPullback.of_map (objects Dₓ).ι (proTerminal c |>.hom_ext _ _)
    (towerPullback (overTowerFrame c F f) (AnalyticEtale.baseIsTerminal hX) _
      (fun n => overProjection c F f n.unop) (fun n => towerSquare_over c F f n.unop) _ _)

end Object

section Fixed

/-- The underlying pro-étale object of the power of the frame with `k + 1` factors. It is the object
of degree `k` of the nerve `frameNerve c F`. -/
@[expose] def framePower (k : ℕ) : AnalyticProEtale (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E) := (frameFibrePowers c F k).Z

/-- The projections of the power of the frame to its factors. -/
@[expose] def framePowerProj (k : ℕ) (t : Fin (k+1)) : framePower c F k ⟶ frameObject c F :=
  (frameFibrePowers c F k).proj t

theorem framePowerProj_power (k : ℕ) : IsPower (framePowerProj c F k) :=
  (frameFibrePowers c F k).power

/-- The map between powers of the frame given by a map of the sets of factors. For monotone maps it
is the simplicial operator of `frameNerve c F`. -/
@[expose] def frameSelect {k l : ℕ} (σ : Fin (k+1) → Fin (l+1)) : framePower c F l ⟶ framePower c F k :=
  (frameFibrePowers c F k).select (frameFibrePowers c F l) σ

theorem frameSelect_proj {k l : ℕ} (σ : Fin (k+1) → Fin (l+1)) (t : Fin (k+1)) :
    frameSelect c F σ ≫ framePowerProj c F k t = framePowerProj c F l (σ t) :=
  PowerPresentation.select_proj _ _ σ t

theorem frameNerve_map {n m : SimplexCategoryᵒᵖ} (σ : n ⟶ m) :
    (frameNerve c F).map σ = frameSelect c F σ.unop.toOrderHom := rfl

end Fixed

section Powers

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

/-- The projection from the Čech power at `f` to the power of the frame with the same number of
factors. -/
@[expose] def cechFrame (k : ℕ) : cechObject c F f k ⟶ framePower c F k :=
  powerLift (framePowerProj_power c F k) fun t => cechProj c F f k t ≫ overToFrame c F f

theorem cechFrame_proj (k : ℕ) (t : Fin (k+1)) :
    cechFrame c F f k ≫ framePowerProj c F k t = cechProj c F f k t ≫ overToFrame c F f :=
  powerLift_proj _ _ t

theorem overToFrame_represents : (sequenceStages (overTower c F f)).Represents
    (sequenceStages (frameTower c F)) (overToFrame c F f).hom (overTowerFrame c F f) :=
  towerMap_represents _

/-- The projection to the power of the frame on the finite levels. -/
@[expose] def cechFrameStages (k : ℕ) : (overPowers c F f k).W.F ⟶ (frameFibrePowers c F k).W.F :=
  intoStages (frameFibrePowers c F k) (overPowers c F f k).W fun t =>
    (overPowers c F f k).leg t ≫ overTowerFrame c F f

theorem cechFrame_represents (k : ℕ) : (overPowers c F f k).W.Represents (frameFibrePowers c F k).W
    (cechFrame c F f k).hom (cechFrameStages c F f k) :=
  into_represents _ _ _ _ fun t =>
    represents_comp ((overPowers c F f k).represents t) (overToFrame_represents c F f)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5 and Proposition 9.14. The Čech power of the
localized tower at `f` is the restriction of the Čech power of the fixed frame to the open
`|f| = 1`. -/
theorem cechSquare (k : ℕ) : IsPullback (cechToOpen c F f k) (cechFrame c F f k) (openToBase c f)
    (frameFibrePowers c F k).g := by
  have := openToBase_mono c f
  exact powerSquare (objectSquare c F f) (frameFibrePowers c F k).power (cechProj_power c F f k)
    (cechFrame_proj c F f k) (fun _ => (proTerminal c).hom_ext _ _) (cechToOpen_proj c F f k)

/-- The projection of a finite level of the Čech power to the open `|f| = 1`. -/
@[expose] def levelToOpen (k : ℕ) (i : ℕᵒᵖ) : (overPowers c F f k).W.F.obj i ⟶ openObject c f :=
  ((overPowers c F f k).leg 0).app i ≫ overProjection c F f i.unop

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The finite levels of the Čech power at `f` are
the restrictions of the finite levels of the power of the frame. -/
theorem levelSquare (k : ℕ) (i : ℕᵒᵖ) : IsPullback (levelToOpen c F f k i)
    ((cechFrameStages c F f k).app i) ((AnalyticEtale.baseIsTerminal hX).from (openObject c f))
      ((frameFibrePowers c F k).b.app i) := by
  have := openBase_mono c f
  exact powerSquare (towerSquare_over c F f i.unop) ((frameFibrePowers c F k).finitePower i)
    ((overPowers c F f k).finitePower i) (intoStage_leg _ _ _ i)
    (fun _ => (AnalyticEtale.baseIsTerminal hX).hom_ext _ _)
    fun _ => (cancel_mono ((AnalyticEtale.baseIsTerminal hX).from (openObject c f))).mp
      ((AnalyticEtale.baseIsTerminal hX).hom_ext _ _)

end Powers

section Natural

variable {f g : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj} {k l : ℕ}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. The comparison with the powers of the frame is
compatible with restriction from `D(f)` to `D(g)` and with every selection of factors. -/
theorem cechFrame_map (i : principalOpen ψ g ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1)) :
    cechMap c F i σ ≫ cechFrame c F f k =
      cechFrame c F g l ≫ frameSelect c F σ :=
  (framePowerProj_power c F k).ext fun t => by
    rw [Category.assoc, cechFrame_proj, ← Category.assoc, cechMap_proj, Category.assoc,
      overToFrame_restrict, Category.assoc, frameSelect_proj, cechFrame_proj]

end Natural

section Diagram

/-- The comparison of the diagram of the localized Čech powers with the nerve of the fixed frame. -/
@[expose] def cechFrameDiagram : cechDiagram c F ⟶ CategoryTheory.Prod.snd _ _ ⋙ frameNerve c F where
  app x := cechFrame c F (equation c x.1) x.2.unop.len
  naturality _ _ a := cechFrame_map c F (equation_le c a.1) a.2.unop.toOrderHom

/-- The constant diagram on the affine generic fibre. -/
@[expose] def baseDiagram : BasisOpens 𝓑 × SimplexCategoryᵒᵖ ⥤ AnalyticProEtale (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E) :=
  (Functor.const _).obj ((ν_X Xₐ hX).obj (AnalyticEtale.base hX))

/-- The inclusions of the opens `|f| = 1` in the affine generic fibre, for all principal opens and
all simplicial degrees. -/
@[expose] def opensToBase : CategoryTheory.Prod.fst _ _ ⋙ chosenProDiagram c E ⟶ baseDiagram c (E := E) where
  app x := openToBase c (equation c x.1)
  naturality _ _ _ := (proTerminal c).hom_ext _ _

/-- The augmentation of the nerve of the frame to the affine generic fibre. -/
@[expose] def nerveToBase : CategoryTheory.Prod.snd (BasisOpens 𝓑) _ ⋙ frameNerve c F ⟶ baseDiagram c (E := E) where
  app x := (frameFibrePowers c F x.2.unop.len).g
  naturality _ _ _ := (proTerminal c).hom_ext _ _

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14. The diagram of the
localized Čech powers is the restriction of the nerve of the fixed frame to the diagram of the opens
`|f| = 1`. The square is cartesian in the category of diagrams over the product of the poset of
principal formal opens and the simplex category. Thus the identification respects every simplicial
operator and every inclusion of principal opens, including those from the empty open. -/
theorem cechDiagram_square : IsPullback (cechAugmentation c F) (cechFrameDiagram c F)
    (opensToBase c) (nerveToBase c F) :=
  IsPullback.of_forall_isPullback_app fun x => cechSquare c F (equation c x.1) x.2.unop.len

end Diagram

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
