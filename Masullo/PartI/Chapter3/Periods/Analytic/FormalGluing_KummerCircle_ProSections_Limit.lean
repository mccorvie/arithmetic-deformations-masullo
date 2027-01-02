module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_ProSections_Shift
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison

/-!
# Towers of affinoids on the pro-étale site

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. A tower of quasi-compact stages
satisfies the conditions needed to compute the cohomology of its limit as a filtered colimit.
Sections of the inverse image of an étale sheaf are the filtered colimit of the sections at the
stages, and inverse images of injective sheaves are acyclic.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf
open Masullo.Complete.BettiLattices.ProperBeta
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
open Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Tower
variable {C : Type 1} [Category.{0} C] {I : Type} [SmallCategory I] [IsCofiltered I] (T : I ⥤ C)

/-- The presentation of a pro-object by its defining diagram. -/
@[expose] def towerStages : Stages (Pro.ofDiagram T) I where
  F := T
  π := { app := Pro.π T
         naturality := fun _ _ f ↦ (Category.id_comp _).trans
          (congrArg Quiver.Hom.op (colimit.w (T.op ⋙ Ind.yoneda) f.op)).symm }
  lim := isLimitOfCoconeLeftOpOfCone _ (colimit.isColimit (T.op ⋙ Ind.yoneda))

end Tower

section Sections
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "P" => Functor.sheafPullback (ν S) Ab₁ (EtaleSite S) (ProEtaleSite S)
local notation "adj" => Functor.sheafAdjunctionContinuous (ν S) Ab₁ (EtaleSite S) (ProEtaleSite S)
local notation "adj'" =>
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (ν S) Ab₁ (EtaleSite S)
    (ProEtaleSite S)

variable (F : Sheaf (EtaleSite S) Ab₁)

private def constructed : (P).obj F ≅ (presheafToSheaf (ProEtaleSite S) Ab₁).obj
    (stagePresheaf S F) :=
  (Adjunction.leftAdjointUniq (adj) (adj')).app F

private theorem unit_constructed (V : C) :
    unitAt (EtaleSite S) (ProEtaleSite S) (ν S) F V ≫
        (constructed S F).hom.hom.app (op ((ν S).obj V)) =
      ((ν S).op.lanUnit.app F.obj).app (op V) ≫
        (toSheafify (ProEtaleSite S) (stagePresheaf S F)).app (op ((ν S).obj V)) := by
  have h₁ : ((adj).unit.app F ≫ ((ν S).sheafPushforwardContinuous Ab₁ (EtaleSite S)
      (ProEtaleSite S)).map (constructed S F).hom) = (adj').unit.app F :=
    Adjunction.unit_leftAdjointUniq_hom_app (adj) (adj') F
  have h₂ : (sheafToPresheaf (EtaleSite S) Ab₁).map ((adj').unit.app F) =
      (((ν S).op.lanAdjunction Ab₁).comp
        (sheafificationAdjunction (ProEtaleSite S) Ab₁)).unit.app F.obj := by
    unfold Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    erw [Adjunction.map_restrictFullyFaithful_unit_app]
    simp only [Iso.refl_hom, NatTrans.id_app]
    exact Category.comp_id _
  refine (congrArg (fun k ↦ k.hom.app (op V)) h₁).trans
    ((congrArg (fun k ↦ k.app (op V)) h₂).trans ?_)
  rw [Adjunction.comp_unit_app, Functor.lanAdjunction_unit]
  rfl

private theorem stage_constructed {U : D} {V : C} (u : U ⟶ (ν S).obj V) :
    (unitAt (EtaleSite S) (ProEtaleSite S) (ν S) F V ≫ ((P).obj F).obj.map u.op) ≫
        (constructed S F).hom.hom.app (op U) =
      fromStage S F u ≫ (toSheafify (ProEtaleSite S) (stagePresheaf S F)).app (op U) := by
  have h := (constructed S F).hom.hom.naturality u.op
  have h' := (toSheafify (ProEtaleSite S) (stagePresheaf S F)).naturality u.op
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (unit_constructed S F V)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h'.symm).trans ?_)
  exact (Category.assoc _ _ _).symm

private theorem element_ext {M : Ab₁} {f g : ℤ₁ ⟶ M}
    (h : AddCommGrpCat.uliftZMultiplesAddEquiv M f = AddCommGrpCat.uliftZMultiplesAddEquiv M g) :
    f = g :=
  (AddCommGrpCat.uliftZMultiplesAddEquiv M).injective h

private theorem element_comp {M N : Ab₁} (f : ℤ₁ ⟶ M) (g : M ⟶ N) :
    AddCommGrpCat.uliftZMultiplesAddEquiv N (f ≫ g) =
      g (AddCommGrpCat.uliftZMultiplesAddEquiv M f) := rfl

variable {T : ℕᵒᵖ ⥤ C} {U : (objects S).FullSubcategory}

private theorem forget_filtered : PreservesFilteredColimitsOfSize.{0, 0} (forget Ab₁) :=
  preservesFilteredColimitsOfSize_of_univLE.{1, 1, 0, 0} _

private theorem lift_stage (G : Geometry S) (A : Stages U.obj ℕᵒᵖ)
    (hU : (ProEtaleSite S).IsQuasiCompactObject U)
    (s : ℤ₁ ⟶ ((P).obj F).obj.obj (op U)) :
    ∃ (m : ℕ) (t : ℤ₁ ⟶ F.obj.obj (op (A.F.obj (op m)))),
      (t ≫ unitAt (EtaleSite S) (ProEtaleSite S) (ν S) F _) ≫
        ((P).obj F).obj.map (leg S A (op m)).op = s := by
  let η := (toSheafify (ProEtaleSite S) (stagePresheaf S F)).app (op U)
  have hη : IsIso η := qc_isIso S F G hU
  let e := (constructed S F).hom.hom.app (op U)
  have he : IsIso e := inferInstance
  let s₁ := AddCommGrpCat.uliftZMultiplesAddEquiv _ s
  obtain ⟨s₂, hs₂⟩ := (ConcreteCategory.bijective_of_isIso η).2 (e s₁)
  have := forget_filtered
  obtain ⟨i, t, ht⟩ := Concrete.isColimit_exists_rep _ (stageColimit S A F) s₂
  refine ⟨i.unop.unop, (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm t, ?_⟩
  apply element_ext
  apply (ConcreteCategory.bijective_of_isIso e).1
  refine Eq.trans ?_ hs₂
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (stage_constructed S F (leg S A i.unop)) t).trans
    (congrArg η ht))
  refine congrArg e ?_
  exact congrArg (fun k ↦ ((P).obj F).obj.map (leg S A i.unop).op
    (unitAt (EtaleSite S) (ProEtaleSite S) (ν S) F _ k))
      ((AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply t)

private theorem vanish_stage (G : Geometry S) (A : Stages U.obj ℕᵒᵖ)
    (m : ℕ) (t : ℤ₁ ⟶ F.obj.obj (op (A.F.obj (op m))))
    (h : (t ≫ unitAt (EtaleSite S) (ProEtaleSite S) (ν S) F _) ≫
        ((P).obj F).obj.map (leg S A (op m)).op = 0) :
    ∃ (m' : ℕ) (h : m ≤ m'), t ≫ F.obj.map (step A.F h).op = 0 := by
  let t₁ := AddCommGrpCat.uliftZMultiplesAddEquiv _ t
  let e := (constructed S F).hom.hom.app (op U)
  have h₁ : ((P).obj F).obj.map (leg S A (op m)).op
      (unitAt (EtaleSite S) (ProEtaleSite S) (ν S) F _ t₁) = 0 :=
    (congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _) h).trans (map_zero _)
  have h₂ : fromStage S F (leg S A (op m)) t₁ = 0 := by
    apply toSheafify_injective S F G U
    refine (ConcreteCategory.congr_hom (stage_constructed S F (leg S A (op m))) t₁).symm.trans ?_
    exact (congrArg e h₁).trans ((map_zero e.hom).trans (map_zero _).symm)
  have := forget_filtered
  obtain ⟨k, f, g, hk⟩ := Concrete.isColimit_exists_of_rep_eq _ (stageColimit S A F)
    (i := op (op m)) (j := op (op m)) t₁ 0 (h₂.trans (map_zero _).symm)
  refine ⟨k.unop.unop, leOfHom f.unop.unop, element_ext (Eq.trans ?_ (map_zero _).symm)⟩
  exact hk.trans (map_zero _)

private def sectionsEquiv (M : Sheaf (ProEtaleSite S) Ab₁) :
    (freeOn (ProEtaleSite S) U ⟶ M) ≃+ M.obj.obj (op U) :=
  (AddEquiv.ofBijective (AddMonoidHom.mk' (fun f : freeOn (ProEtaleSite S) U ⟶ M ↦
      freeSection (ProEtaleSite S) U ≫ f.hom.app (op U)) fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
    (freeSection_bijective (ProEtaleSite S) U M)).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _)

private def corepresentation : (sheafSections (ProEtaleSite S) Ab₁).obj (op U) ≅
    preadditiveCoyoneda.obj (op (freeOn (ProEtaleSite S) U)) :=
  (NatIso.ofComponents (fun M ↦ (sectionsEquiv S M).toAddCommGrpIso) fun f ↦ by
    ext x
    rfl).symm

private theorem extension_vanish [Injective F]
    (h : ∀ q : ℕ, 0 < q → IsZero ((((sheafSections (ProEtaleSite S) Ab₁).obj (op U)).rightDerived
      q).obj ((inverseImage S).obj F))) (n : ℕ) :
    Subsingleton (Ext.{2} (freeOn (ProEtaleSite S) U) ((P).obj F) (n + 1)) := by
  have := sheaves_enoughInjectives (ProEtaleSite S)
  let i : (P).obj F ≅ (inverseImage S).obj F :=
    (Adjunction.leftAdjointUniq (adj) (adjunction S)).app F
  let G := (sheafSections (ProEtaleSite S) Ab₁).obj (op U)
  have h₁ : IsZero ((G.rightDerived (n + 1)).obj ((P).obj F)) :=
    (h (n + 1) n.succ_pos).of_iso ((G.rightDerived (n + 1)).mapIso i)
  obtain ⟨e⟩ := ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived
    G (freeOn (ProEtaleSite S) U) (corepresentation S) (n + 1)
  have h₂ := AddCommGrpCat.subsingleton_of_isZero (h₁.of_iso (e.app _))
  have h₃ : Subsingleton (Ext.{1} (freeOn (ProEtaleSite S) U) ((P).obj F) (n + 1)) := h₂
  exact Ext.chgUniv.{1}.injective.subsingleton

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. A sequence presenting a
quasi-compact object of the pro-étale site computes its cohomology, if inverse images of injective
étale sheaves have no higher cohomology over the object. -/
theorem isStageLimit_of_acyclic (G : Geometry S) (A : Stages U.obj ℕᵒᵖ)
    (hU : (ProEtaleSite S).IsQuasiCompactObject U)
    (h : ∀ F : Sheaf (EtaleSite S) Ab₁, Injective F → ∀ q : ℕ, 0 < q →
      IsZero ((((sheafSections (ProEtaleSite S) Ab₁).obj (op U)).rightDerived q).obj
        ((inverseImage S).obj F))) :
    IsStageLimit (EtaleSite S) (ProEtaleSite S) (ν S) A.F fun m ↦ leg S A (op m) where
  comp h := leg_comp S A (homOfLE h).op
  lift F := lift_stage S F G A hU
  vanish F := vanish_stage S F G A
  acyclic F hF := extension_vanish S F (h F hF)

end Sections

section Analytic
open _root_.TauCeti Masullo.Foundations.PrismaticSite.AnalyticSite

variable {X : AdicSpace.{0}}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The object of the analytic pro-étale site presented
by a tower of finite étale surjections. -/
@[expose] def proTower (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f)) : AnalyticProEtale X hX :=
  ofTower (analyticData X hX) T hT

/-- The projection from the limit of a tower to one of its stages. -/
@[expose] def proLeg (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    (m : ℕ) : proTower hX T hT ⟶ (ν_X X hX).obj (T.obj (op m)) :=
  leg (analyticData X hX) (U := ofTower (analyticData X hX) T hT) (towerStages T) (op m)

theorem proLeg_step (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    {m m' : ℕ} (h : m ≤ m') :
    proLeg hX T hT m' ≫ (ν_X X hX).map (step T h) = proLeg hX T hT m :=
  leg_comp (analyticData X hX) (U := ofTower (analyticData X hX) T hT) (towerStages T)
    (homOfLE h).op

private theorem limit_etaleSite (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    (hA : ∀ m : ℕ, T.obj (op m) ∈ affinoids X) :
    letI := AnalyticEtale.finiteLimits hX
    IsStageLimit (EtaleSite (analyticData X hX)) (ProEtaleSite (analyticData X hX))
      (ν (analyticData X hX)) T (proLeg hX T hT) := by
  let := AnalyticEtale.finiteLimits hX
  let S := analyticData X hX
  let U := ofTower S T hT
  have hc : U ∈ charts S (affinoids X) :=
    ⟨ℕᵒᵖ, inferInstance, inferInstance, towerStages T, hT, fun i ↦ hA i.unop⟩
  exact isStageLimit_of_acyclic S (U := U) (analyticGeometry X hX) (towerStages T)
    (chart_qc S (analyticGeometry X hX) (analytic_charts X hX) hc)
    fun F _ q hq ↦ affinoid_vanishing X hX F U q hq hc

private theorem limit_of_eq {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {J J' : GrothendieckTopology C} (K : GrothendieckTopology D) (ν : C ⥤ D) [ν.IsContinuous J K]
    [ν.IsContinuous J' K] [PreservesFiniteLimits ν] [HasFiniteLimits C] {T : ℕᵒᵖ ⥤ C} {U : D}
    {u : ∀ m, U ⟶ ν.obj (T.obj (op m))} (e : J = J') (h : IsStageLimit J K ν T u) :
    IsStageLimit J' K ν T u := by
  subst e
  exact h

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. A tower of strongly
noetherian affinoids on the analytic étale site with finite étale surjective transitions computes
the cohomology of its limit on the analytic pro-étale site. -/
theorem proTower_isStageLimit (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    (hA : ∀ m : ℕ, T.obj (op m) ∈ affinoids X) :
    letI := AnalyticEtale.finiteLimits hX
    IsStageLimit (AnalyticEtale.topology X) (analyticTopology X hX) (ν_X X hX) T
      (proLeg hX T hT) := by
  let := AnalyticEtale.finiteLimits hX
  have : (ν_X X hX).IsContinuous (EtaleSite (analyticData X hX)) (analyticTopology X hX) :=
    νContinuous (analyticData X hX)
  exact limit_of_eq _ _ (analyticEtaleSite_eq X hX) (limit_etaleSite hX T hT hA)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. The map from the étale
cohomology of a stage of a tower to the pro-étale cohomology of its limit, with constant
coefficients. It is the pullback along the projection of sites on the slice over the stage,
followed by restriction along the projection from the limit. -/
@[expose] def stageToPro (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    (m n : ℕ) (A : Ab₁) :
    Sheaf.H.{2} ((constantSheaf ((AnalyticEtale.topology X).over (T.obj (op m))) Ab₁).obj A) n →+
      Sheaf.H.{2} ((constantSheaf ((analyticTopology X hX).over (proTower hX T hT)) Ab₁).obj A) n :=
  letI := AnalyticEtale.finiteLimits hX
  pullOver (AnalyticEtale.topology X) (analyticTopology X hX) (ν_X X hX) (proLeg hX T hT m) n A

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. The maps from the stages
to the limit are compatible with restriction between the stages. -/
theorem stageToPro_restrict (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    {m m' : ℕ} (h : m ≤ m') (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf ((AnalyticEtale.topology X).over (T.obj (op m))) Ab₁).obj A)
      n) :
    stageToPro hX T hT m' n A (restrictH.{2} ((AnalyticEtale.topology X).over (T.obj (op m')))
        ((AnalyticEtale.topology X).over (T.obj (op m))) (Over.map (T.map (homOfLE h).op)) n A x) =
      stageToPro hX T hT m n A x :=
  letI := AnalyticEtale.finiteLimits hX
  pullOver_restrictOver A n (step T h) (proLeg hX T hT m') (proLeg hX T hT m)
    (proLeg_step hX T hT h) x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. In every degree a class on
the limit of a tower of affinoids comes from a stage. -/
theorem stageToPro_surjective (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    (hA : ∀ m : ℕ, T.obj (op m) ∈ affinoids X) (n : ℕ) (A : Ab₁)
    (y : Sheaf.H.{2} ((constantSheaf ((analyticTopology X hX).over (proTower hX T hT)) Ab₁).obj A)
      n) : ∃ (m : ℕ) (x : _), stageToPro hX T hT m n A x = y :=
  letI := AnalyticEtale.finiteLimits hX
  (proTower_isStageLimit hX T hT hA).pullOver_surjective A n y

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. In every degree a class at a
stage which vanishes on the limit of a tower of affinoids vanishes at a later stage. -/
theorem stageToPro_eq_zero (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    (hA : ∀ m : ℕ, T.obj (op m) ∈ affinoids X) (m n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf ((AnalyticEtale.topology X).over (T.obj (op m))) Ab₁).obj A)
      n) (hx : stageToPro hX T hT m n A x = 0) :
    ∃ (m' : ℕ) (h : m ≤ m'),
      restrictH.{2} ((AnalyticEtale.topology X).over (T.obj (op m')))
        ((AnalyticEtale.topology X).over (T.obj (op m))) (Over.map (T.map (homOfLE h).op)) n A x =
          0 :=
  letI := AnalyticEtale.finiteLimits hX
  (proTower_isStageLimit hX T hT hA).pullOver_eq_zero A n m x hx

/-- The maps from the stages to the limit are natural in the coefficients. -/
theorem stageToPro_naturality (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    (m n : ℕ) {A B : Ab₁} (f : A ⟶ B)
    (x : Sheaf.H.{2} ((constantSheaf ((AnalyticEtale.topology X).over (T.obj (op m))) Ab₁).obj A)
      n) :
    stageToPro hX T hT m n B (Sheaf.H.map.{2} ((constantSheaf _ Ab₁).map f) n x) =
      Sheaf.H.map.{2} ((constantSheaf _ Ab₁).map f) n (stageToPro hX T hT m n A x) :=
  letI := AnalyticEtale.finiteLimits hX
  pullOver_naturality _ _ _ _ n f x

/-- The maps from the stages to the limit fix the classes of the coefficient group. -/
theorem stageToPro_constantClass (hX : X.IsLocallyNoetherianAnalytic) (T : ℕᵒᵖ ⥤ AnalyticEtale X)
    (hT : ∀ {i j} (f : i ⟶ j), (analyticData X hX).transition (T.map f))
    (m : ℕ) (A : Ab₁) (a : A) :
    stageToPro hX T hT m 0 A
        (constantClass.{2} ((AnalyticEtale.topology X).over (T.obj (op m))) A a) =
      constantClass.{2} ((analyticTopology X hX).over (proTower hX T hT)) A a :=
  letI := AnalyticEtale.finiteLimits hX
  pullOver_constantClass _ _ _ _ A a

end Analytic
end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
