module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Tables
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Evaluation

/-!
# Completed sections on the coordinate powers

Paper: Complete Theorem I.3.5.3.1, p. 102. The map induced by an
enlargement intertwines the completed pullbacks, the structural
points of the model and evaluation at every tuple.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open FixedCech IntegralQPeriod
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
    {X : C} {Y : (objects S).FullSubcategory} {f : Y ⟶ (ν S).obj X}
    {V : Stages Y.obj ℕᵒᵖ} {a : V.F ⟶ (baseStages X).F} {k l m : ℕ}

private theorem completedComposite (A : PowerPresentation S f V a k)
    (B : PowerPresentation S f V a l) (D : PowerPresentation S f V a m)
    (σ : Fin (k+1) → Fin (l+1)) (τ : Fin (l+1) → Fin (m+1)) (r : ℕ) (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) :
    ((completedColimit S Γ r).map (B.select D τ).op).hom.comp
      ((completedColimit S Γ r).map (A.select B σ).op).hom =
      ((completedColimit S Γ r).map (A.select D (τ ∘ σ)).op).hom := by
  have h : B.select D τ ≫ A.select B σ = A.select D (τ ∘ σ) := by
    apply A.power.ext
    intro i
    rw [Category.assoc, PowerPresentation.select_proj, PowerPresentation.select_proj,
      PowerPresentation.select_proj]
    rfl
  rw [← CommRingCat.hom_comp, ← CategoryTheory.Functor.map_comp, ← op_comp, h]
end

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "Gₛ" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Y" k:max => GlobalComparison.frameFibrePowers c F k
local notation "Z" k:max => periodFibrePowers c F s k
local instance completedLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Y k)))
local notation "Dₛ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Y k)))
local notation "Cₛ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "π" => EnlargedKummer.reindex c b U V (frameSlots c F s) (periodUnits_frame c F s)
local notation "pr" => project c (frameSlots c F s)

local notation "J" => completedColimit S Γ q
variable {k l m : ℕ}

/-- The morphism on completed geometric powers. -/
def pull (k : ℕ) : (Cₖ k : CommRingCat) →+* (Cₛ k : CommRingCat) :=
  (KummerTorus.extend q (pullIntegral c F s k).toIntAlgHom).toRingHom

theorem pull_of (k : ℕ) (x : (Dₖ k : CommRingCat)) :
    pull c F s k (algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) x) =
      algebraMap (Dₛ k : CommRingCat) PComp(q, (Dₛ k : CommRingCat)) (pullIntegral c F s k x) :=
  KummerTorus.extend_of q (pullIntegral c F s k).toIntAlgHom x

/-- Selection on the completed powers. -/
@[expose] def choose (σ : Fin (k+1) → Fin (l+1)) :
    (Cₖ k : CommRingCat) →+* (Cₖ l : CommRingCat) :=
  ((J).map ((Y k).select (Y l) σ).op).hom

/-- The corresponding vertex selection on the enlarged powers. -/
@[expose] def chooseEnlarged (σ : Fin (k+1) → Fin (l+1)) :
    (Cₛ k : CommRingCat) →+* (Cₛ l : CommRingCat) :=
  ((J).map ((Z k).select (Z l) σ).op).hom

theorem choose_of (σ : Fin (k+1) → Fin (l+1)) (x : (Dₖ k : CommRingCat)) :
    choose c F σ (algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) x) =
      algebraMap (Dₖ l : CommRingCat) PComp(q, (Dₖ l : CommRingCat)) (select c F σ x) :=
  KummerTorus.extend_of q (select c F σ).toIntAlgHom x

theorem chooseEnlarged_of (σ : Fin (k+1) → Fin (l+1)) (x : (Dₛ k : CommRingCat)) :
    chooseEnlarged c F s σ (algebraMap (Dₛ k : CommRingCat) PComp(q, (Dₛ k : CommRingCat)) x) =
      algebraMap (Dₛ l : CommRingCat) PComp(q, (Dₛ l : CommRingCat)) (selectEnlarged c F s σ x) :=
  KummerTorus.extend_of q (selectEnlarged c F s σ).toIntAlgHom x

private theorem square {A₁ A₂ A₃ A₄ : Type} [CommRing A₁] [CommRing A₂] [CommRing A₃]
    [CommRing A₄] (r : ℕ) (a : A₁ →+* A₂) (b₁ : A₁ →+* A₃) (d : A₂ →+* A₄)
    (e : A₃ →+* A₄) (h : d.comp a = e.comp b₁) :
    (KummerTorus.extend r d.toIntAlgHom).toRingHom.comp
        (KummerTorus.extend r a.toIntAlgHom).toRingHom =
      (KummerTorus.extend r e.toIntAlgHom).toRingHom.comp
        (KummerTorus.extend r b₁.toIntAlgHom).toRingHom := by
  have aux {L M R : Type} [CommRing L] [CommRing M] [CommRing R]
      (i : L →+* M) (j : M →+* R) :
      (KummerTorus.extend r j.toIntAlgHom).toRingHom.comp
          (KummerTorus.extend r i.toIntAlgHom).toRingHom =
        (KummerTorus.extend r (j.comp i).toIntAlgHom).toRingHom :=
    RingHom.ext (KummerTorus.extend_comp r j.toIntAlgHom i.toIntAlgHom)
  rw [aux, aux, h]

theorem pull_natural (σ : Fin (k+1) → Fin (l+1)) :
    (pull c F s l).comp (choose c F σ) =
      (chooseEnlarged c F s σ).comp (pull c F s k) := by
  exact square q (select c F σ) (pullIntegral c F s k) (pullIntegral c F s l)
    (selectEnlarged c F s σ) (pullIntegral_natural c F s σ)

theorem choose_id (k : ℕ) :
    choose c F (k := k) (l := k) id = RingHom.id _ := by
  have h : (Y k).select (Y k) id = 𝟙 _ := by
    apply (Y k).power.ext
    intro i
    exact ((Y k).select_proj (Y k) id i).trans (Category.id_comp _).symm
  rw [choose, h, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem choose_comp (σ : Fin (k+1) → Fin (l+1)) (τ : Fin (l+1) → Fin (m+1)) :
    (choose c F τ).comp (choose c F σ) = choose c F (τ ∘ σ) := by
  exact completedComposite (Y k) (Y l) (Y m) σ τ q Γ

/-- Structural point of the original model in each power. -/
def model (k : ℕ) : Model →+* (Cₖ k : CommRingCat) :=
  (algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat))).comp (modelIntegral c F k)

theorem model_apply (k : ℕ) (z : Model) :
    model c F k z =
      algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) (modelIntegral c F k z) := by rfl

theorem choose_model (σ : Fin (k+1) → Fin (l+1)) (z : Model) :
    choose c F σ (model c F k z) = model c F l z := by
  erw [model, model, RingHom.comp_apply, choose_of, select_modelIntegral]
  rfl

theorem pull_model (k : ℕ) (z : Model) :
    pull c F s k (model c F k z) = toPower c F s k z := by
  let a := (EnlargedKummer.formalEquiv c F).symm z
  let x := algebraMap (Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)) (plus c b V) a
  have he : modelToTower c F s z = finish c b V x := toCompleted_base c b V 0 a
  refine (pull_of c F s k (modelIntegral c F k z)).trans ?_
  refine (congrArg (algebraMap (Dₛ k : CommRingCat) PComp(q, (Dₛ k : CommRingCat)))
    (pullIntegral_model c F s k z)).trans ?_
  refine (vertex_finish c F s (0 : Fin (k+1)) x).symm.trans ?_
  rw [← he, vertex_model]

/-- Pointwise evaluation of the completed functions in the coordinate tower. -/
def atEdge (g : H k) : (Cₖ k : CommRingCat) →+* B :=
  (KummerTorus.extend q ((LocallyConstant.evalRingHom g).comp
    (frameNerveIntegral c E F k).toRingHom).toIntAlgHom).toRingHom

theorem atEdge_of (g : H k) (x : (Dₖ k : CommRingCat)) :
    atEdge c F g (algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) x) =
      finish c b U (frameNerveIntegral c E F k x g) := by
  rw [finish_def]
  exact KummerTorus.extend_of q ((LocallyConstant.evalRingHom g).comp
    (frameNerveIntegral c E F k).toRingHom).toIntAlgHom x

theorem pull_edge [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
    (g : Hₛ k) :
    (edge c F s g).comp (pull c F s k) = (π).completed.comp (atEdge c F (pr ∘ g)) := by
  apply EtaleKummerTower.completion_ext q (A := (Dₖ k : CommRingCat))
  intro x
  refine (congrArg (edge c F s g) (pull_of c F s k x)).trans ?_
  refine (edge_of c F s g (pullIntegral c F s k x)).trans ?_
  refine (congrArg (finish c b V) (pullIntegral_apply c F s k x g)).trans ?_
  exact ((congrArg (π).completed (atEdge_of c F (pr ∘ g) x)).trans
    ((π).completed_finish _)).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve
