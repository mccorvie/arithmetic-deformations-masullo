module

public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Cech
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Powers

/-!
# Pointed Witt tests on the integral Kummer nerve

Paper: Complete I.3.5.3.1, p. 102, BS §16 and BMS §9.
We use the completed integral presheaf on the geometric fibre powers.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard


section

variable {A D T : Type} [CommRing A] [CommRing D] [CommRing T]

private def completeMap (r : ℕ) (f : A →+* D) : PComp(r, A) →+* PComp(r, D) :=
  (KummerTorus.extend r f.toIntAlgHom).toRingHom

private theorem completeMap_id (r : ℕ) (f : A →+* A) (h : f = RingHom.id _) :
    completeMap r f = RingHom.id _ := by
  subst f
  exact RingHom.ext (KummerTorus.extend_id r (R := ℤ) (S := A))

private theorem completeMap_comp (r : ℕ) (f : A →+* D) (g : D →+* T) (u : A →+* T)
    (h : g.comp f = u) : (completeMap r g).comp (completeMap r f) = completeMap r u := by
  subst u
  exact RingHom.ext (KummerTorus.extend_comp r g.toIntAlgHom f.toIntAlgHom)

private theorem completeMap_of (r : ℕ) (f : A →+* D) (x : A) :
    completeMap r f (algebraMap A PComp(r, A) x) = algebraMap D PComp(r, D) (f x) :=
  KummerTorus.extend_of r f.toIntAlgHom x

/-- Composition on Teichmüller period rings, in pointwise form. -/
theorem period_comp {r : ℕ} [Fact r.Prime]
    [Fact ¬IsUnit (r : A)] [Fact ¬IsUnit (r : D)] [Fact ¬IsUnit (r : T)]
    (f : A →+* D) (g : D →+* T) (u : A →+* T) (h : g.comp f = u)
    (x : WittVector r (PreTilt A r)) :
    EtaleKummerTower.periodMap r g (EtaleKummerTower.periodMap r f x) =
      EtaleKummerTower.periodMap r u x := by
  subst u
  exact (DFunLike.congr_fun (periodMap_comp (p := r) g f) x).symm

end

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
    {X : C} {Y : (objects S).FullSubcategory} {f : Y ⟶ (ν S).obj X}
    {V : Stages Y.obj ℕᵒᵖ} {a : V.F ⟶ (baseStages X).F} {k l m : ℕ}

private theorem selectComposite (A : PowerPresentation S f V a k)
    (B : PowerPresentation S f V a l) (D : PowerPresentation S f V a m)
    (σ : Fin (k+1) → Fin (l+1)) (τ : Fin (l+1) → Fin (m+1)) (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) :
    ((integralPresheaf S Γ).map (B.select D τ).op).hom.comp
      ((integralPresheaf S Γ).map (A.select B σ).op).hom =
      ((integralPresheaf S Γ).map (A.select D (τ ∘ σ)).op).hom := by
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
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => periodFibrePowers c F s k
local instance fibreLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "N" k:max => PComp(q, LC k)


section Vertices

variable {k l m : ℕ}

/-- Pullback of integral sections along a choice of vertices. -/
def selectIntegral (σ : Fin (k+1) → Fin (l+1)) :
    (Dₖ k : CommRingCat) →+* (Dₖ l : CommRingCat) :=
  ((I).map ((Z k).select (Z l) σ).op).hom

theorem selectIntegral_id (k : ℕ) :
    selectIntegral c F s (k := k) (l := k) id = RingHom.id _ := by
  have h : (Z k).select (Z k) id = 𝟙 _ := by
    apply (Z k).power.ext
    intro i
    exact ((Z k).select_proj (Z k) id i).trans (Category.id_comp _).symm
  rw [selectIntegral, h, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem selectIntegral_comp (σ : Fin (k+1) → Fin (l+1)) (τ : Fin (l+1) → Fin (m+1)) :
    (selectIntegral c F s τ).comp (selectIntegral c F s σ) =
      selectIntegral c F s (τ ∘ σ) := by
  exact selectComposite (Z k) (Z l) (Z m) σ τ Γ

/-- Pull a section of the tower to a single vertex. Degree zero uses the
geometric presentation of the one-fold power. -/
def integralVertex (i : Fin (k+1)) : ↥P →+* (Dₖ k : CommRingCat) :=
  (selectIntegral c F s (k := 0) (fun _ => i)).comp
    ((periodNerveIntegral c F s 0).symm.toRingHom.comp LocallyConstant.constRingHom)

theorem selectIntegral_vertex (σ : Fin (k+1) → Fin (l+1)) (i : Fin (k+1)) :
    (selectIntegral c F s σ).comp (integralVertex c F s i) =
      integralVertex c F s (σ i) := by
  rw [integralVertex, ← RingHom.comp_assoc, selectIntegral_comp]
  rfl

private theorem vertex_face (σ : Fin (k+1) → Fin (l+1)) (i : Fin (k+1)) (x : P) :
    periodNerveIntegral c F s l (integralVertex c F s (σ i) x) =
      periodSelect c F s σ (periodNerveIntegral c F s k (integralVertex c F s i x)) := by
  rw [← selectIntegral_vertex, RingHom.comp_apply, periodSelect_apply]
  rfl

/-- In edge coordinates the action at a vertex is the product of the
preceding edges. This follows from the geometric face maps, including
the change of trivialization at the first face. -/
theorem integralVertex_apply (i : Fin (k+1)) (x : P) (g : H k) :
    periodNerveIntegral c F s k (integralVertex c F s i x) g =
      plusAction c b U (Fin.partialProd g i) x := by
  induction k with
  | zero =>
    have h : (fun _ : Fin 1 => i) = id := funext fun j => Fin.ext (by change i.val = j.val; omega)
    rw [integralVertex, h, selectIntegral_id, RingHom.comp_apply, RingHom.id_apply,
      RingHom.comp_apply, show i = 0 from Fin.ext (by omega), Fin.partialProd_zero, map_one]
    exact DFunLike.congr_fun ((periodNerveIntegral c F s 0).apply_symm_apply
      (LocallyConstant.constRingHom x)) g
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      let j : Fin (k+1) := 0
      have h : j.succ.succAbove 0 = 0 := by simp
      rw [← h, vertex_face, periodSelect_later, integralReparam_apply,
        ContinuousMap.const_apply, map_one, ih, Fin.partialProd_zero, h, Fin.partialProd_zero]
      rfl
    | succ i =>
      rw [vertex_face c F s Fin.succ, periodSelect_first, integralReparam_apply, ih,
        Fin.partialProd_succ', map_mul]
      rfl

local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)

private theorem plus_fixed (g : G) (a : A) :
    plusAction c b U g (algebraMap A P a) = algebraMap A P a := by
  apply Subtype.ext
  rw [plusAction_val]
  change genericAction c b U g (algebraMap A (GenericLimit c b U) a) =
    algebraMap A (GenericLimit c b U) a
  rw [← modelToK_base c b U 0, modelToK_apply, genericAction_stage,
    awayAction_apply q _ (finiteTwist c b U 0), finiteTwist_base]

/-- Completed pullback in ring variance on the actual fibre powers. -/
def selectCompleted (σ : Fin (k+1) → Fin (l+1)) :
    (Cₖ k : CommRingCat) →+* (Cₖ l : CommRingCat) :=
  completeMap q (selectIntegral c F s σ)

/-- The completed map from the tower into a geometric fibre power. -/
def vertex (i : Fin (k+1)) : B →+* (Cₖ k : CommRingCat) :=
  completeMap q (integralVertex c F s i)

theorem selectCompleted_vertex (σ : Fin (k+1) → Fin (l+1)) (i : Fin (k+1)) :
    (selectCompleted c F s σ).comp (vertex c F s i) = vertex c F s (σ i) :=
  completeMap_comp q _ _ _ (selectIntegral_vertex c F s σ i)

theorem vertex_finish (i : Fin (k+1)) (x : P) :
    vertex c F s i (finish c b U x) =
      algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) (integralVertex c F s i x) := by
  rw [finish_def]
  exact completeMap_of q (integralVertex c F s i) x

/-- The pointed model uses the first vertex. -/
def toPower (k : ℕ) : Model →+* (Cₖ k : CommRingCat) :=
  (vertex c F s (k := k) 0).comp (modelToTower c F s)

theorem vertex_model (i : Fin (k+1)) (z : Model) :
    vertex c F s i (modelToTower c F s z) = toPower c F s k z := by
  simp only [toPower, modelToTower, RingHom.comp_apply, toCompleted_base, vertex_finish]
  refine congrArg _ ?_
  apply (periodNerveIntegral c F s k).injective
  apply LocallyConstant.ext
  intro g
  rw [integralVertex_apply, integralVertex_apply, plus_fixed, plus_fixed]

theorem selectCompleted_model (σ : Fin (k+1) → Fin (l+1)) (z : Model) :
    selectCompleted c F s σ (toPower c F s k z) = toPower c F s l z := by
  rw [toPower, RingHom.comp_apply, ← RingHom.comp_apply, selectCompleted_vertex, vertex_model]

theorem power_regular (k : ℕ) : (q : (Cₖ k : CommRingCat)) ∈ (Cₖ k : CommRingCat)⁰ := by
  let e := (periodNerveCompleted c F s k).commRingCatIsoToRingEquiv
  apply mem_nonZeroDivisors_of_injective (f := e.toRingHom) e.injective
  rw [map_natCast]
  exact (periodNerveFunctions_plus c F s k).2.choose_spec.choose

end Vertices

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
attribute [local instance] periodNerve_nonunit nerve_nonunit periodNerveCompleted_perfectoid
local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "W" => WittVector q (PreTilt B q)
local instance weakFibre : TopologicalSpace W := weakTopology c b U
local instance ringFibre : IsTopologicalRing W := topologicalWitt c b U
local instance towerPerfectoid : IsIntegralPerfectoid q B :=
  bs_17_2_enlargedKummer_perfectoid_proved c F s


local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (toPower c F s k) (algebraMap (QBase.V (QBase.period c)) Model)

/-- Paper: Complete I.3.5.3.1, p. 102. The pointed q-PD test on the
actual completed geometric power with q-PD ideal ker θ. -/
@[expose] def powerTest (k : ℕ) : Tests :=
  wittPoint c (sc k) (power_regular c F s k) (toPower c F s k) (fun _ => rfl)

theorem powerTest_reduce (k : ℕ) (x : Tₖ k) (z : Model) :
    Ideal.Quotient.mk (powerTest c F s k).obj.J x =
      qPointHom Qb (R := E) («E» := (powerTest c F s k).obj) (powerTest c F s k).val z ↔
        WittVector.fontaineTheta (Cₖ k : CommRingCat) q x = toPower c F s k z :=
  wittPoint_reduce c (sc k) (power_regular c F s k) (toPower c F s k) (fun _ => rfl) x z

variable {k l m : ℕ}

/-- The actual projection, as a map of pointed tests in ring variance. -/
def vertexMap (i : Fin (k+1)) : normalizedPoint c F s ⟶ powerTest c F s k :=
  wittPointMap c (modelScalars c F s) (completedRegular c b U) (modelToTower c F s)
    (sc k) (power_regular c F s k) (toPower c F s k)
    (fun _ => rfl) (fun _ => rfl) (vertex c F s i) (vertex_model c F s i)

theorem vertexMap_apply (i : Fin (k+1)) (x : W) :
    (vertexMap c F s i).hom.map.right.hom.toRingHom x = EtaleKummerTower.periodMap q (vertex c F s i) x :=
  wittPointMap_apply c (modelScalars c F s) (completedRegular c b U) (modelToTower c F s)
    (sc k) (power_regular c F s k) (toPower c F s k)
    (fun _ => rfl) (fun _ => rfl) (vertex c F s i) (vertex_model c F s i) x

/-- All selections, including degeneracies, respect the pointed q-PD structure. -/
def powerMap (σ : Fin (k+1) → Fin (l+1)) : powerTest c F s k ⟶ powerTest c F s l :=
  wittPointMap c (sc k) (power_regular c F s k) (toPower c F s k)
    (sc l) (power_regular c F s l) (toPower c F s l)
    (fun _ => rfl) (fun _ => rfl) (selectCompleted c F s σ) (selectCompleted_model c F s σ)

theorem powerMap_apply (σ : Fin (k+1) → Fin (l+1)) (x : Tₖ k) :
    (powerMap c F s σ).hom.map.right.hom.toRingHom x = EtaleKummerTower.periodMap q (selectCompleted c F s σ) x :=
  wittPointMap_apply c (sc k) (power_regular c F s k) (toPower c F s k)
    (sc l) (power_regular c F s l) (toPower c F s l)
    (fun _ => rfl) (fun _ => rfl) (selectCompleted c F s σ) (selectCompleted_model c F s σ) x

theorem powerMap_select (σ : Fin (k+1) → Fin (l+1)) (x : Tₖ k) :
    (powerMap c F s σ).hom.map.right.hom.toRingHom x = periodWittSelect c F s σ x := by
  rw [powerMap_apply, periodMap_eq_map, periodWittSelect_eq]
  rfl


section Operators

private theorem test_ext {r : Nat.Primes} [Fact r.val.Prime] {A : QBase r}
    {R : smoothZ.FullSubcategory} {Y Y' : ((qPoints A).obj (op R)).Elements}
    {f g : Y ⟶ Y'} (h : ∀ x, f.hom.map.right.hom.toRingHom x =
      g.hom.map.right.hom.toRingHom x) : f = g := by
  apply Functor.Elements.hom_ext
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (RingHom.ext h)

private theorem completed_id (k : ℕ) :
    selectCompleted c F s (k := k) (l := k) id = RingHom.id _ :=
  completeMap_id q _ (selectIntegral_id c F s k)

private theorem completed_comp (σ : Fin (k+1) → Fin (l+1)) (τ : Fin (l+1) → Fin (m+1)) :
    (selectCompleted c F s τ).comp (selectCompleted c F s σ) =
      selectCompleted c F s (τ ∘ σ) :=
  completeMap_comp q _ _ _ (selectIntegral_comp c F s σ τ)

theorem powerMap_id (k : ℕ) : powerMap c F s (k := k) (l := k) id = 𝟙 _ := by
  apply test_ext
  intro x
  refine (powerMap_apply c F s (k := k) (l := k) id x).trans ?_
  rw [completed_id, periodMap_id]
  exact (Prism.Hom.id_apply _ _).symm

theorem powerMap_comp (σ : Fin (k+1) → Fin (l+1)) (τ : Fin (l+1) → Fin (m+1)) :
    powerMap c F s σ ≫ powerMap c F s τ = powerMap c F s (τ ∘ σ) := by
  apply test_ext
  intro x
  refine (Prism.Hom.comp_apply (powerMap c F s τ).hom.map.right.hom
    (powerMap c F s σ).hom.map.right.hom x).trans ?_
  refine (congrArg (powerMap c F s τ).hom.map.right.hom.toRingHom
    (powerMap_apply c F s σ x)).trans ((powerMap_apply c F s τ _).trans ?_)
  refine Eq.trans ?_ (powerMap_apply c F s (τ ∘ σ) x).symm
  exact period_comp (r := q) _ _ _ (completed_comp c F s σ τ) x

theorem vertexMap_select (σ : Fin (k+1) → Fin (l+1)) (i : Fin (k+1)) :
    vertexMap c F s i ≫ powerMap c F s σ = vertexMap c F s (σ i) := by
  apply test_ext
  intro x
  refine (Prism.Hom.comp_apply (powerMap c F s σ).hom.map.right.hom
    (vertexMap c F s i).hom.map.right.hom x).trans ?_
  refine (congrArg (powerMap c F s σ).hom.map.right.hom.toRingHom
    (vertexMap_apply c F s i x)).trans ((powerMap_apply c F s σ _).trans ?_)
  refine Eq.trans ?_ (vertexMap_apply c F s (σ i) x).symm
  exact period_comp (r := q) _ _ _ (selectCompleted_vertex c F s σ i) x

/-- Paper: Complete I.3.5.3.1, p. 102. The geometric Kummer nerve in
pointed q-PD tests, with its actual pullbacks on Witt vectors. -/
@[expose] def tests : SimplexCategory ⥤ Tests where
  obj n := powerTest c F s n.len
  map f := powerMap c F s f.toOrderHom
  map_id n := powerMap_id c F s n.len
  map_comp f g := (powerMap_comp c F s f.toOrderHom g.toOrderHom).symm

end Operators

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
