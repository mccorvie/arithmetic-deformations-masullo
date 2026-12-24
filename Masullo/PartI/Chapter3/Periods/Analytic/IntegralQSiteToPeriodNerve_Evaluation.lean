module

public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Tests
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Restriction

/-!
# The q-site augmentation and its continuous values

Paper: Complete I.3.5.3.1, p. 102, BS §16 and BMS §9.
Universal evaluation factors through actual pointed Witt tests.
Continuity is checked only on the resulting coefficients.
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

open Masullo.Foundations.ChartSite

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
local instance evaluationLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "N" k:max => PComp(q, LC k)

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
attribute [local instance] periodNerve_nonunit nerve_nonunit periodNerveCompleted_perfectoid
local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "W" => WittVector q (PreTilt B q)
local instance weakEvaluation : TopologicalSpace W := weakTopology c b U
local instance ringEvaluation : IsTopologicalRing W := topologicalWitt c b U
local instance evaluationPerfectoid : IsIntegralPerfectoid q B :=
  bs_17_2_enlargedKummer_perfectoid_proved c F s

local notation "sc" k:max => RingHom.comp (toPower c F s k) (algebraMap (QBase.V (QBase.period c)) Model)
local notation "P₀" => framePolynomial (QBase.period c) F
local notation "V" => normalizedPoint c F s
local notation "X₀" => normalizedTeich c b U
local notation "j₀" => integralSlot (QBase.period c) F s


section Envelopes

variable {m n : SimplexCategory}

/-- Every Laurent generator has a Teichmüller lift on each geometric
vertex, with the same reduction modulo θ. -/
@[expose] def lifts (m : SimplexCategory) :
    LaurentLifts (completedPresentation Qb F s) m (powerTest c F s m.len) where
  x i j := EtaleKummerTower.periodMap q (vertex c F s i) ((X₀) j)
  unit i j := (normalizedTeich_unit c b U j).map _
  delta i j := ((isDeltaMap_wittVector (EtaleKummerTower.periodMap q
    (vertex c F s i))).map_delta _).symm.trans
      ((congrArg _ (normalizedTeich_delta c b U j)).trans (map_zero _))
  reduce i j := by
    apply (powerTest_reduce c F s m.len _ _).mpr
    rw [periodMap_theta]
    exact (congrArg (vertex c F s i) (normalizedTeich_theta c F s j)).trans
      (vertex_model c F s i _)

/-- The small envelope maps to the entire geometric power in one step. -/
@[expose] def evaluate (D : SmallEnvelope Qb E P₀ m) : D.test ⟶ powerTest c F s m.len :=
  muZero D ((lifts c F s m).forget _ m)

theorem evaluate_X (D : SmallEnvelope Qb E P₀ m) (i j) :
    (evaluate c F s D).hom.map.right.hom.toRingHom (D.lift.x i j) =
      EtaleKummerTower.periodMap q (vertex c F s i) ((X₀) ((j₀) j)) :=
  muZero_apply D ((lifts c F s m).forget _ m) i j

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

/-- The maps of tests themselves commute with arbitrary simplex operators. -/
@[expose] def evaluation : SmallEnvelopes.tests Qb E P₀ ⟶ tests c F s where
  app m := evaluate c F s (d.env m)
  naturality {m n} f := by
    let y := (lifts c F s n).forget _ n
    let z : QLifts Qb E P₀ m (powerTest c F s n.len) :=
      ⟨fun i => y.x (f.toOrderHom i), fun i => y.delta (f.toOrderHom i),
        fun i => y.reduce (f.toOrderHom i)⟩
    let r := evaluate c F s (d.env n)
    let v := SmallEnvelopes.operator Qb E P₀ f
    refine ((d.env m).universal _ z).unique ?_ ?_
    · intro i j
      exact (Prism.Hom.comp_apply r.hom.map.right.hom v.hom.map.right.hom _).trans
        ((congrArg r.hom.map.right.hom.toRingHom
          (SmallEnvelopes.operator_apply Qb E P₀ f i j)).trans
            (evaluate_X c F s (d.env n) (f.toOrderHom i) j))
    · intro i j
      let u := powerMap c F s f.toOrderHom
      let w := evaluate c F s (d.env m)
      refine (Prism.Hom.comp_apply u.hom.map.right.hom w.hom.map.right.hom _).trans
        ((congrArg u.hom.map.right.hom.toRingHom (evaluate_X c F s (d.env m) i j)).trans ?_)
      refine (powerMap_apply c F s f.toOrderHom _).trans ?_
      exact period_comp (r := q) _ _ _ (selectCompleted_vertex c F s f.toOrderHom i)
        ((X₀) ((j₀) j))

/-- The cosimplicial algebra map out of the small nerve. -/
@[expose] def comparison : smallNerve Qb E P₀ ⟶ coefficients (tests c F s) :=
  Functor.whiskerRight (evaluation c F s)
    (Functor.Elements.π ((qPoints Qb).obj (op E)) ⋙ QTest.forget Qb ⋙ underAlgebras (Qb).P)

/-- The direct restriction along the actual Witt nerve. -/
@[expose] def toNerve : (qSections Qb).obj E ⟶ nerveTotal (coefficients (tests c F s)) :=
  restrict (tests c F s)

/-- The canonical arrow agrees with restriction to any chosen small
envelopes followed by their universal evaluations. -/
theorem toNerve_fac :
    smallRes Qb E P₀ ≫ nerveTotalMap (comparison c F s) = toNerve c F s := by
  rw [← restrict_small]
  exact restrict_change (evaluation c F s)

end Envelopes


section Edges

variable {k : ℕ}

private def point (g : H k) : (Dₖ k : CommRingCat) →+* ↥P :=
  (LocallyConstant.evalRingHom g).comp (periodNerveIntegral c F s k).toRingHom

/-- Evaluation of completed functions at a tuple of consecutive edges. -/
def edge (g : H k) : (Cₖ k : CommRingCat) →+* B :=
  (KummerTorus.extend q (point c F s g).toIntAlgHom).toRingHom

theorem edge_of (g : H k) (y : (Dₖ k : CommRingCat)) :
    edge c F s g (algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) y) =
      finish c b U (periodNerveIntegral c F s k y g) := by
  rw [finish_def]
  exact KummerTorus.extend_of q (point c F s g).toIntAlgHom y

theorem edge_vertex (g : H k) (i : Fin (k+1)) :
    (edge c F s g).comp (vertex c F s i) =
      (completedAction c b U (Fin.partialProd g i)).toAlgHom.toRingHom := by
  apply finish_ext c b U
  intro y
  rw [RingHom.comp_apply, vertex_finish, edge_of, integralVertex_apply]
  exact (completedAction_finish c b U _ y).symm

theorem edge_model (g : H k) (z : Model) :
    edge c F s g (toPower c F s k z) = modelToTower c F s z := by
  rw [← vertex_model c F s (k := k) 0, ← RingHom.comp_apply, edge_vertex]
  exact modelToTower_fixed c F s _ z

/-- Pointwise evaluation itself preserves the point, the prism and ker θ. -/
def edgeMap (g : H k) : powerTest c F s k ⟶ V :=
  wittPointMap c (sc k) (power_regular c F s k) (toPower c F s k)
    (modelScalars c F s) (completedRegular c b U) (modelToTower c F s)
    (fun _ => rfl) (fun _ => rfl) (edge c F s g) (edge_model c F s g)

theorem edgeMap_apply (g : H k) (x : Tₖ k) :
    (edgeMap c F s g).hom.map.right.hom.toRingHom x =
      EtaleKummerTower.periodMap q (edge c F s g) x :=
  wittPointMap_apply c (sc k) (power_regular c F s k) (toPower c F s k)
    (modelScalars c F s) (completedRegular c b U) (modelToTower c F s)
    (fun _ => rfl) (fun _ => rfl) (edge c F s g) (edge_model c F s g) x

variable {m : SimplexCategory}

/-- Universal-property uniqueness identifies the specialization of the
single evaluation with the original homogeneous maps on all elements. -/
theorem evaluate_edge (D : SmallEnvelope Qb E P₀ m) (g : H m.len) :
    evaluate c F s D ≫ edgeMap c F s g = smallWitt c F s D (Fin.partialProd g) := by
  apply muZero_natural
  intro i j
  refine (edgeMap_apply c F s g
    (EtaleKummerTower.periodMap q (vertex c F s i) ((X₀) ((j₀) j)))).trans ?_
  refine (period_comp (r := q) _ _ _ (edge_vertex c F s g i) _).trans ?_
  exact (DFunLike.congr_fun (wittAction_period c b U (Fin.partialProd g i)) _).symm

/-- All elements of the geometric Witt test have continuous evaluations.
At a fixed pair of Witt and tilt coordinates this reduces to evaluation
of one uncompleted locally constant function. -/
theorem edge_continuous (k : ℕ) (x : Tₖ k) :
    Continuous (fun g : H k => EtaleKummerTower.periodMap q (edge c F s g) x) := by
  apply (weakTestsCoefficients c b U (H k) _).mpr
  intro i j
  let z := PreTilt.coeff j (x.coeff i)
  obtain ⟨y,hy⟩ := completionMod_surj q (Dₖ k : CommRingCat) z
  have e (g : H k) :
      PreTilt.coeff j ((EtaleKummerTower.periodMap q (edge c F s g) x).coeff i) =
        Ideal.Quotient.mk (span {(q : B)}) (finish c b U (periodNerveIntegral c F s k y g)) := by
    rw [periodMap_eq_map, WittVector.map_coeff, PreTilt.coeff_map]
    refine (congrArg (ModP.map q (edge c F s g)) hy.symm).trans ?_
    erw [ModP.map_mk, edge_of]
  simp only [e]
  exact (periodNerveIntegral c F s k y).isLocallyConstant.comp
    (fun z => Ideal.Quotient.mk (span {(q : B)}) (finish c b U z))

/-- Continuous values in the edge trivialization, before sheafification. -/
def edgeValues (k : ℕ) : Tₖ k →+* C(H k, W) where
  toFun x := ⟨_, edge_continuous c F s k x⟩
  map_one' := ContinuousMap.ext fun g => map_one (EtaleKummerTower.periodMap q (edge c F s g))
  map_zero' := ContinuousMap.ext fun g => map_zero (EtaleKummerTower.periodMap q (edge c F s g))
  map_add' x y := ContinuousMap.ext fun g => map_add (EtaleKummerTower.periodMap q (edge c F s g)) x y
  map_mul' x y := ContinuousMap.ext fun g => map_mul (EtaleKummerTower.periodMap q (edge c F s g)) x y

theorem edgeValues_apply (k : ℕ) (x : Tₖ k) (g : H k) :
    edgeValues c F s k x g = (edgeMap c F s g).hom.map.right.hom.toRingHom x :=
  (edgeMap_apply c F s g x).symm

/-- Paper: Complete I.3.5.3.1, p. 102. Evaluation on the entire envelope,
with the continuity proof furnished by the geometric q-PD test. -/
def continuousEvaluation (D : SmallEnvelope Qb E P₀ m) :
    D.test.obj.U.right.obj.carrier →+* C(H m.len, W) :=
  (edgeValues c F s m.len).comp (evaluate c F s D).hom.map.right.hom.toRingHom

theorem continuousEvaluation_apply (D : SmallEnvelope Qb E P₀ m)
    (x : D.test.obj.U.right.obj.carrier) (g : H m.len) :
    continuousEvaluation c F s D x g =
      (smallWitt c F s D (Fin.partialProd g)).hom.map.right.hom.toRingHom x := by
  refine (edgeValues_apply c F s m.len
    ((evaluate c F s D).hom.map.right.hom.toRingHom x) g).trans ?_
  rw [← evaluate_edge]
  exact (Prism.Hom.comp_apply (edgeMap c F s g).hom.map.right.hom
    (evaluate c F s D).hom.map.right.hom x).symm

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

theorem continuousEvaluation_cech (x : (d.env m).test.obj.U.right.obj.carrier) (g : H m.len) :
    continuousEvaluation c F s (d.env m) x g =
      (cechComponent c F s m x).val (Fin.partialProd g) :=
  continuousEvaluation_apply c F s (d.env m) x g

end Edges


section Sheaf

local notation "WSh" => wittSheaf q (tiltedSheaf S Γ q)
variable {m : SimplexCategory}

/-- The geometric trivialization, with the same choice as the map to the
ordinary Witt sheaf. This definition does not need a section of sheafification. -/
def geometricEvaluation (D : SmallEnvelope Qb E P₀ m) :
    D.test.obj.U.right.obj.carrier →+* C(H m.len, W) :=
  (periodNerveWitt c F s m.len).toRingHom.comp (evaluate c F s D).hom.map.right.hom.toRingHom

/-- Paper: Complete I.3.5.3.1, p. 102. Passage from the q-PD test to the
ordinary sheaf agrees with the given map out of continuous cochains. -/
theorem geometricEvaluation_sheaf (D : SmallEnvelope Qb E P₀ m)
    (x : D.test.obj.U.right.obj.carrier) :
    cochainEvaluation c F s m.len (geometricEvaluation c F s D x) =
      @wittEvaluation _ _ _ S p hp Γ (op (Z m.len).Z) (Cₖ m.len : CommRingCat) _
        (periodNerve_nonunit c F s m.len) (completionMod q (Dₖ m.len : CommRingCat))
        ((evaluate c F s D).hom.map.right.hom.toRingHom x) := by
  rw [cochainEvaluation_eq]
  exact congrArg (@wittEvaluation _ _ _ S p hp Γ (op (Z m.len).Z) (Cₖ m.len : CommRingCat) _
    (periodNerve_nonunit c F s m.len) (completionMod q (Dₖ m.len : CommRingCat)))
    ((periodNerveWitt c F s m.len).symm_apply_apply _)

/-- The alternating boundary on our tests is the differential of the
given complex of continuous cochains under the geometric trivialization. -/
theorem geometric_boundary (k : ℕ) (x : Tₖ k) (g : H (k+1)) :
    letI : TopologicalSpace (WittVector q (PreTilt O q)) := ⊥
    periodNerveWitt c F s (k+1)
      ((powerMap c F s (k := k) (l := k+1) Fin.succ).hom.map.right.hom.toRingHom x +
        ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) •
          (powerMap c F s j.succ.succAbove).hom.map.right.hom.toRingHom x) g =
      (show C(H (k+1), (kummerRepresentation c b U).V) from
        ((continuousCochains c b U).d k (k+1)).hom (periodNerveWitt c F s k x)) g := by
  dsimp only
  refine Eq.trans ?_ (periodCechBoundary_apply c F s k x g)
  rw [periodCechBoundary_eq]
  exact congrArg (fun z => periodNerveWitt c F s (k+1) z g)
    (congrArg₂ (· + ·) (powerMap_select c F s (k := k) (l := k+1) Fin.succ x)
      (Finset.sum_congr rfl fun j _ =>
        congrArg ((-1 : ℤ) ^ (j.val+1) • ·) (powerMap_select c F s j.succ.succAbove x)))

end Sheaf

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
