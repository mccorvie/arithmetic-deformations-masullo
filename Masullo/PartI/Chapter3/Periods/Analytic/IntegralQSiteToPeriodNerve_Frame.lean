module

public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Evaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly

/-!
# Agreement with the fixed-frame coefficients

Paper: Complete I.3.5.3.1, p. 102. Evaluate the integral étale lift
in the geometric power before specializing to an edge tuple.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open JacksonLog FixedAssembly DerivedCategory
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => periodFibrePowers c F s k
local instance frameLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  {m : SimplexCategory} (D : SmallEnvelope (.period c) E (framePolynomial (.period c) F) m)
  (i : Fin (m.len+1))

attribute [local instance] periodNerve_nonunit periodNerveCompleted_perfectoid

local notation "V" => frameUnits c F
local notation "T" => WittVector q (PreTilt (Cₖ m.len : CommRingCat) q)
local notation "θ" => WittVector.fontaineTheta (Cₖ m.len : CommRingCat) q
local notation "W₀" => WittVector q (PreTilt O q)
local notation "W" => WittVector q (PreTilt (Completed c b V) q)
local notation "ev" => IntegralQPeriod.evaluate c F s D
local notation "u" => IntegralQPeriod.vertex c F s i
local notation "w" => EtaleKummerTower.periodMap q u
local notation "J" => JacksonLog.periodIdeal c
local notation "A" => JacksonLog.coefficients p (JacksonLog.periodScalars c) J E.obj

local instance thetaComplete : IsAdicComplete (RingHom.ker θ) T :=
  kernel_complete c ((toPower c F s m.len).comp (algebraMap (Qb).V Model))

/-- The actual evaluation extended along the q-PD ideal of the source. -/
def completeEvaluation : AdicCompletion D.test.obj.J D.test.obj.U.right.obj.carrier →+* T :=
  extendPoint D.test.obj.J (RingHom.ker θ) (ev).hom.map.right.hom.toRingHom
    (ev).hom.ideal_le

theorem completeEvaluation_of (x : D.test.obj.U.right.obj.carrier) :
    completeEvaluation c F s D (algebraMap D.test.obj.U.right.obj.carrier _ x) =
      (ev).hom.map.right.hom.toRingHom x :=
  extendPoint_of D.test.obj.J (RingHom.ker θ) _ (ev).hom.ideal_le x

theorem completeEvaluation_reduce (a : E.obj) :
    θ (completeEvaluation c F s D (JacksonLog.vertex Qb F D i a)) =
      toPower c F s m.len (integralInput Qb E a) := by
  apply (powerTest_reduce c F s m.len _ _).mp
  refine (extendPoint_reduce D.test.obj.J (RingHom.ker θ) (ev).hom.map.right.hom.toRingHom
    (ev).hom.ideal_le (JacksonLog.vertex Qb F D i a)).trans ?_
  rw [vertex_reduce]
  exact congrArg (fun y => qPointHom Qb (R := E) («E» := (powerTest c F s m.len).obj)
    y (integralInput Qb E a)) (ev).map_val

theorem completeEvaluation_X (j : Fin F.d) :
    completeEvaluation c F s D (JacksonLog.vertex Qb F D i (F.x (MvPolynomial.X j))) =
      (w) (towerTeich c b U (frameSlots c F s j)) := by
  rw [vertex_X, completeEvaluation_of]
  refine (evaluate_X c F s D i (label F j)).trans ?_
  rw [label_slot, towerTeich_ofRoots]
  rfl

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- Paper: Complete I.3.5.3.1, p. 102. Formal étaleness identifies
the two integral maps inside the Witt ring of the whole fibre power. -/
theorem integral_square (a : E.obj) :
    completeEvaluation c F s D (JacksonLog.vertex Qb F D i a) =
      (w) (reindexWitt c F s (fixedPoint c F a)) := by
  let r := (completeEvaluation c F s D).comp (JacksonLog.vertex Qb F D i)
  let v := (w).comp ((reindexWitt c F s).comp (fixedPoint c F))
  have h := integralLift F θ IsIntegralPerfectoid.surjective_fontaineTheta
    ((toPower c F s m.len).comp (integralInput Qb E))
    (fun j => r (F.x (MvPolynomial.X j))) (fun j => completeEvaluation_reduce c F s D i _)
  suffices r = v from DFunLike.congr_fun this a
  apply h.unique ⟨fun _ => rfl, completeEvaluation_reduce c F s D i⟩
  constructor
  · intro j
    simp only [v, r, RingHom.comp_apply, fixedPoint_X, reindexWitt_teich, completeEvaluation_X]
  · intro x
    simp only [v, RingHom.comp_apply, periodMap_theta, reindexWitt_residue, vertex_model]


local instance powerAlgebra : Algebra W₀ T :=
  (EtaleKummerTower.periodMap q ((IntegralQPeriod.vertex c F s (k := m.len) 0).comp (towerBase c b U))).toAlgebra

local instance powerComplete : IsAdicComplete J T := by
  apply (IsAdicComplete.map_algebraMap_iff (J) T («S» := T)).mp
  exact period_complete c ((IntegralQPeriod.vertex c F s (k := m.len) 0).comp (towerBase c b U))

local instance sourceAlgebra : Algebra W₀ W := (towerScalars c b V).toAlgebra

private theorem vertex_base :
    (u).comp (towerBase c b U) =
      (IntegralQPeriod.vertex c F s (k := m.len) 0).comp (towerBase c b U) := by
  apply RingHom.ext
  intro x
  have e : towerBase c b U x = modelToTower c F s (EnlargedKummer.formalEquiv c F (b x)) := by
    rw [modelToTower, RingHom.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply,
      towerBase_eq c b U 0]
  rw [RingHom.comp_apply, RingHom.comp_apply, e, vertex_model, vertex_model]

/-- Change from the frame tower to the i-th vertex of the power. -/
def atVertex : W →ₐ[W₀] T :=
  { (w).comp (reindexWitt c F s) with
    commutes' := fun z => by
      refine (congrArg (w) (reindexWitt_scalars c F s z)).trans ?_
      rw [towerScalars_eq]
      exact period_comp (r := q) _ _ _ (vertex_base c F s i) z }

/-- The completed coefficient map defined using the q-PD evaluation. -/
def coefficientMap : A →ₗ[W₀] T :=
  (originalHomEquiv p (JacksonLog.periodScalars c) J (periodIdeal_fg c)
    (periodScalars_le c) T).symm
    ((completeEvaluation c F s D).comp (JacksonLog.vertex Qb F D i)).toIntAlgHom.toLinearMap

theorem coefficientMap_original (a : E.obj) :
    coefficientMap c F s D i (original p (JacksonLog.periodScalars c) J a) =
      completeEvaluation c F s D (JacksonLog.vertex Qb F D i a) := by
  rw [← originalHomEquiv_apply p _ _ (periodIdeal_fg c) (periodScalars_le c),
    coefficientMap, Equiv.apply_symm_apply]
  rfl

theorem coefficient_square :
    coefficientMap c F s D i = (atVertex c F s i).toLinearMap.comp (toWitt c F) := by
  apply original_ext p _ _ (periodIdeal_fg c) (periodScalars_le c)
  intro a
  rw [coefficientMap_original, LinearMap.comp_apply, toWitt_original]
  exact integral_square c F s D i a

/-- The undivided Koszul comparison in the defining square of
`qOmegaToTower` gives precisely the q-PD coefficients at every vertex. -/
theorem raw_square (n : ℕ) (x : (Fin n ↪o Fin F.d) → A) (K : Fin n ↪o Fin F.d) :
    coefficientMap c F s D i (x K) = atVertex c F s i ((rawMap c F).f n x K) := by
  rw [coefficient_square, rawMap_apply]
  rfl


local notation "μ" => WittVector.teichmuller q (Cyclo.ε c) - 1

/-- The geometric coefficient calculation in the original Jackson basis,
including the degree factor from the map to the undivided complex. -/
theorem jackson_square (n : ℕ) (x : (periodJackson c F).X n) (K : Fin n ↪o Fin F.d) :
    atVertex c F s i ((jacksonToTower c F).f n x K) =
      (μ) ^ n • coefficientMap c F s D i ((jacksonIso c F).hom.f n x K) := by
  rw [jacksonToTower_fac]
  let hD := divided_commute p (JacksonLog.periodScalars c) J (frame F)
  let z := (jacksonIso c F).hom.f n x
  refine (raw_square c F s D i n ((scaleMap (μ) hD).f n z) K).symm.trans ?_
  refine (congrArg (coefficientMap c F s D i) (scaleMap_apply (μ) hD n z K)).trans ?_
  exact map_smul (coefficientMap c F s D i) _ _

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
