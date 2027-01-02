module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrame
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredKummer

/-!
# The tower of integral labels on a very small frame

Paper: Complete, I.3.5.3.1, p. 102.
Before mapping into an enlarged tower, retain all the integral labels.
The maps of towers are allowed to identify labels after completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame

open CategoryTheory Masullo.ADII Masullo.ADII.Affine MvPolynomial
open scoped TensorProduct

local notation "S" => Polynomial ℤ
open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "d" => VerySmallFrame.d F
local notation "m" => Finset.card (VerySmallFrame.units F)
local notation "R" => S ⊗[ℤ] E.obj

local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" => Stage(l, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "j₀" => functions l (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "b" => coeff c F

/-- Pull back the integral generating list to the formal base of the Kummer tower. -/
def units (i : Fin (d+m)) : Aˣ := Units.map (j₀).toMonoidHom (labels F i)

local notation "V" => units c F
local notation "T" => Completed c b V

theorem units_left (i : Fin d) :
    (V) (Fin.castAdd m i) = frameUnits c F i := by
  apply Units.ext
  rw [frameUnits_val, ← labels_left F i]
  rfl

/-- The Kummer tower of integral labels is integral perfectoid. -/
theorem integralPerfectoid : IsIntegralPerfectoid l T :=
  EnlargedKummer.perfectoid c b V
    (closureFrobenius_reindex c b (frameUnits c F) V (Fin.castAdd m)
      (units_left c F) (frameFrobenius c F))

variable (s : Set.Ici (F.completedUnits (.period c)))

/-- Location of each integral label in the chosen completed list. -/
def location (i : Fin (d+m)) : Fin s.val.card :=
  s.val.equivFin ⟨_, s.property (VerySmallFrame.unitImage_mem (integralInput (.period c) E)
    (labels_mem F i))⟩

theorem location_val (i : Fin (d+m)) :
    periodUnits c F s (location c F s i) = (V) i := by
  apply Units.ext
  apply (formalEquiv c F).injective
  rw [periodUnits_val, location, Equiv.symm_apply_apply]
  exact (formalEquiv_functions c F (labels F i).val).symm

theorem location_left (i : Fin d) :
    location c F s (Fin.castAdd m i) = frameSlots c F s i := by
  apply s.val.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  rw [← periodUnits_val c F s, ← periodUnits_val c F s, location_val, units_left,
    periodUnits_frame]

/-- The designated slot in the second list retains its original integral coordinate. -/
theorem location_right_val (i : Fin m) :
    (s.val.equivFin.symm (location c F s (Fin.natAdd d i))).val.val =
      integralInput (.period c) E (F.units.equivFin.symm i).val.val := by
  rw [location, Equiv.symm_apply_apply]
  exact congrArg (fun u : E.objˣ => integralInput (.period c) E u.val) (labels_right F i)

/-- The canonical map to the given enlargement, without injectivity of the list of labels. -/
def toLarger : TowerMap c b V (periodUnits c F s) :=
  reindex c b V (periodUnits c F s) (location c F s) (location_val c F s)

theorem larger_root (n : ℕ) (i : Fin (d+m)) :
    (toLarger c F s).app n (unitRoot c b V n i) =
      unitRoot c b (periodUnits c F s) n (location c F s i) := by
  rw [toLarger, reindex_root]

theorem larger_action (g : gamma l s.val.card O) (x : T) :
    completedAction c b (periodUnits c F s) g ((toLarger c F s).completed x) =
      (toLarger c F s).completed (completedAction c b V (project c (location c F s) g) x) :=
  completedAction_reindex c b V (periodUnits c F s) _ (location_val c F s) g x

theorem integralNonunit
    [hn : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    Fact ¬IsUnit (l : T) := by
  refine ⟨fun h => hn.out ?_⟩
  simpa only [map_natCast] using h.map (toLarger c F s).completed

/-- The map on the special fibre is the structure map from the actual frame. -/
def baseValue : E.obj →+* T :=
  (toCompleted c b V 0).comp ((base c b V 0).comp j₀)

theorem baseValue_fixed (g : gamma l (d+m) O) (z : E.obj) :
    completedAction c b V g (baseValue c F z) = baseValue c F z := by
  rw [baseValue, RingHom.comp_apply, RingHom.comp_apply, completedAction_stage, finiteTwist_base]

theorem larger_baseValue (x : E.obj) :
    (toLarger c F s).completed (baseValue c F x) =
      modelToTower c F s (integralInput (.period c) E x) := by
  rw [baseValue, RingHom.comp_apply, RingHom.comp_apply, TowerMap.completed_stage,
    TowerMap.over, modelToTower, RingHom.comp_apply, RingHom.comp_apply,
    ← formalEquiv_functions]
  exact congrArg (fun z => toCompleted c b (periodUnits c F s) 0
    (base c b (periodUnits c F s) 0 z)) ((formalEquiv c F).symm_apply_apply _).symm

/-- The map reducing the constant lift at q = 1. -/
def residue (_ : VerySmallFrame E.obj) : R →+* E.obj := (JacksonLog.fibre E).toRingHom.comp (Ideal.Quotient.mk _)

theorem residue_tmul (w : S) (z : E.obj) :
    residue F (w ⊗ₜ[ℤ] z) = w.eval 1 • z := by
  exact JacksonLog.fibre_tmul w z

/-- The integral frame provides every datum of a tower point. -/
def point [Fact ¬IsUnit (l : T)] : TowerPoint c b V (presentation F) where
  reduce := (baseValue c F).comp (residue F)
  scalar w := by
    rw [RingHom.comp_apply, show algebraMap S R w = w ⊗ₜ[ℤ] (1 : E.obj) from rfl, residue_tmul,
      zsmul_eq_mul, mul_one, map_intCast, map_intCast]
  fixed g x := baseValue_fixed c F g _
  variable_eq i := by
    rw [RingHom.comp_apply, presentation_X, residue_tmul, Polynomial.eval_one, one_smul]
    rw [← towerTeich_theta, towerTeich_ofRoots, WittVector.fontaineTheta_teichmuller,
      PreTilt.untilt_ofRoots]
    change normalizedRoot c b V i 0 = _
    exact normalizedRoot_zero c b V i

theorem baseValue_apply (x : E.obj) :
    baseValue c F x = toCompleted c b V 0 (base c b V 0 (j₀ x)) := by rfl

theorem point_reduce [Fact ¬IsUnit (l : T)] (x : R) :
    (point c F).reduce x = baseValue c F (residue F x) := by rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
