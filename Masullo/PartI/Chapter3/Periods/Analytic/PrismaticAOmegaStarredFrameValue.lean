module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredSectionValue
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredLabels
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Witt
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Identifying the section with the fixed-frame Witt point

Paper: Complete, I.3.5.3.1, p. 102. After adjoining the auxiliary labels
the degree-zero specialization of the Jackson edge is the actual
h-adic point of the original framed chart.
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

open JacksonLog Masullo.ADI.Primewise
local notation "V" => units c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b V
local notation "B" => Completed c b U
local notation "W" => WittVector l (PreTilt T l)
local notation "W₀" => WittVector l (PreTilt O l)
local notation "W₁" => WittVector l (PreTilt B l)
local notation "θ" => WittVector.fontaineTheta T l
local notation "θ₀" => WittVector.fontaineTheta B l
local notation "H" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "Ap" => AdicCompletion (phIdeal p S) S

/-- The inclusion into the list with all integral generators. -/
def fromSmall : TowerMap c b U V :=
  reindex c b U V (Fin.castAdd m) (units_left c F)

theorem fromSmall_root (n : ℕ) (i : Fin d) :
    (fromSmall c F).app n (unitRoot c b U n i) = unitRoot c b V n (Fin.castAdd m i) :=
  reindex_root c b U V n _ (units_left c F) i

theorem fromSmall_base (x : O) :
    (fromSmall c F).completed (towerBase c b U x) = towerBase c b V x := by
  rw [towerBase_eq c b U 0, TowerMap.completed_stage, TowerMap.over, towerBase_eq c b V 0]

theorem fromSmall_level (x : E.obj) :
    (fromSmall c F).completed (levelZero c F x) = baseValue c F x := by
  rw [levelZero, RingHom.comp_apply, RingHom.comp_apply, TowerMap.completed_stage, TowerMap.over]
  exact (baseValue_apply c F x).symm

variable [hn : Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]

local instance coordinateNonunit : Fact ¬IsUnit (l : B) := by
  refine ⟨fun h => hn.out ?_⟩
  simpa only [map_natCast] using h.map (fromSmall c F).completed

attribute [local instance] integralPerfectoid

/-- Witt extension of the map from the coordinate tower. -/
def liftWitt : W₁ →+* W := periodMap l (fromSmall c F).completed

theorem liftWitt_period : periodMap l (fromSmall c F).completed = liftWitt c F := by rfl

theorem liftWitt_scalar (x : W₀) :
    liftWitt c F (towerScalars c b U x) = towerScalars c b V x := by
  have he : (fromSmall c F).completed.comp (towerBase c b U) = towerBase c b V :=
    RingHom.ext (fromSmall_base c F)
  rw [liftWitt, towerScalars_eq, ← RingHom.comp_apply, ← periodMap_comp, he, towerScalars_eq]

theorem liftWitt_action (v : gamma l (d+m) O) (x : W₁) :
    liftWitt c F (wittAction c b U (project c (Fin.castAdd m) v) x) =
      wittAction c b V v (liftWitt c F x) := by
  let f := (fromSmall c F).completed
  have he : f.comp (completedAction c b U (project c (Fin.castAdd m) v)).toAlgHom.toRingHom =
      (completedAction c b V v).toAlgHom.toRingHom.comp f :=
    RingHom.ext fun y => (completedAction_reindex c b U V _ (units_left c F) v y).symm
  have he' := congrArg (periodMap l) he
  rw [periodMap_comp, periodMap_comp, ← wittAction_period, ← wittAction_period] at he'
  exact DFunLike.congr_fun he' x

theorem liftWitt_teich (i : Fin d) :
    liftWitt c F (towerTeich c b U i) = towerTeich c b V (Fin.castAdd m i) :=
  reindex_teich c b U V _ (units_left c F) i

theorem liftWitt_residue (x : E.obj) :
    θ (liftWitt c F (fixedPoint c F x)) = baseValue c F x := by
  rw [liftWitt, periodMap_theta, fixedPoint_theta, fromSmall_level]

/-- The coefficient map induced by the starred evaluation. -/
def specialize : H →+* W :=
  TowerPoint.sectionValue (F := framed F) (point c F)

theorem specialize_section (x : H) :
    specialize c F x = (point c F).coordinates.vertex ((framed F).sectionQ x) :=
  TowerPoint.sectionValue_apply (F := framed F) (point c F) x

theorem specialize_scalar (s : S) :
    specialize c F (algebraMap S H s) = wittScalar c (towerBase c b V) s :=
  TowerPoint.sectionValue_scalar (F := framed F) (point c F) s

theorem specialize_coord (i : Fin d) :
    specialize c F ((JacksonLog.frame F).t i) = towerTeich c b V (Fin.castAdd m i) :=
  TowerPoint.sectionValue_coord (F := framed F) (point c F) i

theorem specialize_residue (x : E.obj) :
    θ (specialize c F (algebraMap R H ((1 : S) ⊗ₜ[ℤ] x))) = baseValue c F x := by
  refine (TowerPoint.sectionValue_reduce (F := framed F) (point c F) ((1 : S) ⊗ₜ[ℤ] x)).trans ?_
  rw [point_reduce, residue_tmul]
  simp

/-- Uniqueness of the integral point, with its actual residue and coordinates. -/
theorem specialize_original (x : E.obj) :
    specialize c F (algebraMap R H ((1 : S) ⊗ₜ[ℤ] x)) =
      liftWitt c F (fixedPoint c F x) := by
  let f : E.obj →+* W := (specialize c F).comp ((algebraMap R H).comp
    (Algebra.TensorProduct.includeRight («R» := ℤ) («A» := S)).toRingHom)
  have hx (i : Fin d) : f (F.x (X i)) = towerTeich c b V (Fin.castAdd m i) := by
    have hf := specialize_coord c F i
    rw [EtaleFrame.t, JacksonLog.frame_X] at hf
    exact hf
  have := kernel_complete c (towerBase c b V)
  have uniq := integralLift F θ IsIntegralPerfectoid.surjective_fontaineTheta
    (baseValue c F) (fun i => towerTeich c b V (Fin.castAdd m i))
    (fun i => (congrArg θ (hx i)).symm.trans (specialize_residue c F _))
  have e : f = (liftWitt c F).comp (fixedPoint c F) :=
    uniq.unique ⟨hx, specialize_residue c F⟩
      ⟨fun i => by rw [RingHom.comp_apply, fixedPoint_X, liftWitt_teich], liftWitt_residue c F⟩
  exact RingHom.congr_fun e x

theorem scalar_period (s : S) :
    periodScalars c (algebraMap S Ap s) = Starred.scalar c s := by
  have he : (periodScalars c).comp (algebraMap S Ap) = Starred.scalar c := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    exact (periodScalars_X c).trans (Starred.scalar_X c).symm
  exact RingHom.congr_fun he s

theorem specialize_tensor (s : S) (x : E.obj) :
    specialize c F (algebraMap R H (s ⊗ₜ[ℤ] x)) =
      liftWitt c F (hPoint c F (algebraMap R H (s ⊗ₜ[ℤ] x))) := by
  have ht : (s ⊗ₜ[ℤ] x) = algebraMap S R s * ((1 : S) ⊗ₜ[ℤ] x) := by
    change s ⊗ₜ[ℤ] x = (s ⊗ₜ[ℤ] (1 : E.obj)) * _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hPoint_tensor, RingHom.comp_apply, RingHom.comp_apply, scalar_period, map_mul,
    liftWitt_scalar, ht, map_mul, ← IsScalarTower.algebraMap_apply, map_mul, specialize_scalar,
    specialize_original, wittScalar_apply, towerScalars_eq]

/-- The section of the full Taylor presentation specializes to the actual h-adic
Jackson point after applying the inclusion of the coordinate tower. -/
theorem specialize_eq : specialize c F = (liftWitt c F).comp (hPoint c F) := by
  let I := Ideal.span {algebraMap S R h}
  have he : (specialize c F).comp (algebraMap R H) =
      ((liftWitt c F).comp (hPoint c F)).comp (algebraMap R H) := by
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s x => exact specialize_tensor c F s x
  have := kernel_complete c (towerBase c b V)
  have hl : I.map (algebraMap R H) ≤ (RingHom.ker θ).comap (specialize c F) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change θ (specialize c F (algebraMap R H (algebraMap S R h))) = 0
    rw [← IsScalarTower.algebraMap_apply, specialize_scalar, reduce_scalar c _ _
      (wittScalar_X c (towerBase c b V))]
    simp [Masullo.ADII.h]
  refine AdicCompletion.ringHom_ext (J := RingHom.ker θ) (Submodule.fg_span_singleton _)
    hl ?_ he
  rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← he, ← Ideal.comap_comap, ← Ideal.map_le_iff_le_comap]
  exact hl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
