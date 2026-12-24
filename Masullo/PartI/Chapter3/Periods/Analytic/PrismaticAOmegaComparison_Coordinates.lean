module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Constants

/-!
# Checking constants on a single finite stage

The geometric input can be separated from the passage to the pro-object.
For a function on the base affinoid, the finite table in degree zero
should read the pullback by the finite Kummer map. Only its value after
inclusion into the generic direct limit is needed.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

private theorem constant_scalar (V : C) :
    (integralBase S Γ c b).app (op ((ν S).obj V)) =
      (CommRingCat.ofHom b ≫ Γ.map (terminal.from V).op) ≫
        (Pro.atConstant Γ.rightOp V).unop := by
  let t := IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))
  have ht : t.from ((ν S).obj V) = (ν S).map (terminal.from V) := t.hom_ext _ _
  rw [integralBase_app]
  erw [ht, Category.assoc, Category.assoc]
  exact congrArg (fun g => CommRingCat.ofHom b ≫ g)
    (congrArg Quiver.Hom.unop ((Pro.extendConst Γ.rightOp).hom.naturality (terminal.from V)))

variable {Y : (objects S).FullSubcategory} (V : Stages Y.obj ℕᵒᵖ)

/-- Restriction of a section from the zeroth finite stage along the projection. -/
@[expose] def stageRestriction :
    Γ.obj (op (V.F.obj (op 0))) ⟶ (integralPresheaf S Γ).obj (op Y) :=
  ((Pro.extend Γ.rightOp).map (V.π.app (op 0)) ≫
    (Pro.extendConst Γ.rightOp).hom.app (V.F.obj (op 0))).unop

private theorem scalar_stage :
    (integralBase S Γ c b).app (op Y) =
      (CommRingCat.ofHom b ≫ Γ.map (terminal.from (V.F.obj (op 0))).op) ≫
        stageRestriction S Γ V := by
  let f : Y ⟶ (ν S).obj (V.F.obj (op 0)) := ObjectProperty.homMk (V.π.app (op 0))
  have he := (integralBase S Γ c b).naturality f.op
  rw [constant_scalar, Category.assoc] at he
  exact (Category.id_comp _).symm.trans he

end

section

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "Γ" => analyticPlus X
local notation "b" => EnlargedKummer.coeff c F
local notation "O" => 𝒪[Cyclo.C c]
local notation "β" => integralBase S Γ c (analyticScalars c (affineGenericScalars c E) hn)
local notation "geom" => geometricScalars c (TiltedCech.affineGenericBase c E)
local instance chartScalarLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

private theorem analytic_stage {Y : (objects S).FullSubcategory} (V : Stages Y.obj ℕᵒᵖ) :
    (β).app (op Y) = (CommRingCat.ofHom (affineGenericScalars c E) ≫
      adicPlus.map (V.F.obj (op 0)).π.op) ≫ stageRestriction S Γ V := by
  erw [scalar_stage S Γ c (analyticScalars c (affineGenericScalars c E) hn) V]
  let A := V.F.obj (op 0)
  change ((CommRingCat.ofHom (affineGenericScalars c E) ≫
      adicPlus.map (⊤_ (AnalyticEtale X)).π.op) ≫
      adicPlus.map ((AnalyticEtale.toAdic X).map (terminal.from A)).op) ≫ _ = _
  rw [Category.assoc (CommRingCat.ofHom _) _ (adicPlus.map _), ← adicPlus.map_comp,
    ← op_comp, AnalyticEtale.w]

/-- The geometric coordinate used in both finite-stage calculations. -/
@[expose] def affineCoordinate (y : adicPlus.obj (op X)) : (affineChart c E).R :=
  (chartFunctions (affineChart c E)).hom (show (X).obj.plusSubring ⊤ from y).val

private theorem normalized_coordinate
    (hc : geometricScalars c (FixedCech.affineGenericBase c E) = geom) (x : O) :
    affineCoordinate c (E := E) (affineGenericScalars c E x) =
      affineGeneric.coefficient c E (EnlargedKummer.formalEquiv c F (b x)) := by
  rw [affineGenericScalars_eq, hc]
  exact TiltedCech.geometricCoordinate_eq_coeff c F x

section Enlarged

variable (s : Set.Ici (F.completedUnits (.period c)))
local notation "U" => periodUnits c F s
local notation "Z" => periodFibrePowers c F s 0
local notation "V" => PowerPresentation.W Z
local notation "H" => (Fin 0 → gamma (p : ℕ) s.val.card O)

/-- The tower normalization follows from the scalar chart identification
and the degree-zero table formula on integral base functions. -/
theorem PeriodCech.integralScalars_of_coordinates
    (hc : geometricScalars c (FixedCech.affineGenericBase c E) = geom)
    (ht : ∀ (y : adicPlus.obj (op X)) (g : H),
      (periodNerveIntegral c F s 0 (stageRestriction S Γ V
        (adicPlus.map ((V).F.obj (op 0)).π.op y)) g).val =
      intoK c b U 0 (periodMap c F s 0 (affineCoordinate c (E := E) y))) :
    PeriodCech.IntegralScalars c F s := by
  intro x g
  rw [analytic_stage c V, towerBase_eq c b U 0, toCompleted_base]
  apply congrArg (finish c b U)
  apply Subtype.ext
  exact (ht (affineGenericScalars c E x) g).trans (by
    erw [normalized_coordinate c F hc, periodMap_model, RingEquiv.symm_apply_apply]
    rfl)

end Enlarged

section Fixed

local notation "U" => frameUnits c F
local notation "Z" => frameFibrePowers c F 0
local notation "V" => PowerPresentation.W Z
local notation "H" => (Fin 0 → gamma (p : ℕ) (VerySmallFrame.d F) O)

/-- The identical finite-stage criterion for the fixed-frame integral scalar. -/
theorem FixedCech.integral_of_coordinates
    (hc : geometricScalars c (FixedCech.affineGenericBase c E) = geom)
    (ht : ∀ (y : adicPlus.obj (op X)) (g : H),
      (FixedCech.frameNerveIntegral c E F 0 (stageRestriction S Γ V
        (adicPlus.map ((V).F.obj (op 0)).π.op y)) g).val =
      intoK c b U 0 (frameMap c F 0 (affineCoordinate c (E := E) y)))
    (x : O) (g : H) :
    finish c b U (FixedCech.frameNerveIntegral c E F 0 (((β).app (op (Z).Z)).hom x) g) =
      towerBase c b U x := by
  rw [analytic_stage c V, towerBase_eq c b U 0, toCompleted_base]
  apply congrArg (finish c b U)
  apply Subtype.ext
  exact (ht (affineGenericScalars c E x) g).trans (by
    erw [normalized_coordinate c F hc, frameMap_model, RingEquiv.symm_apply_apply]
    rfl)

end Fixed

end

end Masullo.Foundations.PrismaticSite.AOmega
