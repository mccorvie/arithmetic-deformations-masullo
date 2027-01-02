module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Diagram
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-!
# A strict model for the unit of derived completion

Retain the augmentation of the resolved Čech Hom complex. The
comparison with derived completion is normalized on the actual unit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits DerivedCategory DerivedCompletion CoherentChange
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {I : Type} [SmallCategory I] {R : Type} [CommRing R] {n : ℕ} (b : Fin n → R)
local notation "M" => (ModuleCat R : Type 1)
local notation "C₀" => derivedCompletionFunctor R b
local notation "η" => derivedCompletionUnit R b

local notation "Ch" => CochainComplex M ℤ
local notation "F" => (Stacks.Injectives.kInjectiveResolutionFunctor M ⋙ cechHom R b)
local notation "u" => cechHomResolvedUnit R b

/-- The resolution comparison adjusted to the canonical reflection unit. -/
@[expose] def resolutionIso : (F) ⋙ Q ≅ Q ⋙ C₀ :=
  cechHomResolvedIso R b ≪≫ Functor.isoWhiskerLeft Q (cechUnitToDerivedCompletionUnitIso R b)

theorem resolution_unit (X : Ch) :
    Q.map ((u).app X) ≫ (resolutionIso b).hom.app X = (η).app (Q.obj X) := by
  erw [resolutionIso, Iso.trans_hom, NatTrans.comp_app, ← Category.assoc,
    Q_map_cechHomResolvedUnit_comp, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  exact NatTrans.congr_app (cechUnit_comp_toDerivedCompletionUnitIso R b) _

theorem resolution_completion (X : Ch) : Presents b (Q.map ((u).app X)) :=
  ⟨((resolutionIso b).app X).symm,
    (Iso.comp_inv_eq _).mpr (resolution_unit b X).symm⟩

variable {X Y : CochainComplex (ModuleCat.{0} R) ℤ} {b}

theorem resolved_quasi {f : X ⟶ Y} (h : Presents b (Q.map f)) :
    QuasiIso ((F).map f) :=
  (isIso_Q_map_iff_quasiIso _ _).mp ((NatIso.isIso_map_iff (resolutionIso b) f).mpr h.inverted)

theorem target_quasi {f : X ⟶ Y} (h : Presents b (Q.map f)) :
    QuasiIso ((u).app Y) := by
  obtain ⟨e, _⟩ := h
  have hy := DerivedCompleteRecurrence.isDerivedComplete_of_iso e
    ((derivedCompletion_isReflection R b).1 _)
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  rw [← isIso_comp_right_iff _ ((resolutionIso b).hom.app Y), resolution_unit]
  exact derivedCompletionUnit_isIso R b _ hy

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
