module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Terminal
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Renaming

/-!
# All subcomplexes of an empty level vanish

Paper: Complete I.3.5.3.1, pp. 102–103. Both the integral restriction of the source and the divided
target are zero on the empty chart. Their inclusions are isomorphisms.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty

open CategoryTheory CategoryTheory.Limits Masullo.ADII.Higher HomologicalComplex

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

open Levels

theorem sublevel_sub (M : Family (terminal R)) (I : FintypeCat.{0}) (j : ℤ) :
    Subsingleton ((M.level I).X j) :=
  ⟨fun _ _ => Subtype.ext (show (_ : (blank R).X j) = _ from Subsingleton.elim _ _)⟩

theorem sublevel_zero (M : Family (terminal R)) (I : FintypeCat.{0}) :
    IsZero (M.level I) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.Hom.ext
  funext j
  have := sublevel_sub R M I j
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)

theorem zero_iso {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y)
    (h : IsZero X) (k : IsZero Y) : IsIso f := by
  rw [show f = (h.iso k).hom from h.eq_of_src _ _]
  infer_instance

theorem incl_iso (M : Family (terminal R)) (I : FintypeCat.{0}) : IsIso (M.incl I) :=
  zero_iso _ (sublevel_zero R M I) (blank_zero R)

theorem sublevel_positive (M : Family (terminal R)) : M.Positive := by
  apply M.positive_of_incl
  intro I _
  have := incl_iso R M I
  infer_instance

end Masullo.Complete.EInfinity.OperatorEmpty
