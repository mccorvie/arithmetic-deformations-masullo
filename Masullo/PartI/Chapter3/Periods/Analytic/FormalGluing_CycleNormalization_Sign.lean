module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ShiftedResolution_Comparison
public import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# Sign of a cycle extension

Paper: Complete I.3.5.3.2–3, pp. 103–104. The differentials of the shifted resolution
are unchanged. In Mathlib's cocycle coordinates the contravariant connecting map
has a sign relative to splicing. We record it for each step in the actual resolution.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
open CategoryTheory Limits Abelian HomologicalComplex Support

universe u v w
variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
  {Q : A} (J : InjectiveResolution Q)

local notation "S" => shifted J.cocomplex

/-- The unsigned shift carries the cycle inclusion to the next one by the
original differential of the resolution. -/
theorem shifted_step (n : ℕ) :
    (S).toCycles (n+1) (n+2) ≫ (S).iCycles (n+2) = J.cocomplex.d n (n+1) :=
  ((S).toCycles_i _ _).trans (shifted_d_succ J.cocomplex n)

/-- One Yoneda splice from degree n to n+1 contributes the sign (-1)^(n+1)
when expressed using the unmodified resolution cocycles. -/
theorem shifted_splice_sign (n : ℕ) {z : (S).iCycles (n+1) ≫ (S).toCycles (n+1) (n+2) = 0}
    (h : (ShortComplex.mk _ _ z).ShortExact) :
    Int.negOnePow (↑(n+1 : ℕ)) • h.extClass.comp
      (J.extMk ((S).iCycles (n+1)) (n+1) rfl ((S).iCycles_d (n+1) (n+2)))
        (add_comm 1 n) =
      J.extMk ((S).iCycles (n+2)) (n+2) rfl ((S).iCycles_d (n+2) (n+3)) :=
  J.δ_extMk h ((S).iCycles (n+1)) (n+1) rfl (𝟙 _) (Category.comp_id _)
    ((S).iCycles (n+2)) ((shifted_step J n).trans (Category.id_comp _).symm) (n+2) rfl

end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
