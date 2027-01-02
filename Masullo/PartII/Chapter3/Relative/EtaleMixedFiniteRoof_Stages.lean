module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Quotient

/-!
# Termination of the finite product resolution

The number of successors of a vertex bounds how many successive
quotients can remain nonzero there.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

/-- At a vertex with no nonzero strict successors the quotient vanishes. -/
theorem next_zero (X : J ⥤ ModuleCat.{u} R) (i : J)
    (h : ∀ j, i < j → IsZero (X.obj j)) :
    IsZero (((next J R).obj X).obj i) := by
  let p := ((includeAll J R).app X).app i
  let r := proj X.obj i i le_rfl
  have hr : r ≫ p = 𝟙 _ := by
    refine gather_ext X.obj fun j e ↦ ?_
    rcases e.eq_or_lt with rfl | lt
    · erw [Category.assoc, include_split, Category.comp_id]
    · exact (h j lt).eq_of_tgt _ _
  let t := ((quotient J R).app X).app i
  have hz : p ≫ t = 0 := NatTrans.congr_app (include_quotient X) i
  have ht : t = 0 := by erw [← Category.id_comp t, ← hr, Category.assoc, hz, comp_zero]
  have e : (step_split X i).s ≫ t = 𝟙 _ := (step_split X i).s_g
  erw [IsZero.iff_id_eq_zero, ← e, ht, comp_zero]

/-- Iterated quotient functor. -/
@[expose] def stage (J : Type u) [PartialOrder J] (R : Type u) [CommRing R] :
    ℕ → (J ⥤ ModuleCat.{u} R) ⥤ (J ⥤ ModuleCat.{u} R)
  | 0 => 𝟭 _
  | n + 1 => stage J R n ⋙ next J R

instance stage_additive (n : ℕ) : (stage J R n).Additive := by
  induction n with
  | zero => exact inferInstanceAs (Functor.Additive (𝟭 (J ⥤ ModuleCat.{u} R)))
  | succ n ih => exact inferInstanceAs ((stage J R n) ⋙ next J R).Additive

variable [Finite J]

theorem stage_zero_at (X : J ⥤ ModuleCat.{u} R) (n : ℕ) (i : J)
    (h : (Set.Ici i).ncard ≤ n) : IsZero (((stage J R n).obj X).obj i) := by
  induction n generalizing i with
  | zero =>
    have hp := Set.ncard_pos (s := Set.Ici i) |>.mpr Set.nonempty_Ici
    exact (Nat.not_lt_of_ge h hp).elim
  | succ n ih =>
    refine next_zero ((stage J R n).obj X) i (fun j hj ↦ ih j ?_)
    have e := Set.ncard_lt_ncard (Set.Ici_ssubset_Ici.mpr hj)
    exact Nat.le_of_lt_succ (lt_of_lt_of_le e h)

/-- The resolution has a bound independent of the diagram. -/
theorem stage_zero (X : J ⥤ ModuleCat.{u} R) (n : ℕ)
    (h : (Set.univ : Set J).ncard ≤ n) : IsZero ((stage J R n).obj X) :=
  (Functor.isZero_iff _).mpr fun i ↦ stage_zero_at X n i
    ((Set.ncard_le_ncard (Set.subset_univ _)).trans h)

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
