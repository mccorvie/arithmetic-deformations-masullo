module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsExtract

/-!
# The leading row of a differential

Paper: Complete I.2.1.2.1, pp. 55–56. At the first internal degree which can be
nonzero, only the differential in the direction of the strings survives.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
local notation "P" => System.ofFunctor F
local notation "G" q:max => F ⋙ HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q
local notation "P₀" q:max => zeroSystem (G q)

variable {m n q : ℤ}

/-- Vanishing below a fixed internal degree. -/
@[expose] def Above (q : ℤ) (c : (P).total m) : Prop :=
  ∀ (d : ℤ), d < q → ∀ (k : ℕ) (κ : ComposableArrows J k)
    (j : Fin (k+1)) (S : Finset (Fin (k+1))), c.val k κ j S d = 0

theorem insert_above (h : q + n = m) (x : (P₀ q).total n) :
    Above F q (insertRow F q h x) :=
  fun d hd _ _ _ _ => back_ne F q _ d hd.ne' _

section
variable {k : ℕ} {j t : Fin (k+1)} {S : Finset (Fin (k+1))}

private theorem size_left (ht : t ∈ S) (h : {s ∈ S | t < s} = ∅) :
    #{s ∈ S | s < t} + 1 = #S := by
  have e : {s ∈ S | s < t} = S.erase t := by
    ext a
    simp only [mem_filter, mem_erase]
    refine ⟨fun z => ⟨z.2.ne, z.1⟩, fun z => ⟨z.2, lt_of_le_of_ne ?_ z.1⟩⟩
    exact le_of_not_gt (fun l => notMem_empty a (h ▸ mem_filter.mpr ⟨z.2,l⟩))
  rw [e, card_erase_add_one ht]

theorem action_zero (h : q + n = m) (c : (P).total m)
    (κ : ComposableArrows J k) (hS : S ⊆ Iio j) (hcard : (#S : ℤ) = n+1) (ht : t ∈ S) :
    (P₀ q).act κ t j {s ∈ S | t < s} (n - #{s ∈ S | s < t}) 0
      ((extract F q h c).val k κ t {s ∈ S | s < t} (n - #{s ∈ S | s < t})) =
    zeroAt ((G q).obj (κ.obj j)) 0
      ((P).act κ t j {s ∈ S | t < s} (m - #{s ∈ S | s < t}) q
        (c.val k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t}))) := by
  erw [System.ofFunctor_act, System.ofFunctor_act]
  by_cases e : {s ∈ S | t < s} = ∅
  · have hs := size_left ht e
    have hj := (mem_Iio.mp (hS ht)).le
    erw [e, show n - #{s ∈ S | s < t} = 0 by omega, show m - #{s ∈ S | s < t} = q by omega,
      strictAct_empty _ _ hj, strictAct_empty _ _ hj, extract_val]
    exact zeroAt_natural ((G q).map (κ.map (homOfLE hj))) 0 _
  · erw [strictAct_of_ne _ _ _ _ e, strictAct_of_ne _ _ _ _ e]
    exact (map_zero (zeroAt ((G q).obj (κ.obj j)) 0)).symm

end

theorem extract_diff (h : q + n = m) (c : (P).total m) (hc : Above F q c) :
    (P₀ q).diffHom n (extract F q h c) =
      extract F q (show q + (n+1) = m+1 by omega) ((P).diffHom m c) := by
  let a := (P₀ q).diffHom n (extract F q h c)
  let b := extract F q (show q + (n+1) = m+1 by omega) ((P).diffHom m c)
  refine Subtype.ext (funext fun k => funext fun κ => funext fun j =>
    funext fun S => funext fun d => ?_)
  by_cases e : d = 0
  swap
  · exact (ModuleCat.subsingleton_of_isZero
      (isZero_single_obj_X (.up ℤ) 0 ((G q).obj (κ.obj j)) d e)).elim _ _
  subst d
  by_cases e : S ⊆ Iio j ∧ 0 + (#S : ℤ) = n+1
  swap
  · exact ((P₀ q).mem_total.mp a.property |>.support κ j S 0 e).trans
      ((P₀ q).mem_total.mp b.property |>.support κ j S 0 e).symm
  have hu : (extract F q h c).val k κ j S (0-1) = 0 :=
    (ModuleCat.subsingleton_of_isZero
      (isZero_single_obj_X (.up ℤ) 0 ((G q).obj (κ.obj j)) (0-1) (by norm_num))).elim _ _
  erw [extract_val]
  change (P₀ q).diff n (extract F q h c).val k κ j S 0 =
    zeroAt ((G q).obj (κ.obj j)) 0 ((P).diff m c.val k κ j S q)
  rw [System.diff_apply _ _ _ _ _ _ _ e.1 e.2, System.diff_apply _ _ _ _ _ _ _ e.1
    (by have := e.2; omega)]
  unfold System.diffAt
  erw [hu, hc (q-1) (by omega) k κ j S, map_zero, map_zero, map_zsmul_unit, map_sub,
    map_zero, map_sum]
  refine congrArg (_ • ·) (congrArg (0 - ·) (sum_congr rfl fun t ht => ?_))
  erw [map_zsmul_unit, map_sub, extract_val,
    action_zero F h c κ e.1 (by have := e.2; omega) ht]
  rfl

end Masullo.Complete.EInfinity.Holim.RowLimit
