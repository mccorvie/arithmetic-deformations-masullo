module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsExact

/-!
# Extracting and inserting a single row

Paper: Complete I.2.1.2.1, pp. 55–56. The string grading is retained when the
internal complex degree is fixed and moved to zero.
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

variable {m n : ℤ}

/-- A cochain restricted to one fixed internal degree. -/
def extract (q : ℤ) (h : q + n = m) (c : (P).total m) : (P₀ q).total n := by
  refine ⟨fun _ κ j S d => zeroAt ((G q).obj (κ.obj j)) d (c.val _ κ j S q), ?_⟩
  have hc := (P).mem_total.mp c.property
  apply (P₀ q).mem_total.mpr
  constructor
  · intro k κ j S d hd
    by_cases e : d = 0
    · subst e
      rw [hc.support κ j S q (fun a => hd ⟨a.1, by have := a.2; omega⟩)]
      exact map_zero (zeroAt ((G q).obj (κ.obj j)) 0)
    · exact (ModuleCat.subsingleton_of_isZero
        (isZero_single_obj_X (.up ℤ) 0 ((G q).obj (κ.obj j)) d e)).elim _ _
  · intro l k κ α j S d hS
    dsimp only
    rw [hc.natural κ α j S q hS]
    by_cases a : KeepsTo α j S
    · erw [ite_eq_left a, ite_eq_left a]
    · erw [ite_eq_right a, ite_eq_right a, map_zero]
      rfl

theorem extract_val (q : ℤ) (h : q + n = m) (c : (P).total m) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k+1)) (S : Finset (Fin (k+1))) (d : ℤ) :
    (extract F q h c).val k κ j S d =
      zeroAt ((G q).obj (κ.obj j)) d (c.val k κ j S q) := by rfl

/-- The inverse on the component of internal degree zero, placed in degree q. -/
def back (q : ℤ) (i : J) (d : ℤ) :
    ((P₀ q).A i).X 0 →ₗ[R] ((P).A i).X d :=
  if h : q = d then
    ((singleObjXSelf (.up ℤ) 0 ((G q).obj i)).hom ≫ ((F.obj i).XIsoOfEq h).hom).hom
  else 0

theorem back_ne (q : ℤ) (i : J) (d : ℤ) (h : q ≠ d) (x : ((P₀ q).A i).X 0) :
    back F q i d x = 0 := by
  erw [back, dite_eq_right h, LinearMap.zero_apply]

theorem zeroAt_back (q : ℤ) (i : J) (x : ((P₀ q).A i).X 0) :
    zeroAt ((G q).obj i) 0 (back F q i q x) = x := by
  erw [zeroAt_zero, back, dite_eq_left rfl, XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  exact ConcreteCategory.congr_hom (singleObjXSelf (.up ℤ) 0 ((G q).obj i)).hom_inv_id x

theorem back_zeroAt (q : ℤ) (i : J) (x : ((P).A i).X q) :
    back F q i q (zeroAt ((G q).obj i) 0 x) = x := by
  erw [zeroAt_zero, back, dite_eq_left rfl, XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  exact ConcreteCategory.congr_hom (singleObjXSelf (.up ℤ) 0 ((G q).obj i)).inv_hom_id x

/-- A single row, extended by zero in the other internal degrees. -/
@[expose] def insertRow (q : ℤ) (h : q + n = m) (c : (P₀ q).total n) : (P).total m := by
  refine ⟨fun _ κ j S d => back F q (κ.obj j) d (c.val _ κ j S 0), ?_⟩
  have hc := (P₀ q).mem_total.mp c.property
  apply (P).mem_total.mpr
  constructor
  · intro k κ j S d hd
    by_cases e : q = d
    · subst d
      rw [hc.support κ j S 0 (fun a => hd ⟨a.1, by have := a.2; omega⟩), map_zero]
    · exact back_ne F q _ d e _
  · intro l k κ α j S d hS
    dsimp only
    rw [hc.natural κ α j S 0 hS]
    by_cases a : KeepsTo α j S
    · erw [ite_eq_left a, ite_eq_left a]
    · erw [ite_eq_right a, ite_eq_right a, map_zero]

theorem extract_insert (q : ℤ) (h : q + n = m) (c : (P₀ q).total n) :
    extract F q h (insertRow F q h c) = c := by
  refine Subtype.ext (funext fun k => funext fun κ => funext fun j =>
    funext fun S => funext fun d => ?_)
  by_cases e : d = 0
  · subst e
    exact zeroAt_back F q _ _
  · exact (ModuleCat.subsingleton_of_isZero
      (isZero_single_obj_X (.up ℤ) 0 ((G q).obj (κ.obj j)) d e)).elim _ _

end Masullo.Complete.EInfinity.Holim.RowLimit
