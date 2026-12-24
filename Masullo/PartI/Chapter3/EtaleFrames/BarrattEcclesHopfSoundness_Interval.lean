module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Total
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# The cochains of the standard interval

In normalized coordinates the vertices give two copies of the ground ring
in degree zero and the oriented edge gives one copy in degree one.
The differential sends a pair of values to their difference.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Interval

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable (R : CommRingCat.{0})
local notation "M" => ModuleCat.of R R
local notation "V" => ModuleCat.of R (R × R)
local notation "c" => ComplexShape.up ℤ
local notation "I" => Functor.obj (single (ModuleCat R) c 0) M

/-- Coboundary on the two vertices. -/
@[expose] def difference : V ⟶ M :=
  ModuleCat.ofHom (LinearMap.snd R R R - LinearMap.fst R R R)

/-- The normalized cochain complex of the interval. -/
@[expose] def cochains : CochainComplex (ModuleCat.{0} R) ℤ :=
  double (difference R) (show (c).Rel 0 1 from rfl)

local notation "K" => cochains R

def vertices : (K).X 0 ≅ V :=
  doubleXIso₀ (difference R) (show (c).Rel 0 1 from rfl)

def edge : (K).X 1 ≅ M :=
  doubleXIso₁ (difference R) (show (c).Rel 0 1 from rfl) (by decide)

theorem differential : (K).d 0 1 = (vertices R).hom ≫ difference R ≫ (edge R).inv :=
  double_d (difference R) (show (c).Rel 0 1 from rfl) (by decide)

theorem outside (i : ℤ) (hi : i ≠ 0) (hj : i ≠ 1) : Limits.IsZero ((K).X i) :=
  isZero_double_X (difference R) (show (c).Rel 0 1 from rfl) i hi hj

private def both : M ⟶ V := ModuleCat.ofHom (LinearMap.id.prod LinearMap.id)

private def proj (b : Bool) : V ⟶ M :=
  if b then ModuleCat.ofHom (LinearMap.snd R R R) else ModuleCat.ofHom (LinearMap.fst R R R)

private def second : M ⟶ V :=
  ModuleCat.ofHom ((0 : R →ₗ[R] R).prod LinearMap.id)

private theorem both_diff : both R ≫ difference R = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact sub_self x

private theorem both_proj (b : Bool) : both R ≫ proj R b = 𝟙 M := by cases b <;> rfl

private theorem diff_second :
    difference R ≫ second R + proj R false ≫ both R = 𝟙 V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a,b⟩
  apply Prod.ext
  · exact zero_add a
  · exact sub_add_cancel b a

private theorem second_diff : second R ≫ difference R = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact sub_zero x

/-- The constant cochain with the given value. -/
def constant : I ⟶ K :=
  mkHomFromSingle («K» := K) (j := 0) (both R ≫ (vertices R).inv) (by
    intro j h
    obtain rfl : j = 1 := h.symm
    rw [differential, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      both_diff, Limits.zero_comp])

/-- Evaluation at the chosen endpoint. -/
def endpoint (b : Bool) : K ⟶ I :=
  mkHomToSingle («K» := K) (j := 0) ((vertices R).hom ≫ proj R b) (by
    intro i _
    rw [show (K).d i 0 = 0 from double_d_eq_zero₁ (difference R)
      (show (c).Rel 0 1 from rfl) i 0 (by decide), Limits.zero_comp])

private theorem constant_zero :
    (constant R).f 0 = (singleObjXSelf c 0 M).hom ≫ both R ≫ (vertices R).inv :=
  mkHomFromSingle_f _ _

private theorem endpoint_zero (b : Bool) :
    (endpoint R b).f 0 = (vertices R).hom ≫ proj R b ≫ (singleObjXSelf c 0 M).inv := by
  rw [endpoint, mkHomToSingle_f, Category.assoc]

theorem constant_endpoint (b : Bool) : constant R ≫ endpoint R b = 𝟙 _ := by
  apply from_single_hom_ext
  rw [comp_f, constant_zero, endpoint_zero, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← Category.assoc (both R), both_proj, Category.id_comp,
    Iso.hom_inv_id, id_f]

/-- A pair of vertex values defines a degree-zero cochain. -/
def values (a b : R) : (K).X 0 := (vertices R).inv (a,b)

theorem values_endpoint (a b : R) (t : Bool) :
    (endpoint R t).f 0 (values R a b) = (if t then b else a : R) := by
  rw [endpoint_zero, values, ← ModuleCat.comp_apply, Iso.inv_hom_id_assoc]
  cases t <;> rfl

private def shrink (i j : ℤ) : (K).X i ⟶ (K).X j :=
  if h : i = 1 ∧ j = 0 then
    ((K).XIsoOfEq h.1).hom ≫ (edge R).hom ≫ second R ≫ (vertices R).inv ≫
      ((K).XIsoOfEq h.2).inv
  else 0

private theorem shrink_edge :
    shrink R 1 0 = (edge R).hom ≫ second R ≫ (vertices R).inv := by
  simp [shrink]

private theorem at_zero :
    𝟙 ((K).X 0) = (K).d 0 1 ≫ shrink R 1 0 + (endpoint R false).f 0 ≫ (constant R).f 0 := by
  rw [differential, shrink_edge, endpoint_zero, constant_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h := congrArg (fun f => (vertices R).hom ≫ f ≫ (vertices R).inv) (diff_second R)
  simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
    Iso.hom_inv_id] using h.symm

private theorem at_one : 𝟙 ((K).X 1) = shrink R 1 0 ≫ (K).d 0 1 := by
  rw [shrink_edge, differential, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc (second R), second_diff, Category.id_comp, Iso.hom_inv_id]

/-- Contract the oriented edge onto the first vertex. -/
def contraction : Homotopy (𝟙 (K)) (endpoint R false ≫ constant R) where
  hom := shrink R
  zero i j h := by
    rw [shrink, dite_eq_right]
    rintro ⟨rfl,rfl⟩
    exact h rfl
  comm i := by
    rw [id_f, comp_f]
    by_cases h : i = 0
    · subst i
      rw [dNext_eq _ (show (c).Rel 0 1 from rfl), prevD_eq _ (show (c).Rel (-1) 0 from by decide),
        show shrink R 0 (-1) = 0 by simp [shrink], Limits.zero_comp, add_zero]
      exact at_zero R
    by_cases g : i = 1
    · subst i
      have z := (isZero_single_obj_X c 0 M 1 (by decide)).eq_of_tgt ((endpoint R false).f 1) 0
      rw [dNext_eq _ (show (c).Rel 1 2 from rfl), prevD_eq _ (show (c).Rel 0 1 from rfl),
        show shrink R 2 1 = 0 by simp [shrink], Limits.comp_zero, zero_add, z,
        Limits.zero_comp, add_zero]
      exact at_one R
    exact (outside R i h g).eq_of_src _ _

/-- The inclusion of the constants is a chain homotopy equivalence. -/
@[expose] def equiv : HomotopyEquiv (I) (K) where
  hom := constant R
  inv := endpoint R false
  homotopyHomInvId := Homotopy.ofEq (constant_endpoint R false)
  homotopyInvHomId := (contraction R).symm

theorem quasiIso : QuasiIso (constant R) := (equiv R).quasiIso_hom

end Masullo.Complete.EInfinity.Interval
