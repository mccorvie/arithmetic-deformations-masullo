module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Total
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import StacksFrontier.Algebra.Homology.TotalSingleRow

/-!
# The outer cone of a double complex

We totalize in the order of the resolution and then the alternating
cochains. The sign on the latter differential changes when the first
summand of the cone is shifted.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex₂
open CochainComplex Preadditive

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

local notation "Z" => ComplexShape.up ℤ
local notation "T" => totalFunctor B Z Z Z
variable {K L : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (f : K ⟶ L)

/-- Inclusion of the shifted summand after totalization. -/
@[expose] def left (n m : ℤ) (h : n + (-1) = m) :
    (K.total Z).X n ⟶ (total (mappingCone f) Z).X m :=
  K.totalDesc fun p q hpq =>
    ((mappingCone.inl f).v p (p + (-1)) rfl).f q ≫
      ιTotal (mappingCone f) Z _ q m (by change p + q = n at hpq; dsimp; omega)

@[reassoc]
theorem inc_left (p q n m : ℤ) (hpq : p + q = n) (h : n + (-1) = m) (i : ℤ)
    (hi : p + (-1) = i) :
    K.ιTotal Z p q n hpq ≫ left f n m h =
      ((mappingCone.inl f).v p i hi).f q ≫ ιTotal (mappingCone f) Z i q m (by dsimp; omega) := by
  subst i
  exact ι_totalDesc _ _ _ _ _

/-- Inclusion of the unshifted summand after totalization. -/
@[expose] def right : L.total Z ⟶ total (mappingCone f) Z :=
  (T).map (mappingCone.inr f)

@[reassoc]
theorem inc_right (p q n : ℤ) (hpq : p + q = n) :
    L.ιTotal Z p q n hpq ≫ (right f).f n =
      ((mappingCone.inr f).f p).f q ≫ ιTotal (mappingCone f) Z p q n hpq :=
  ιTotal_map L (mappingCone f) (mappingCone.inr f) Z p q n hpq

@[reassoc]
theorem left_d (i j k : ℤ) (hij : i + (-1) = j) (hik : k + (-1) = i) :
    left f i j hij ≫ (total (mappingCone f) Z).d j i =
      (total.map f Z).f i ≫ (right f).f i - (K.total Z).d i k ≫ left f k i hik := by
  apply total.hom_ext
  intro p q h
  change p + q = i at h
  rw [inc_left_assoc f p q i j h hij (p - 1) (by omega),
    StacksDraft.TotalSingleRow.ιTotal_d_up_ℤ' _ (p - 1) p q (q+1) j i
      (by omega) rfl (by omega) (by omega), comp_add, ← assoc, ← comp_f,
    mappingCone.inl_v_d f p (p-1) (p+1) (by omega) (by omega),
    sub_f_apply, comp_f, comp_f, sub_comp, comp_sub]
  rw [ιTotal_map_assoc, inc_right, ← assoc (K.ιTotal _ _ _ _ _),
    StacksDraft.TotalSingleRow.ιTotal_d_up_ℤ' _ p (p+1) q (q+1) i k rfl rfl h (by omega),
    add_comp]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, assoc]
  rw [inc_left f (p+1) q k i _ hik p (by omega), inc_left f p (q+1) k i _ hik (p-1) (by omega),
    HomologicalComplex.Hom.comm_assoc, Int.negOnePow_sub, Int.negOnePow_one]
  simp
  abel

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
