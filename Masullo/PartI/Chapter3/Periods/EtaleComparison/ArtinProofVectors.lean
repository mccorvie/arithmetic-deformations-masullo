module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# A universal vector for an additive functor
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory

section
variable (p : ℕ) [Fact p.Prime] (F : AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2}) [F.Additive]

local notation "FieldLift" => (ULift (ZMod p) : Type 1)
local notation "R" => AddCommGrpCat.of FieldLift
local notation "A(" n ")" => AddCommGrpCat.of (Fin n → FieldLift)

private theorem scalar_character (f : R ⟶ R) :
    f = (f (ULift.up 1)).down.val • 𝟙 R := by
  apply ConcreteCategory.hom_ext
  intro x
  let a : FieldLift := f (ULift.up 1)
  have h : x.down.val • (ULift.up 1 : FieldLift) = x := by
    apply ULift.ext
    change x.down.val • (1 : ZMod p) = x.down
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  change f x = a.down.val • (x : FieldLift)
  conv => lhs; rw [← h]
  rw [map_nsmul]
  apply ULift.ext
  change x.down.val • a.down = a.down.val • x.down
  rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]

private theorem killed_value (x : F.obj R) : p • x = 0 := by
  have h : p • 𝟙 R = 0 := by
    apply ConcreteCategory.hom_ext
    intro y
    apply ULift.ext
    change p • y.down = (0 : ZMod p)
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hc := congrArg F.map h
  rw [F.map_nsmul, F.map_id, F.map_zero] at hc
  exact ConcreteCategory.congr_hom hc x

private def vector_inclusion {n : ℕ} (i : Fin n) : R ⟶ A(n) :=
  AddCommGrpCat.ofHom ({
    toFun := fun (a : FieldLift) => (Pi.single i a : Fin n → FieldLift)
    map_zero' := Pi.single_zero _
    map_add' := fun _ _ => Pi.single_add i _ _ } : FieldLift →+ (Fin n → FieldLift))

private theorem basis (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {n : ℕ} (h : Module.finrank (ZMod p) V = n) : ∃ b : Fin n → V, LinearIndependent (ZMod p) b := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod p) V h
  exact ⟨b, b.linearIndependent⟩

/-- The order of the value on the prime field determines a vector on
the corresponding power which is detected by every nonzero character. -/
theorem universal_vector {n : ℕ} (h : Nat.card (F.obj R) = p^n) :
    ∃ x : F.obj A(n), ∀ χ : A(n) ⟶ R, F.map χ x = 0 → χ = 0 := by
  have hp := Fact.out (p := p.Prime)
  have : Finite (F.obj R) := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ hp.ne_zero)
  let := Fintype.ofFinite (F.obj R)
  let := AddCommGroup.zmodModule (killed_value p F)
  have d : Module.finrank (ZMod p) (F.obj R) = n := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at h
    exact Nat.pow_right_injective hp.two_le h
  obtain ⟨b, hb⟩ := basis p (F.obj R) d
  let j : Fin n → (R ⟶ A(n)) := vector_inclusion p
  refine ⟨∑ i, F.map (j i) (b i), fun χ hχ => ?_⟩
  let c (i : Fin n) := ((j i ≫ χ) (ULift.up 1)).down
  have hj (i : Fin n) : j i ≫ χ = (c i).val • 𝟙 R := scalar_character p _
  have hc : ∀ i, c i = 0 := by
    apply Fintype.linearIndependent_iff.mp hb
    rw [map_sum] at hχ
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) hχ
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, hj, F.map_nsmul, F.map_id]
    change c i • b i = (c i).val • b i
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  apply ConcreteCategory.hom_ext
  intro z
  have hz : ∑ i, j i (z i) = z := Finset.univ_sum_single z
  change χ z = 0
  rw [← hz, map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [← ConcreteCategory.comp_apply, hj, hc, ZMod.val_zero, zero_smul]
  rfl

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
