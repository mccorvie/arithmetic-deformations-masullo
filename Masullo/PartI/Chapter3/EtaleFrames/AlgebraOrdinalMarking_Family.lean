module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalMarking_Lift

/-!
# A family of mapping spaces

Paper: Complete I.3.5.5.1, pp. 107–108. View each diagram on the algebra category as a coherent family of diagrams on the indexing category.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)

local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U
local notation "jbase" K:max => join.inr Δ[0] K

variable {Z : SSet.{1}} (f : Z ⊗ K ⟶ X)

/-- Substitute a family of arguments in a functor. -/
@[expose] def substitution (Y : SSet.{1}) :
    (ihom X).obj Y ⟶ (ihom K).obj ((ihom Z).obj Y) :=
  curry (curry (lift ((Z ◁ fst _ _) ≫ f) (snd _ _ ≫ snd _ _) ≫ (ihom.ev X).app Y))

theorem substitution_vertex (p : X ⟶ Y) :
    (substitution f Y).app _ (ℒ p) = ℒ (curry (f ≫ p)) := by
  refine (Equiv.eq_symm_apply _).2 ?_
  refine (ihomObj₀Equiv_app _ _).trans ?_
  rw [substitution, uncurry_curry, ← curry_natural_left]
  have h : (Z ◁ lift (𝟙 K) (SSet.const (ℒ p))) ≫
      lift ((Z ◁ fst _ _) ≫ f) (snd _ _ ≫ snd _ _) =
      lift f (𝟙 (Z ⊗ K)) ≫ X ◁ (SSet.const (ℒ p) : Z ⊗ K ⟶ _) := by
    ext : 1 <;> simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← Category.assoc, h, Category.assoc, ← uncurry_eq, const_ihomObj₀Equiv_symm,
    uncurry_curry, lift_fst_assoc]

theorem substitution_eval (k : K _⦋0⦌) :
    substitution f Y ≫ evalAt k _ = (pre (lift (𝟙 Z) (SSet.const k) ≫ f)).app Y := by
  rw [substitution, curry_evalAt, ← curry_natural_left]
  apply uncurry_injective
  rw [uncurry_curry, ← Category.id_comp ((pre _).app Y), uncurry_pre_app, uncurry_id_eq_ev,
    ← Category.assoc]
  congr 1

theorem substitution_section (k : K _⦋0⦌) (g : X ⟶ Z)
    (h : g ≫ lift (𝟙 Z) (SSet.const k) ≫ f = 𝟙 X) :
    substitution f Y ≫ evalAt k _ ≫ (pre g).app Y = 𝟙 _ := by
  rw [← Category.assoc, substitution_eval, ← NatTrans.comp_app, ← pre_map, h, pre_id]
  rfl

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
