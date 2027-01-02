module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity_Currying

/-!
# Lifting a family to the full subcategory

Paper: Complete I.3.5.3.1, pp. 102–103. A simplicial homotopy with endpoints in a full subcategory takes all its parameters into that subcategory.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Arity

open CategoryTheory SSet TauCeti
open scoped Simplicial CategoryTheory.Prod
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open SSet.HomotopyCategory

variable {K X : SSet.{1}}
local notation "B" => nerve (FinPointed : Type 1)
local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

theorem lift_full {P : X _⦋0⦌ → Prop}
    (f g : K ⟶ X.fullEnhancedSubcategory P) (v : K ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ v = f ≫ (X.fullEnhancedSubcategory P).ι)
    (h₁ : ι₁ ≫ v = g ≫ (X.fullEnhancedSubcategory P).ι) :
    Subcomplex.range v ≤ X.fullEnhancedSubcategory P := by
  refine (range_le_fullEnhancedSubcategory_iff _ _).mpr ?_
  rintro ⟨x,i⟩
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · change P ((ι₀ ≫ v).app _ x)
    rw [h₀]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (f.app _ x).property
  · change P ((ι₁ ≫ v).app _ x)
    rw [h₁]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (g.app _ x).property

variable (q : X ⟶ B)

/-- Include an algebra section in the mapping simplicial set. -/
@[expose] def includeSections : (inertSections q : SSet) ⟶ (ihom B).obj X :=
  (inertSections q).ι ≫ (coherentSections q).ι

instance includeSections_mono : Mono (includeSections q) := by
  unfold includeSections
  infer_instance

theorem lift_inert (f g : K ⟶ (inertSections q : SSet)) (v : K ⊗ Δ[1] ⟶ (ihom B).obj X)
    (h₀ : ι₀ ≫ v = f ≫ includeSections q)
    (h₁ : ι₁ ≫ v = g ≫ includeSections q)
    (h : Subcomplex.range v ≤ coherentSections q) :
    ∃ H : SSet.Homotopy f g, H.h ≫ includeSections q = v := by
  let w := Subcomplex.lift v h
  have hw : w ≫ (coherentSections q).ι = v := Subcomplex.lift_ι _ _
  have a : ι₀ ≫ w = f ≫ (inertSections q).ι := by
    rw [← cancel_mono (coherentSections q).ι, Category.assoc, hw, Category.assoc]
    exact h₀
  have b : ι₁ ≫ w = g ≫ (inertSections q).ι := by
    rw [← cancel_mono (coherentSections q).ι, Category.assoc, hw, Category.assoc]
    exact h₁
  let u := Subcomplex.lift w (lift_full f g w a b)
  have hu : u ≫ (inertSections q).ι = w := Subcomplex.lift_ι _ _
  refine ⟨SSet.Homotopy.mk' u ?_ ?_, ?_⟩
  · erw [← cancel_mono (inertSections q).ι, Category.assoc, hu, a]
  · erw [← cancel_mono (inertSections q).ι, Category.assoc, hu, b]
  · erw [SSet.Homotopy.mk'_h, includeSections, ← Category.assoc, hu, hw]

end Masullo.Complete.EInfinity.OperatorDescent.Arity
