module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness_Homotopy

/-!
# Uniqueness after descent along contractible strings

Paper: Complete I.3.5.3.1, pp. 102–103. When every category of string choices has a contraction over its base strings, naturally equivalent pullbacks detect a natural equivalence of the original diagrams.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

open SSet.HomotopyCategory

theorem Equivalent.trans {Q K : SSet.{u}} [Quasicategory Q] {F G H : K ⟶ Q}
    (a : Equivalent Q F G) (b : Equivalent Q G H) : Equivalent Q F H := by
  obtain ⟨e,he⟩ := a
  obtain ⟨d,hd⟩ := b
  have := he.isIso_homotopyCategoryHomMk
  have := hd.isIso_homotopyCategoryHomMk
  obtain ⟨c,hc⟩ := homMk_surjective (homMk e ≫ homMk d)
  exact ⟨c,(Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    (by rw [hc]; infer_instance)⟩

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

namespace Strings
variable {n m : ℕ}

variable {Q : SSet.{u}} [Quasicategory Q] {F G : nerve D ⟶ Q}

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Detect equivalence of whole functors
after adjoining the auxiliary choices used in operator descent. -/
theorem detect_equivalence (hc : ∀ k : ℕ, Nonempty (Contraction P k))
    (h : Equivalent Q (nerveMap P ≫ F) (nerveMap P ≫ G)) :
    Equivalent Q F G := by
  obtain ⟨e,he⟩ := h
  have v : Nonempty (Vertical (projectRows P ≫ relative (𝟭 D) F (inverts_id F))
      (projectRows P ≫ relative (𝟭 D) G (inverts_id G))) := by
    rw [project_relative, project_relative]
    exact ⟨relative_homotopy P (inverts_pre P F) (inverts_pre P G) e he⟩
  obtain ⟨t,⟨a⟩,⟨b⟩⟩ := compare_ends (projectRows P) (projectRows_weak P hc) v.some
  have h₀ := read_equiv Q (marks (𝟭 D)) a
  have h₁ := read_equiv Q (marks (𝟭 D)) b
  rw [read_relative] at h₀ h₁
  exact h₀.trans (Rigid.reverse h₁)

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
