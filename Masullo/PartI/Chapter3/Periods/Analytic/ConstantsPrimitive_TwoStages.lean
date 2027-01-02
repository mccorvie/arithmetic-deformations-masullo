module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Arrow

/-!
# Kernel and cokernel at the first two stages

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
At the first stage only injectivity up to the annihilator is needed.
At the second stage only surjectivity up to the same annihilator is needed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory

variable {A : Type 1} [CommRing A]
    {X Y X₁ Y₁ X₂ Y₂ Z : ModuleCat.{1} A}

/-- A cohomology class in the target at the limit may be read at the
second level, lifted there and then reduced to the first level. The
image condition exactly supplies the source class at the limit. -/
theorem killsDefect.of_two_stages {x : A}
    (f : X ⟶ Y) (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (u : X ⟶ X₁) (v : Y ⟶ Y₁) (w : Z ⟶ Y) (t : Z ⟶ Y₂)
    (r : X₂ ⟶ X₁) (s : Y₂ ⟶ Y₁)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Surjective w)
    (h₁ : u ≫ f₁ = f ≫ v) (h₂ : r ≫ f₁ = f₂ ≫ s) (h₃ : t ≫ s = w ≫ v)
    (hr : ∀ a : X₂, ∃ b : X, u b = r a)
    (hi : ∀ a : X₁, f₁ a = 0 → x • a = 0)
    (hs : ∀ b : Y₂, ∃ a : X₂, f₂ a = x • b) :
    killsDefect x f := by
  constructor
  · intro a ha
    apply hu
    rw [map_smul, map_zero]
    apply hi
    exact (ConcreteCategory.congr_hom h₁ a).trans
      (show v (f a) = 0 by rw [ha, map_zero])
  · intro b
    obtain ⟨z,rfl⟩ := hw b
    obtain ⟨a,ha⟩ := hs (t z)
    obtain ⟨c,hc⟩ := hr a
    refine ⟨c, hv ?_⟩
    have h₄ : f₁ (u c) = v (f c) := ConcreteCategory.congr_hom h₁ c
    have h₅ : f₁ (r a) = s (f₂ a) := ConcreteCategory.congr_hom h₂ a
    have h₆ : s (t z) = v (w z) := ConcreteCategory.congr_hom h₃ z
    rw [← h₄, hc, h₅, ha, map_smul, h₆, map_smul]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
