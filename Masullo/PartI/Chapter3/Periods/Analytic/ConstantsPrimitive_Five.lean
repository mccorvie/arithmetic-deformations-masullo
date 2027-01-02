module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Middle

/-!
# Five-term almost comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
For a set of scalars admitting repeated factorization, the defects
in the four outside columns bound the defect in the middle column.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits

variable {A : Type 1} [CommRing A]

theorem defect_five (I : Set A) (hI : ∀ x ∈ I, ∃ y ∈ I, ∃ z ∈ I, x = y * z)
    {M₀ M₁ M₂ M₃ M₄ N₀ N₁ N₂ N₃ N₄ : ModuleCat.{1} A}
    (f₀ : M₀ ⟶ M₁) (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃) (f₃ : M₃ ⟶ M₄)
    (g₀ : N₀ ⟶ N₁) (g₁ : N₁ ⟶ N₂) (g₂ : N₂ ⟶ N₃) (g₃ : N₃ ⟶ N₄)
    (a : M₀ ⟶ N₀) (b : M₁ ⟶ N₁) (c : M₂ ⟶ N₂) (d : M₃ ⟶ N₃) (e : M₄ ⟶ N₄)
    (hf : f₀ ≫ f₁ = 0) (hg : g₂ ≫ g₃ = 0)
    {w₁ : f₁ ≫ f₂ = 0} {w₂ : f₂ ≫ f₃ = 0} {w₃ : g₀ ≫ g₁ = 0} {w₄ : g₁ ≫ g₂ = 0}
    (h₁ : (ShortComplex.mk f₁ f₂ w₁).Exact) (h₂ : (ShortComplex.mk f₂ f₃ w₂).Exact)
    (h₃ : (ShortComplex.mk g₀ g₁ w₃).Exact) (h₄ : (ShortComplex.mk g₁ g₂ w₄).Exact)
    (s₀ : f₀ ≫ b = a ≫ g₀) (s₁ : f₁ ≫ c = b ≫ g₁)
    (s₂ : f₂ ≫ d = c ≫ g₂) (s₃ : f₃ ≫ e = d ≫ g₃)
    (ha : ∀ x ∈ I, killsDefect x a) (hb : ∀ x ∈ I, killsDefect x b)
    (hd : ∀ x ∈ I, killsDefect x d) (he : ∀ x ∈ I, killsDefect x e) :
    ∀ x ∈ I, killsDefect x c := by
  intro x hx
  obtain ⟨v,hv,z,hz,rfl⟩ := hI x hx
  obtain ⟨u,hu,y,hy,rfl⟩ := hI v hv
  constructor
  · exact middle_kernel y u z f₀ g₂ a b c d h₁ h₃ hf s₀ s₁ s₂ (ha y hy) (hb u hu) (hd z hz)
  · exact middle_cokernel u z y f₁ g₃ b c d e h₂ h₄ hg s₁ s₂ s₃ (hb u hu) (hd z hz) (he y hy)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
