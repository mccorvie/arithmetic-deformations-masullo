module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Arrow

/-!
# Annihilators in a five-term diagram

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A form of the five lemma that records the product of the three
annihilators used for each direction of the chase.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits

variable {A : Type 1} [CommRing A]

section
variable {M₁ N₄ : ModuleCat.{1} A}
    {X Y : ShortComplex (ModuleCat.{1} A)}

/-- Kernel part of the five-term chase. Only the four leftmost
columns enter this statement. -/
theorem middle_kernel (x y z : A)
    (l : M₁ ⟶ X.X₁) (r : Y.X₃ ⟶ N₄) (a : M₁ ⟶ Y.X₁)
    (b : X.X₁ ⟶ Y.X₂) (c : X.X₂ ⟶ Y.X₃) (d : X.X₃ ⟶ N₄)
    (hx : X.Exact) (hy : Y.Exact) (hl : l ≫ X.f = 0)
    (w₁ : l ≫ b = a ≫ Y.f) (w₂ : X.f ≫ c = b ≫ Y.g) (w₃ : X.g ≫ d = c ≫ r)
    (ha : killsDefect x a) (hb : killsDefect y b) (hd : killsDefect z d)
    (m : X.X₂) (hm : c m = 0) : (y * x * z) • m = 0 := by
  have hg : X.g (z • m) = 0 := by
    rw [map_smul]
    apply hd.1
    change (X.g ≫ d) m = 0
    rw [w₃, ModuleCat.comp_apply, hm, map_zero]
  obtain ⟨n,hn⟩ := (ShortComplex.moduleCat_exact_iff _).mp hx _ hg
  have hn' : Y.g (b n) = 0 := by
    change (b ≫ Y.g) n = 0
    rw [← w₂, ModuleCat.comp_apply, hn, map_smul, hm, smul_zero]
  obtain ⟨u,hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp hy _ hn'
  obtain ⟨v,hv⟩ := ha.2 u
  have hb' : b (x • n - l v) = 0 := by
    rw [map_sub, map_smul, ← ModuleCat.comp_apply, w₁, ModuleCat.comp_apply,
      hv, map_smul, hu, sub_self]
  have h := congrArg X.f.hom (hb.1 _ hb')
  change X.f (y • (x • n - l v)) = X.f 0 at h
  rw [map_smul, map_sub, map_smul, hn, ← ModuleCat.comp_apply, hl,
    show (0 : M₁ ⟶ X.X₂) v = 0 by rfl, sub_zero, map_zero] at h
  rwa [mul_smul, mul_smul]

/-- Cokernel part of the five-term chase. Only the four rightmost
columns enter this statement. -/
theorem middle_cokernel (x y z : A)
    (l : M₁ ⟶ X.X₁) (r : Y.X₃ ⟶ N₄) (a : M₁ ⟶ Y.X₁)
    (b : X.X₁ ⟶ Y.X₂) (c : X.X₂ ⟶ Y.X₃) (d : X.X₃ ⟶ N₄)
    (hx : X.Exact) (hy : Y.Exact) (hr : Y.g ≫ r = 0)
    (w₁ : l ≫ b = a ≫ Y.f) (w₂ : X.f ≫ c = b ≫ Y.g) (w₃ : X.g ≫ d = c ≫ r)
    (ha : killsDefect x a) (hc : killsDefect y c) (hd : killsDefect z d)
    (n : Y.X₂) : ∃ m, b m = (x * z * y) • n := by
  obtain ⟨v,hv⟩ := hc.2 (Y.g n)
  have hg : X.g (z • v) = 0 := by
    rw [map_smul]
    apply hd.1
    change (X.g ≫ d) v = 0
    rw [w₃, ModuleCat.comp_apply, hv, map_smul, ← ModuleCat.comp_apply, hr,
      show (0 : Y.X₂ ⟶ N₄) n = 0 by rfl, smul_zero]
  obtain ⟨u,hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp hx _ hg
  have hu' : Y.g (z • y • n - b u) = 0 := by
    rw [map_sub, map_smul, map_smul, ← ModuleCat.comp_apply, ← w₂,
      ModuleCat.comp_apply, hu, map_smul, hv, sub_self]
  obtain ⟨w,hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hy _ hu'
  obtain ⟨t,ht⟩ := ha.2 w
  refine ⟨l t + x • u, ?_⟩
  rw [map_add, map_smul, ← ModuleCat.comp_apply, w₁, ModuleCat.comp_apply, ht,
    map_smul, hw, smul_sub, sub_add_cancel, mul_smul, mul_smul]
end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
