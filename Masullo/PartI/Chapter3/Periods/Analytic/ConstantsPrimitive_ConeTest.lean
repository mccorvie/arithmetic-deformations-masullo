module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Arrow

/-!
# Annihilators for the full and reduced arrows

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the exact sequences of the two cones. Multiplying annihilators
compensates for taking an extension in each sequence.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory Limits
open Masullo.ADIV.PrimeComparison.FiniteFixed ModMuBypass

attribute [local instance] HasDerivedCategory.standard
variable {A : Type 1} [CommRing A]
local notation "H(" n ")" => homologyFunctor (ModuleCat A : Type 2) (n : ℤ)
local notation "D" => DerivedCategory (ModuleCat A : Type 2)

/-- The kernel and cokernel of the first map of a distinguished
triangle are subquotients of the cohomology of the third term. -/
theorem defect_of_third (T : Triangle D) (ht : T ∈ distTriang _)
    (x : A) (h : ∀ i m, x • (m : (H(i)).obj T.obj₃) = 0) (i : ℤ) :
    killsDefect x ((H(i)).map T.mor₁) := by
  constructor
  · intro m hm
    obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (HomologySequence.exact₁ T ht (i-1) i) m hm
    change HomologySequence.δ T (i-1) i (by omega) a = m at ha
    rw [← ha, ← map_smul, h, map_zero]
  · intro m
    apply (ShortComplex.moduleCat_exact_iff _).mp (HomologySequence.exact₂ T ht i)
    change (H(i)).map T.mor₂ (x • m) = 0
    rw [map_smul, h]

/-- A product annihilator for the third term derived explicitly from
the kernel and cokernel of the first arrow in adjacent degrees. -/
theorem third_of_defect (T : Triangle D) (ht : T ∈ distTriang _)
    (x y : A) (i : ℤ) (hi : killsDefect x ((H(i)).map T.mor₁))
    (hj : killsDefect y ((H(i+1)).map T.mor₁)) (m : (H(i)).obj T.obj₃) :
    (x * y) • m = 0 := by
  have hz : (H(i+1)).map T.mor₁ (HomologySequence.δ T i (i+1) rfl m) = 0 :=
    ConcreteCategory.congr_hom (HomologySequence.δ_comp T ht i (i+1)) m
  obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (HomologySequence.exact₃ T ht i (i+1)) (y • m)
    ((map_smul (HomologySequence.δ T i (i+1)).hom _ m).trans (hj.1 _ hz))
  obtain ⟨u,hu⟩ := hi.2 v
  change (H(i)).map T.mor₂ v = y • m at hv
  rw [mul_smul, ← hv, ← map_smul, ← hu]
  exact ConcreteCategory.congr_hom (show (H(i)).map T.mor₁ ≫ (H(i)).map T.mor₂ = 0 by
    rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ ht, Functor.map_zero]) u

/-- If x and y kill all cohomology of a complex, their product kills all
cohomology after reduction by any integer. -/
theorem reduced_smul (p : ℕ) (X : D) (x y : A)
    (h : ∀ i m, x • (m : (H(i)).obj X) = 0) (k : ∀ i m, y • (m : (H(i)).obj X) = 0)
    (i : ℤ) (v : (H(i)).obj ((derivedReduction p).obj X)) : (x * y) • v = 0 := by
  obtain ⟨Z,b,d,ht⟩ := distinguished_cocone_triangle (p • 𝟙 X)
  have hk (j : ℤ) : killsDefect x ((H(j)).map (p • 𝟙 X)) :=
    ⟨fun m _ => h j m,fun m => ⟨0, (map_zero _).trans (h j m).symm⟩⟩
  have hl (j : ℤ) : killsDefect y ((H(j)).map (p • 𝟙 X)) :=
    ⟨fun m _ => k j m,fun m => ⟨0, (map_zero _).trans (k j m).symm⟩⟩
  let e := (H(i)).mapIso (thirdReductionIso p b d ht)
  apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  rw [map_smul, map_zero]
  exact third_of_defect _ ht x y i (hk i) (hl (i+1)) (e.inv v)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
