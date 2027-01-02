module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostDescent_Singleton
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostTrace_Constants
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Criterion

/-!
# The descent test on the residue presheaf

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Factor every small scalar to treat the kernel, cokernel and quotient obstruction class separately.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale TauCeti
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (T : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
  {U : ObjectProperty.FullSubcategory (objects T)} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

local notation "F" => modPresheaf T Γ p.val
local notation "a" => residueScalars T Γ c b

attribute [local instance] memberAlgebra

theorem modExact_faithful [Subsingleton E.I₀] (i : E.I₀)
    (h : faithfulTests E (F) (singletonAlgebra E (F) i) (a) i (integerSetup c))
    (x : 𝒪[c.C]) (hx : ¬ IsUnit x) : ModExact T Γ c b E x := by
  obtain ⟨y,hy,rfl⟩ := integer_nonunit_factors c hx
  obtain ⟨z,hz,hz'⟩ := integer_nonunit_factors c hy
  have he : y * y = y * (z * z) := congrArg (y * ·) hz'
  rw [he]
  exact cover_exact_of_faithful E (F) (singletonAlgebra E (F) i) (a) i (integerSetup c)
    h z y hz (small_mem c y hy)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
