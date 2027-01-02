module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Almost
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Lifts

/-!
# Criterion on the integral functions modulo p

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. The three independent scalar factors fit the actual almost Čech condition on the pro-étale site.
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

/-- The tensor power comparison need only be an almost isomorphism.
The scaled functional need not preserve multiplication. -/
theorem modExact_of_amitsur {S : Type 1} [CommRing S]
    [Algebra ((modPresheaf T Γ p.val).obj (op U)) S] (B : CoverAlgebra E (F) S)
    (hu : ∀ x : 𝒪[c.C], ¬ IsUnit x → liftsAfter E (F) B (a) x)
    (hv : ∀ x : 𝒪[c.C], ¬ IsUnit x → killsKernel E (F) B (a) x)
    (hw : ∀ x : 𝒪[c.C], ¬ IsUnit x →
      ∃ f : S →ₗ[((modPresheaf T Γ p.val).obj (op U))] ((modPresheaf T Γ p.val).obj (op U)),
        f 1 = ((residueScalars T Γ c b).app (op U)).hom (ULift.up x))
    (x : 𝒪[c.C]) (hx : ¬ IsUnit x) : ModExact T Γ c b E x := by
  obtain ⟨y,hy,rfl⟩ := integer_nonunit_factors c hx
  obtain ⟨z,hz,h⟩ := integer_nonunit_factors c hy
  have he : y * y = y * (z * z) := congrArg (y * ·) h
  rw [he]
  exact cover_exact E (F) B (a) z z y (hu z hz) (hv z hz) (hw y hy)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
