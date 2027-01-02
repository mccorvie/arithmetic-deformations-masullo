module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralScalings

/-!
# Uniform scalar for the composite of décalage maps

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
In every relevant degree the two exponents add up to the same integer.
Outside that range at least one of the two terms is zero.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze

variable {A : Type 1} [CommRing A] (t : A)
local notation "M" => (ModuleCat A : Type 2)

variable {D : Type 1} [SmallCategory D]
local notation "C" => CochainComplex (D ⥤ M) ℤ
local notation "Ev" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
variable (K : CochainComplex (D ⥤ ModuleCat.{1} A) ℤ)


variable {K} {L B : CochainComplex (D ⥤ ModuleCat.{1} A) ℤ}

/-- The composite of the two integral comparison maps is a single
power of t times the given composite of complexes. -/
theorem upper_lower (b n : ℤ) [L.IsStrictlyGE b] [B.IsStrictlyLE n]
    (f : K ⟶ L) (g : B ⟶ K) :
    upper t n g ≫ lower t b f = t ^ (n-b+3).toNat • (g ≫ f) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases h : n < i
  · exact (B.isZero_of_isStrictlyLE n _ h).eq_of_src _ _
  by_cases h' : i < b
  · exact (L.isZero_of_isStrictlyGE b _ h').eq_of_tgt _ _
  have he : (n-b+3).toNat = (n+1-i).toNat + ((i-b+1).toNat + 1) := by omega
  change (t ^ (n+1-i).toNat • (g.f i ≫ insert t K i)) ≫
    (t ^ (i-b+1).toNat • (project t K i ≫ f.f i)) =
      t ^ (n-b+3).toNat • (g.f i ≫ f.f i)
  rw [Linear.smul_comp,Linear.comp_smul,Category.assoc,
    ← Category.assoc (insert t K i),insert_project,Linear.smul_comp,Category.id_comp,
    Linear.comp_smul,← mul_smul (t ^ (i-b+1).toNat),← mul_smul,he,pow_add,pow_succ]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
