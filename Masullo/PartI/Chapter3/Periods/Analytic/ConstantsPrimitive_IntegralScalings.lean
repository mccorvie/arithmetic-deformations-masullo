module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_EtaDiagramTerms

/-!
# Two chain maps with degree-dependent exponents

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The map out uses the lower bound on the target. The map in uses the
upper bound on its source. Extra powers at both ends allow for the
adjacent differential at the cut.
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

/-- Send décalage into any strictly bounded below target by composing
the projection with the given map and a nonnegative power of t. -/
@[expose] def lower (b : ℤ) [L.IsStrictlyGE b] (f : K ⟶ L) : raw t K ⟶ L where
  f i := t ^ (i-b+1).toNat • (project t K i ≫ f.f i)
  comm' := by
    rintro i _ rfl
    by_cases h : i+1 < b
    · exact (L.isZero_of_isStrictlyGE b _ h).eq_of_tgt _ _
    · have he : (i+1-b+1).toNat = (i-b+1).toNat + 1 := by omega
      rw [Linear.smul_comp,Category.assoc,f.comm,← Category.assoc,project_d,
        Linear.smul_comp,← mul_smul,he,pow_succ,Category.assoc,Linear.comp_smul]

/-- Insert a strictly bounded above complex into décalage, using a
nonnegative power of t to compensate for each differential. -/
@[expose] def upper (n : ℤ) [B.IsStrictlyLE n] (g : B ⟶ K) : B ⟶ raw t K where
  f i := t ^ (n+1-i).toNat • (g.f i ≫ insert t K i)
  comm' := by
    rintro i _ rfl
    by_cases h : n < i
    · exact (B.isZero_of_isStrictlyLE n _ h).eq_of_src _ _
    · have he : (n+1-i).toNat = (n+1-(i+1)).toNat + 1 := by omega
      rw [Linear.smul_comp,Linear.comp_smul,← Category.assoc (B.d _ _),
        ← g.comm,Category.assoc _ (K.d _ _),d_insert,Linear.comp_smul,← mul_smul,
        he,pow_succ,Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
