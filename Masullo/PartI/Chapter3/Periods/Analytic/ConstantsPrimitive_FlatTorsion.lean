module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FiniteRelabelling

import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Finite torsion under flat extension of scalars

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Only the starting ring needs to be noetherian. Flatness identifies
the torsion over the target ring with an extension of a finite kernel.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ModuleCat


variable {R A : Type} [CommRing R] [CommRing A]

theorem finite_extend (f : R →+* A) (V : ModuleCat.{0} R) (h : Module.Finite R V) :
    Module.Finite A ((ModuleCat.extendScalars f).obj V) := by
  let := f.toAlgebra
  exact Module.Finite.base_change R A V

theorem finitePair_extend [IsNoetherianRing R] (f : R →+* A) (hf : f.Flat)
    (n : ℕ) (V : ModuleCat.{0} R) (h : Module.Finite R V) :
    finitePair (n : A) ((ModuleCat.extendScalars f).obj V) := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : (ModuleCat.extendScalars.{0,0,0} f).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} f).left_adjoint_additive
  exact finitePair_map (ModuleCat.extendScalars f) (finite_extend f) n
    ⟨h,IsNoetherian.noetherian _⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
