module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FiniteKernels

public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Changing the universe of the integral coefficient ring

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Scalar restriction along a ring equivalence preserves the full pair
of estimates, and reflects them by the inverse equivalence.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ModuleCat

universe u v w t
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A]
    {X : ModuleCat.{w} R} {Y : ModuleCat.{t} A}


theorem finite_relabel (e : R ≃+* A) (Y : ModuleCat.{t} A)
    (h : Module.Finite A Y) :
    Module.Finite R ((restrictScalars e.toRingHom).obj Y) := by
  let L : Y →ₛₗ[e.symm.toRingHom] (restrictScalars e.toRingHom).obj Y :=
    { toFun := fun y => y
      map_add' := fun _ _ => rfl
      map_smul' := fun a y => by
        change a • y = e (e.symm a) • y
        rw [e.apply_symm_apply] }
  exact Module.Finite.of_surjective L (fun y => ⟨y,rfl⟩)

/-- Recover the pair before restriction along the small-to-large
coefficient identification. -/
theorem finitePair_of_restrict (e : R ≃+* A) (n : ℕ)
    (h : finitePair (n : R) ((restrictScalars e.toRingHom).obj Y)) :
    finitePair (n : A) Y := by
  let E : ModuleCat.{t} A ≌ ModuleCat.{t} R := restrictScalarsEquivalenceOfRingEquiv e
  exact finitePair_iso n (E.unitIso.app Y).symm
    (finitePair_map (restrictScalars e.symm.toRingHom) (finite_relabel e.symm) n h)

/-- The universe lift of modules is exact and preserves finiteness. -/
theorem finitePair_lift (n : ℕ) (h : finitePair (n : R) X) :
    finitePair (n : R) ((uliftFunctor.{t,w} R).obj X) := by
  refine finitePair_map (uliftFunctor.{t,w} R) ?_ n h
  intro V hV
  change Module.Finite R (ULift.{t} V)
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
