module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_RangeBoundary

/-!
# Integral bounds from cohomology of a tower before reduction

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
For a short exact sequence whose first map becomes multiplication by p
after transport along a transition, two consecutive degrees give the
bound after reduction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory.Plus Stacks.DerivedIndexing

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {R : Type 1} [CommRing R] (H K : DerivedCategory.Plus C ⥤ ModuleCat.{1} R)
    (e : shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙ H ≅ K)
    {S T : ShortComplex C}

local notation "I" => DerivedCategory.Plus.singleFunctor C 0
local notation "d" => singleDeltaFunctorStructure (C := C)
local notation "P" => (I ⋙ H)
local notation "L" => (I ⋙ K)



variable [H.IsHomological] [K.Additive] (t : R) (p : ℕ) (v : S.X₂ ⟶ S.X₁)

theorem transition_kernel [Mono ((L).map v)] (hv : S.f ≫ v = p • 𝟙 S.X₁)
    (y : (L).obj S.X₁) : (p : R) • y = 0 ↔ ((L).map S.f).hom y = 0 := by
  have he := congrArg (L).map hv
  rw [Functor.map_comp,Functor.map_nsmul,CategoryTheory.Functor.map_id] at he
  have hm := (ModuleCat.mono_iff_injective ((L).map v)).mp inferInstance
  rw [← hm.eq_iff,map_zero]
  rw [Nat.cast_smul_eq_nsmul]
  change _ ↔ ((L).map S.f ≫ (L).map v).hom y = 0
  rw [he]
  rfl

include e in
/-- The quotient at level one has a finite approximation whenever
the integral group and the next torsion group have such approximations. -/
theorem boundary_estimate [IsIso ((P).map v)] [IsIso ((L).map v)] (hS : S.ShortExact)
    (hv : S.f ≫ v = p • 𝟙 S.X₁) (h : finiteApproximation t ((P).obj S.X₁))
    (h' : torsionApproximation t (p : R) ((L).obj S.X₁)) :
    finiteApproximation t ((P).obj S.X₃) := by
  refine finiteApproximation_reduction t (p : R) ((P).map S.g) (connecting H K e hS)
    (connecting_preimage H K e hS) ?_
    (finiteApproximation_iso t (asIso ((P).map v)).symm h) h'
  exact fun y => (transition_kernel K p v hv y).trans (connecting_range H K e hS y)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
