module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BoundaryShift
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ChangeBound

/-!
# Exactness on either side of the connecting homomorphism

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The bounded-below connecting map is conjugate to the boundary of the
distinguished triangle by the specified shift identification.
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



theorem connecting_preimage [H.IsHomological] (hS : S.ShortExact)
    (z : (P).obj S.X₃) (hz : (connecting H K e hS).hom z = 0) :
    ∃ x, ((P).map S.g).hom x = z := by
  have hv : H.map ((d).δ hS) z = 0 := by
    apply (ModuleCat.mono_iff_injective (e.hom.app ((I).obj S.X₁))).mp inferInstance
    rw [map_zero]
    exact hz
  exact (ShortComplex.moduleCat_exact_iff _).mp
    (H.map_distinguished_exact _ (rot_of_distTriang _ ((d).distinguished hS))) z hv

theorem connecting_comp [H.IsHomological] (hS : S.ShortExact) :
    connecting H K e hS ≫ (L).map S.f = 0 := by
  have hz : H.map ((d).δ hS) ≫ H.map (-((I).map S.f)⟦(1 : ℤ)⟧') = 0 :=
    ((shortComplexOfDistTriangle _
      (rot_of_distTriang _ (rot_of_distTriang _ ((d).distinguished hS)))).map H).zero
  rw [Functor.map_neg,Preadditive.comp_neg,neg_eq_zero] at hz
  rw [connecting,Category.assoc,Functor.comp_map,← e.hom.naturality,Functor.comp_map,
    ← Category.assoc,hz,zero_comp]

theorem connecting_range [H.IsHomological] (hS : S.ShortExact) (y : (L).obj S.X₁) :
    ((L).map S.f).hom y = 0 ↔ ∃ z, (connecting H K e hS).hom z = y := by
  refine ⟨connecting_exact H K e hS y,?_⟩
  rintro ⟨z,rfl⟩
  change (connecting H K e hS ≫ (L).map S.f).hom z = _
  rw [connecting_comp]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
