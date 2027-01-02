module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralResolved
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueSite
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Evaluate
import StacksFrontier.Homology.DerivedIndexing.Extend
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Descent of the finite fibre from descent of reduced rows
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart

open CategoryTheory Category Limits Opposite DerivedCategory
open ArcTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
open ComplexShape (embeddingUpNat)

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large

universe u

open HomologicalComplex Masullo.ADIV.PrimeComparison FiniteFixed
open FixedResidue

local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

section Local

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
    (L : B ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

theorem local_derived {U : D ⥤ B} [U.Additive] [U.Full] [U.Faithful]
    [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U)
    (I : CochainComplex D ℕ) (hi : ∀ n, Injective (I.X n)) :
    IsLocalComplex L (Q.obj (((U.mapHomologicalComplex upN).obj I).extend embeddingUpNat)) := by
  let K : CochainComplex D ℤ := I.extend embeddingUpNat
  have (n : ℤ) : Injective (K.X n) := by
    by_cases h : ∃ k : ℕ, embeddingUpNat.f k = n
    · obtain ⟨k, hk⟩ := h
      exact Injective.of_iso (I.extendXIso embeddingUpNat hk).symm (hi k)
    · exact (I.isZero_extend_X embeddingUpNat n fun k e => h ⟨k, e⟩).injective
  have : K.IsKInjective := CochainComplex.isKInjective_of_injective K 0
  exact local_congr _ (U.rightDerivedFunctorObjIso K ≪≫ Q.mapIso
    ((Stacks.DerivedIndexing.mapExtendNatIso U embeddingUpNat).app I).symm)
    (local_of_derived_inclusion a _)

variable (m : ℕ)
local notation "M" => modFunctor B m ⋙ Q

theorem local_mod (I : CochainComplex B ℕ)
    (h : IsLocalComplex L (Q.obj (I.extend embeddingUpNat))) :
    IsLocalComplex L ((M).obj I) :=
  local_third L _ (mappingCone_triangle_distinguished (m • 𝟙 (I.extend embeddingUpNat))) h h

theorem local_pair {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E]
    (F : E ⥤ DerivedCategory B) [F.Additive] {I K : E}
    (h : IsLocalComplex L (F.obj I)) (k : IsLocalComplex L (F.obj K)) :
    IsLocalComplex L (F.obj (I ⊞ K)) := by
  intro T hT g
  have u := h _ hT (g ≫ F.map biprod.fst)
  have v := k _ hT (g ≫ F.map biprod.snd)
  have e := congrArg F.map (biprod.total (X := I) (Y := K))
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id] at e
  rw [← comp_id g, ← e, Preadditive.comp_add, ← assoc, ← assoc, u, v, zero_comp, zero_comp, add_zero]

theorem local_finite {I K : CochainComplex B ℕ} (f : I ⟶ K)
    (h : IsLocalComplex L ((M).obj I)) (k : IsLocalComplex L ((M).obj K)) :
    IsLocalComplex L (Q.obj (finiteFibre m (extendMap f embeddingUpNat))) := by
  let g := reduceMap m (extendMap f embeddingUpNat)
  have i := local_third L _ (mappingCone_triangle_distinguished g) h k
  exact local_congr L ((Q.commShiftIso (-1 : ℤ)).app (CochainComplex.mappingCone g)).symm
    (local_shift L _ i _)

end Local

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart
