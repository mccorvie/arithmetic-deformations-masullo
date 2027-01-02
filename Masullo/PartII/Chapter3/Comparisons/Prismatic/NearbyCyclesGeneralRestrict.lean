module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTransfer
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# Transfer through restriction of a derived morphism
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex CochainComplex
open Simplicial AlgebraicTopology NearbyRoof NearbyLaurent
open ComplexShape (embeddingUpNat)

universe u

variable {C : Type*} [Category* C] {B : Type*} [Category* B] [Abelian B]
variable {v : C} {S : SimplexCategory ⥤ C} (s : (Functor.const _).obj v ⟶ S)
local notation "Z" => ComplexShape.up ℤ
local notation "N" => ComplexShape.up ℕ


open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable [HasCoproducts.{0} B] {D : Type*} [Category* D]
    (L : C ⥤ D)
    {U : CochainComplex (D ⥤ B) ℤ} {Y : DerivedCategory (D ⥤ B)}
    (f : Q.obj U ⟶ Y)
local notation "E" => Functor.obj (Functor.whiskeringLeft C D B) L

variable (I : CochainComplex (C ⥤ B) ℕ) [∀ i, Injective (I.X i)]

/-- The resolution need only exist after restricting to the diagram
where the augmentation is being checked. -/
theorem derived_restrict (e : (E).mapDerivedCategory.obj Y ≅ Q.obj (I.extend embeddingUpNat))
    (hu : ∀ i, i < -1 → IsZero (U.X i))
    (ku : recovers s (((E).mapHomologicalComplex Z).obj U))
    (ki : ∀ i, QuasiIso ((sectionMap s B).app (I.X i)))
    (h : ∀ i, IsIso (((evaluation D B).obj (L.obj (S.obj i))).mapDerivedCategory.map f)) :
    IsIso (((evaluation D B).obj (L.obj v)).mapDerivedCategory.map f) := by
  let g := (E).mapDerivedCategoryFactors.inv.app U ≫ (E).mapDerivedCategory.map f
  have w (x : C) : IsIso (((evaluation C B).obj x).mapDerivedCategory.map g) ↔
      IsIso (((evaluation D B).obj (L.obj x)).mapDerivedCategory.map f) := by
    unfold g
    rw [CategoryTheory.Functor.map_comp, isIso_comp_left_iff]
    exact NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso (E)
      ((evaluation C B).obj x)) f
  exact (w v).mp (derived_of_recovers s g e (fun i hi => (E).map_isZero (hu i hi))
    ku ki (fun i => (w _).mpr (h i)))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
