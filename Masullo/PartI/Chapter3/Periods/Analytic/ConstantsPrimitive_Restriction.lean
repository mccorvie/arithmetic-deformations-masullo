module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConeUnit

/-!
# The restricted arrow on a pair of representing complexes

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
An arrow into the restriction of a complex can be identified with
a concrete complex map. The formula keeps that map after reduction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed
local notation:max "Cpx" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (G : D ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (p : ℕ)

/-- Computation of the reduced map through a representative on cochain complexes. -/
theorem reduced_map_representation {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    {Y : DerivedCategory D} (b : K ⟶ (Cpx G).obj L)
    (a : Q.obj K ⟶ G.mapDerivedCategory.obj Y) (e : Y ⟶ Q.obj L)
    (h : a ≫ G.mapDerivedCategory.map e ≫ G.mapDerivedCategoryFactors.hom.app L = Q.map b) :
    (derivedReduction p).map a ≫ (mapReduction G p).hom.app Y ≫
        G.mapDerivedCategory.map ((derivedReduction p).map e ≫ (derivedReductionIso p).hom.app L) ≫
          G.mapDerivedCategoryFactors.hom.app ((reduction p).obj L) ≫ Q.map (mapCone G p L) =
      (derivedReductionIso p).hom.app K ≫ Q.map ((reduction p).map b) := by
  have hn := (mapReduction G p).hom.naturality e
  simp only [Functor.comp_map] at hn
  rw [G.mapDerivedCategory.map_comp, Category.assoc, ← Category.assoc ((mapReduction G p).hom.app Y),
    ← hn, Category.assoc _ ((mapReduction G p).hom.app _), mapReduction_Q,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h]
  exact (derivedReductionIso p).hom.naturality b

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
