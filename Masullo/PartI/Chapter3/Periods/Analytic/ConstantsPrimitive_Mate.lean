module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Restriction

/-!
# The adjoint map relating reduction to scalar extension

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The map is determined by the reduced unit on the restriction side. Thus
the comparison also controls the reduction of every adjoint morphism.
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

variable {L : DerivedCategory C ⥤ DerivedCategory D} (a : L ⊣ G.mapDerivedCategory)

/-- Move reduction past the left adjoint by transposing the reduced unit. -/
def reductionMate (X : DerivedCategory C) :
    L.obj ((derivedReduction p).obj X) ⟶ (derivedReduction p).obj (L.obj X) :=
  (a.homEquiv _ _).symm ((derivedReduction p).map (a.unit.app X) ≫
    (mapReduction G p).hom.app (L.obj X))

theorem reductionMate_app (X : DerivedCategory C) :
    a.unit.app ((derivedReduction p).obj X) ≫ G.mapDerivedCategory.map
      (reductionMate G p a X) =
      (derivedReduction p).map (a.unit.app X) ≫ (mapReduction G p).hom.app (L.obj X) :=
  (a.homEquiv _ _).apply_symm_apply _

/-- Reduction of the transpose equals the transpose of the reduced map
via the comparison on the restriction and extension functors. -/
theorem reductionMate_transpose {X : DerivedCategory C} {Y : DerivedCategory D}
    (b : X ⟶ G.mapDerivedCategory.obj Y) :
    reductionMate G p a X ≫ (derivedReduction p).map ((a.homEquiv _ _).symm b) =
      (a.homEquiv _ _).symm
        ((derivedReduction p).map b ≫ (mapReduction G p).hom.app Y) := by
  apply (a.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    reductionMate_app, Category.assoc]
  have hn := (mapReduction G p).hom.naturality ((a.homEquiv _ _).symm b)
  simp only [Functor.comp_map] at hn
  have hv : a.unit.app X ≫ G.mapDerivedCategory.map ((a.homEquiv X Y).symm b) = b :=
    (a.homEquiv X Y).apply_symm_apply b
  rw [← hn, ← Functor.map_comp_assoc, hv]

theorem reductionMate_natural {X X' : DerivedCategory C} (u : X ⟶ X') :
    L.map ((derivedReduction p).map u) ≫ reductionMate G p a X' =
    reductionMate G p a X ≫ (derivedReduction p).map (L.map u) := by
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    reductionMate_app, Functor.map_comp, ← Category.assoc _ (G.mapDerivedCategory.map _),
    reductionMate_app, Category.assoc]
  have hn := (mapReduction G p).hom.naturality (L.map u)
  simp only [Functor.comp_map] at hn
  rw [← hn, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun z => (derivedReduction p).map z ≫ (mapReduction G p).hom.app _)
    (a.unit.naturality u)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
