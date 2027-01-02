module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixedComparison_Reduction

/-!
# Reduction and the unit on cochain complexes

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The comparison between two cones of multiplication is compatible with the
unit of an adjunction. This identifies the extension of the reduced constants
map in the comparison with Witt vectors.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed
local notation:max "Cpx" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- The scalar cone of a unit is computed by taking the unit on
the scalar cone and commuting the two additive functors with reduction. -/
theorem mapCone_unit (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
    (η : 𝟭 C ⟶ F ⋙ G) (m : ℕ) (K : CochainComplex C ℤ) :
    (NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app ((reduction m).obj K) ≫
      (Cpx G).map (mapCone F m K) ≫ mapCone G m ((Cpx F).obj K) =
    (reduction m).map ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app K) := by
  apply reduction_hom_ext
  · intro i
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      mapCone_fst]
    refine Eq.trans ?_ (reduction_map_fst m ((NatTrans.mapHomologicalComplex η (.up ℤ)).app K)
      i (i+1) rfl).symm
    have hh := congrArg G.map (mapCone_fst F m K i _ rfl)
    rw [Functor.map_comp] at hh
    exact (congrArg (η.app _ ≫ ·) hh).trans
      (η.naturality ((mappingCone.fst (m • 𝟙 K)).1.v i (i+1) rfl)).symm
  · intro i
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      mapCone_snd]
    refine Eq.trans ?_ (reduction_map_snd m ((NatTrans.mapHomologicalComplex η (.up ℤ)).app K) i).symm
    have hh := congrArg G.map (mapCone_snd F m K i)
    rw [Functor.map_comp] at hh
    exact (congrArg (η.app _ ≫ ·) hh).trans
      (η.naturality ((mappingCone.snd (m • 𝟙 K)).v i i (add_zero i))).symm

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
