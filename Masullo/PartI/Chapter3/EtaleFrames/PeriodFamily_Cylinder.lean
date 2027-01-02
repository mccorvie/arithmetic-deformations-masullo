module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Edge

/-!
# Natural transformations with large homs

Paper: Complete I.3.5.3.1, pp. 102–103. An entire cylinder descends to the derived algebra category, including its higher simplices.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof.Family

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {C : Type 1} [SmallCategory C]

variable {D : Type 1} [SmallCategory D] {X : SSet.{1}}

/-- Apply a simplicial functor to the entire cylinder of a strict natural transformation. -/
def mapTransformation (p : nerve D ⟶ X) {F G : C ⥤ D} (a : F ⟶ G) :
    Edge ((ihomObj₀Equiv _ _).symm (nerveMap F ≫ p))
      ((ihomObj₀Equiv _ _).symm (nerveMap G ≫ p)) :=
  (ihomEdgeEquiv _ _).symm (SSet.Homotopy.mk' (a.nerveHomotopy.h ≫ p)
    (by rw [← Category.assoc, a.nerveHomotopy.h₀])
    (by rw [← Category.assoc, a.nerveHomotopy.h₁]))

theorem mapTransformation_edge (p : nerve D ⟶ X) {F G : C ⥤ D} (a : F ⟶ G) :
    (mapTransformation p a).edge = SSet.yonedaEquiv (curry (a.nerveHomotopy.h ≫ p)) := by
  erw [mapTransformation, ihomEdgeEquiv_symm_apply_edge, SSet.Homotopy.mk'_h]

theorem mapTransformation_at (p : nerve D ⟶ X) {F G : C ⥤ D} (a : F ⟶ G) (c : C) :
    ((mapTransformation p a).map (evalAt (nerveEquiv.symm c) X)).edge =
      ((nerve.edgeMk (a.app c)).map p).edge := by
  erw [mapTransformation, ihomEdgeEquiv_symm_map_evalAt_edge, SSet.Homotopy.mk'_h]
  erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id (X := nerve C) (nerveEquiv.symm c),
    NatTrans.comp_app_apply, NatTrans.nerveHomotopy_h_app_verticalEdge a c]
  rfl

theorem mapTransformation_equivalence [Quasicategory X] (p : nerve D ⟶ X)
    {F G : C ⥤ D} (a : F ⟶ G) (h : ∀ c, ((nerve.edgeMk (a.app c)).map p).IsEquivalence) :
    (mapTransformation p a).IsEquivalence := by
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x ↦ ?_
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective x
  exact (Edge.isEquivalence_iff_of_edge_eq (mapTransformation_at p a c)).mpr (h c)

end Masullo.Complete.EInfinity.AlgebraRoof.Family
