module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Roof

/-!
# The component of the coherent comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The component class is exactly the previously constructed span. Its invertibility can be read on the original complexes.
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

variable {R : CommRingCat.{0}} {U A B : C ⥤ ChainAlgebra R}

variable (l : U ⟶ A) (r : U ⟶ B)

theorem at_roof (h : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (l.app c))) (c : C) :
    (mapHomotopyCategory (evalAt (K := nerve C) (nerveEquiv.symm c) (TotalLoc.derivedAlgebras R).obj)).map
      (roof l r h) =
    eqToHom (at_point A c) ≫ span (l.app c) (r.app c) (h c) ≫ eqToHom (at_point B c).symm := by
  have := (TotalLoc.derivedAlgebras R).property
  have := (leg_equiv l h).isIso_homotopyCategoryHomMk
  let E := mapHomotopyCategory (evalAt (K := nerve C) (nerveEquiv.symm c) (TotalLoc.derivedAlgebras R).obj)
  apply (cancel_epi (E.map (homMk (leg l)))).mp
  dsimp only [E]
  rw [← Functor.map_comp, roof_left, at_leg, at_leg]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc ((realize R).map (l.app c)), span_left]

theorem at_comparison (h : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (l.app c))) (c : C) :
    homMk ((comparison l r h).map
      (evalAt (K := nerve C) (nerveEquiv.symm c) (TotalLoc.derivedAlgebras R).obj)) =
    eqToHom (at_point A c) ≫ span (l.app c) (r.app c) (h c) ≫ eqToHom (at_point B c).symm := by
  rw [← mapHomotopyCategory_map_homMk, comparison_class, at_roof]

theorem comparison_equiv (h : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (l.app c))) :
    (comparison l r h).IsEquivalence ↔
      ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (r.app c)) := by
  have := (TotalLoc.derivedAlgebras R).property
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  have aux (c : C) :
      ((comparison l r h).map
        (evalAt (K := nerve C) (nerveEquiv.symm c) (TotalLoc.derivedAlgebras R).obj)).IsEquivalence ↔
      QuasiIso ((ChainAlgebra.evaluation R).map (r.app c)) := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, at_comparison]
    exact (isIso_comp_left_iff (eqToHom (at_point A c)) _).trans
      ((isIso_comp_right_iff (span (l.app c) (r.app c) (h c)) (eqToHom (at_point B c).symm)).trans
        (span_iso _ _ _))
  refine ⟨fun he c => (aux c).mp (he _), fun hr x => ?_⟩
  obtain ⟨c,rfl⟩ := nerveEquiv.symm.surjective x
  exact (aux c).mpr (hr c)

end Masullo.Complete.EInfinity.AlgebraRoof.Family
