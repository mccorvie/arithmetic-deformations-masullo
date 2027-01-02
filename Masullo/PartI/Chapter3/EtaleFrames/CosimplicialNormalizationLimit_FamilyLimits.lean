module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_FamilyProjections
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Totalization

/-!
# Limit and base of the family of projections

Paper: Complete I.1.6.4.3, p. 46. The apex varies by the strict total complex functor.
After evaluation the cone is the limit of the given diagram of complexes.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

open Splice

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {n m : ℕ}


open Simplicial SSet Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace Indexed

attribute [local instance] uliftCategory

variable {J : Type} [Category.{0} J] (F : C ⥤ J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

open CAlgEndpoint SectionLimit DiscreteResolution AlgebraTotalization
open Masullo.Foundations.ChartSite


theorem projectionCone_apex :
    apexFunctor (projectionCone F) = nerveMap (F ⋙ totalClosed R J) ≫ closedNerve R := by
  apply (ihomObj₀Equiv _ _).symm.injective
  rw [apexFunctor_symm, apex, projectionCone_left, pointFamily_eq]
  exact apexCell_map _

theorem projectionCone_isLimit (a : C) :
    IsLimitCone (projectionCone F ≫ evalAt (nerveEquiv.symm a) _) := by
  rw [projectionCone_eval]
  exact (Diagram.ofFunctor (F.obj a)).isLimitCone_cone

theorem pairing_map {D E L : Type 1} [Category.{0} D] [Category.{0} E] [Category.{0} L]
    (G : C ⥤ D ⥤ E) (H : E ⥤ L) :
    pairing (G ⋙ (CategoryTheory.Functor.whiskeringRight _ _ _).obj H) =
      pairing G ≫ nerveMap H := by
  ext n x
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (H.map_comp _ _).symm

variable {Λ : CommRingCat.{0}} (A : C ⥤ SimplexCategory ⥤ CommAlgCat.{0} Λ)

theorem projectionCone_over :
    join.inr _ _ ≫ projectionCone (A ⋙ underlyingComplex Λ) =
      families (levels A) (nerveMap (DiscreteResolution.underlying Λ ⋙ degreeZero Λ) ≫
        replaced Λ) := by
  rw [projectionCone_right, families, families]
  congr 1
  rw [replaced, ← Category.assoc, ← Category.assoc, ← pairing_map, ← pairing_map]
  rfl

end Indexed
end Masullo.Complete.EInfinity.Holim
