module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_FamilyLimits

/-!
# The total complexes as a functor in the derived category

Paper: Complete I.1.6.4.3, p. 46. The two natural quasi-isomorphisms identify the entire
apex functor with the normalized cochains.
-/

public section
noncomputable section
open CategoryTheory TauCeti TauCeti.DGNerve Simplicial SSet Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace Masullo.Complete.EInfinity.Holim

open SectionLimit

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]

theorem alike_strict_replaced (F : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (h : ∀ c, (F.obj c).IsKInjective) :
    Alike (nerveMap (strict F h) ≫ closedNerve R) (nerveMap F ≫ replaced R) := by
  refine alike_of_transformation (strictToReplacement F h) (closedNerve R) fun c ↦ ?_
  refine isEquivalence_of_quasiIso _ (X := ⟨F.obj c, h c⟩) (Y := replacement (F.obj c)) rfl rfl
    ((ιInjectiveReplacement (ModuleCat.{0} R)).app (F.obj c))
      (inferInstanceAs (QuasiIso ((ιInjectiveReplacement (ModuleCat.{0} R)).app (F.obj c)))) ?_
  exact heq_of_eq ((Simplex.ofComposableArrows_coh_empty _ _).trans
    ((congrArg (dgClosedHom R) (strictToReplacement_app F h c)).trans
        (dgClosedHom_closedOf ⟨F.obj c, h c⟩ (replacement (F.obj c)) _)))

theorem alike_quasiIso {F G : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (τ : F ⟶ G)
    (h : ∀ c, QuasiIso (τ.app c)) :
    Alike (nerveMap F ≫ replaced R) (nerveMap G ≫ replaced R) := by
  refine alike_of_transformation τ (replaced R) fun c ↦ ?_
  refine (isEquivalence_map_iff _).mp (replaced_isLocalization.isEquivalence_map _
    ⟨_, _, τ.app c, ?_, rfl⟩)
  exact (HomologicalComplex.mem_quasiIso_iff _).mpr (h c)

open CAlgEndpoint SectionLimit DiscreteResolution AlgebraTotalization
open Masullo.Foundations.ChartSite

attribute [local instance] uliftCategory

theorem projectionCone_point (A : C ⥤ SimplexCategory ⥤ CommAlgCat.{0} R) :
    Alike (apexFunctor (Indexed.projectionCone (A ⋙ underlyingComplex R)))
      (nerveMap (A ⋙ totalization R) ≫ replaced R) := by
  rw [Indexed.projectionCone_apex]
  let F := A ⋙ underlyingComplex R ⋙ totalFunctor R SimplexCategory
  have h (a : C) : (F.obj a).IsKInjective :=
    (Diagram.ofFunctor ((A ⋙ underlyingComplex R).obj a)).limit.property
  refine (alike_strict_replaced F h).trans ?_
  exact (alike_quasiIso (CategoryTheory.Functor.whiskerLeft A (toTotal R))
    fun c ↦ quasiIso_toTotal R (A.obj c)).symm

end Masullo.Complete.EInfinity.Holim
