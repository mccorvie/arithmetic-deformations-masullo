module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Roof
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# Detection on lifting the coefficient universe

Paper: Complete I.3.5.3.1, pp. 102–103. Quasi-isomorphisms can be detected after applying the exact universe lift to the derived map.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

private theorem moveIso {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) {X Y : C} (f : X ⟶ Y) (h : IsIso (F.map f)) : IsIso (G.map f) := by
  have h₁ := e.hom.naturality f
  have h₂ : IsIso (F.map f ≫ e.hom.app Y) := inferInstance
  rw [h₁] at h₂
  exact (isIso_comp_left_iff (e.hom.app X) _).mp h₂

theorem liftDetects {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y) :
    IsIso ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (Q.map f)) ↔
      QuasiIso f := by
  let L := ModuleCat.uliftFunctor.{1,0} R
  constructor
  · intro h
    rw [quasiIso_iff]
    intro i
    apply (quasiIsoAt_iff_isIso_homologyMap f i).mpr
    have hi := moveIso (L.mapDerivedCategoryHomologyIso i) (Q.map f)
      ((DerivedCategory.homologyFunctor (ModuleCat.{1} R) i).map_isIso (L.mapDerivedCategory.map (Q.map f)))
    have : IsIso (L.map ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).map (Q.map f))) := hi
    have hi' : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).map (Q.map f)) :=
      isIso_of_reflects_iso _ L
    exact moveIso (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) i) f hi'
  · intro h
    have := (isIso_Q_map_iff_quasiIso _ f).mpr h
    exact L.mapDerivedCategory.map_isIso _

end Masullo.Complete.EInfinity.BEDecalage.Residue
