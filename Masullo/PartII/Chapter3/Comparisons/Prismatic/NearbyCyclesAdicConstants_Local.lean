module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import StacksFrontier.Homology.DerivedIndexing.Extend

/-!
# Étale cochains on a site lifting étale covers

Complete, Theorem II.3.8.4.1, p. 211. Restriction followed by sheafification
is exact on étale sheaves by the right Kan extension adjunction. Thus the
resolution loses its higher cohomology locally. In degree zero the same
adjunction inverts the actual sheafification unit, even on empty charts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory AlgebraicGeometry
open Masullo.ADIV.PrimeComparison.EtaleCoefficients
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcTopology

attribute [local instance] HasDerivedCategory.standard sheafify_large Big.enough

universe u

section Resolution

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
  (L : B ⥤ C) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteColimits (G ⋙ L)] {Y : A} (I : InjectiveResolution Y)

include I in
private theorem resolved_single :
    Nonempty (L.mapDerivedCategory.obj ((derivedValue G).obj Y) ≅
      (singleFunctor C 0).obj ((G ⋙ L).obj Y)) := by
  let e := (Stacks.DerivedIndexing.mapExtendNatIso G ComplexShape.embeddingUpNat).app I.cocomplex
  exact ⟨L.mapDerivedCategory.mapIso ((resolutionIso G I).symm ≪≫ Q.mapIso e) ≪≫
    L.mapDerivedCategoryFactors.app _ ≪≫
    ((G ⋙ L).mapDerivedCategoryFactors.app I.cochainComplex).symm ≪≫
    (G ⋙ L).mapDerivedCategory.mapIso (asIso (Q.map I.ι')).symm ≪≫
    ((G ⋙ L).mapDerivedCategorySingleFunctor 0).app Y⟩

private theorem single_zero (Z : C) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((homologyFunctor C n).obj ((singleFunctor C 0).obj Z)) :=
  (HomologicalComplex.isZero_single_obj_homology (.up ℤ) 0 Z n hn).of_iso
    ((homologyFunctorFactors C n).app _)

private theorem derivedUnit_local : IsIso (L.mapDerivedCategory.map (derivedUnit G I)) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  by_cases hn : n = 0
  · subst n
    have := derivedUnit_homology G I
    exact (NatIso.isIso_map_iff (L.mapDerivedCategoryHomologyIso 0) _).mpr
      (L.map_isIso ((homologyFunctor B 0).map (derivedUnit G I)))
  · obtain ⟨e⟩ := resolved_single G L I
    have h := single_zero ((G ⋙ L).obj Y) n hn
    have h₁ := h.of_iso ((homologyFunctor C n).mapIso
      ((L.mapDerivedCategorySingleFunctor 0).app (G.obj Y)))
    have h₂ := h.of_iso ((homologyFunctor C n).mapIso e)
    exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩

end Resolution

section Sites

variable {C : Type (u+1)} [SmallCategory C] (J : GrothendieckTopology C)
  (F : C ⥤ Scheme.{u}) [F.IsCocontinuous J Scheme.etaleTopology]

private theorem pull_exact :
    PreservesFiniteColimits (sheafToPresheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} ⋙
      restrictPresheaf F ⋙ presheafToSheaf J _) := by
  have a : (sheafToPresheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} ⋙
      restrictPresheaf F ⋙ presheafToSheaf J _) ⊣
      F.sheafPushforwardCocontinuous AddCommGrpCat.{u+1} J Scheme.etaleTopology :=
    ((F.op.ranAdjunction _).comp (sheafificationAdjunction J _)).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
  have := a.isLeftAdjoint
  infer_instance

private theorem pull_unit (Z : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u+1}) :
    IsIso ((restrictPresheaf.{u+1} F ⋙ presheafToSheaf J AddCommGrpCat.{u+1}).map
      ((sheafificationAdjunction Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).unit.app Z)) := by
  exact Adjunction.isIso_map_unit_of_isLeftAdjoint_comp
    (sheafificationAdjunction Scheme.etaleTopology.{u} AddCommGrpCat.{u+1})
    (S := F.sheafPushforwardCocontinuous AddCommGrpCat.{u+1} J Scheme.etaleTopology)
    ((F.op.ranAdjunction AddCommGrpCat.{u+1}).comp (sheafificationAdjunction J AddCommGrpCat.{u+1}))

/-- Lifting covering sieves suffices to invert the unit to punctured étale cochains. -/
theorem puncturedUnit_local (p m : ℕ) (H : C ⥤ CommRingCat.{u}ᵒᵖ)
    (h : (H ⋙ (Big.punctured p).op ⋙ Scheme.Spec).IsCocontinuous J Scheme.etaleTopology) :
    IsIso ((restrictPresheaf H ⋙ presheafToSheaf J AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (puncturedUnit p m)) := by
  let L := restrictPresheaf H ⋙ presheafToSheaf J AddCommGrpCat.{u+1}
  let K := H ⋙ (Big.punctured p).op ⋙ Scheme.Spec
  have : PreservesFiniteLimits (puncturedSections.{u} p) := by
    unfold puncturedSections
    infer_instance
  have : PreservesFiniteColimits (puncturedSections p ⋙ L) := pull_exact J K
  have hu : IsIso (L.map (constantUnit p m)) := pull_unit J K
    ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod m))))
  have hs : IsIso (L.mapDerivedCategory.map ((singleFunctor _ 0).map (constantUnit p m))) :=
    (NatIso.isIso_map_iff (L.mapDerivedCategorySingleFunctor 0) (constantUnit p m)).mpr
      ((singleFunctor _ 0).map_isIso (L.map (constantUnit p m)))
  have hd := derivedUnit_local (puncturedSections p) L
    (InjectiveResolution.of (constantCoefficients m))
  erw [puncturedUnit, Functor.map_comp]
  exact IsIso.comp_isIso' hs hd

end Sites

end Masullo.Foundations.PrismaticSite.AdicConstants
