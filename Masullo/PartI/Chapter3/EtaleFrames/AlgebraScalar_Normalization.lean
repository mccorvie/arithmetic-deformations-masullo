module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Totalization
import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalRealized_Change

/-!
# The choice of comparison with normalized cochains

Paper: Complete I.1.6.4.3, p. 46. The coherent cone and the point
identification in a normalization family play different roles. This
calculation tests whether compatibility with a comparison across rings
can be inferred from the cone and naturality alone.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory SSet SSet.HomotopyCategory TauCeti CAlgEndpoint
open Holim.OrdinalResolution AlgebraTotalization
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

variable {R : CommRingCat.{0}} {J : Type 1} [Category.{0} J]
  {F : J ⥤ SimplexCategory ⥤ CommAlgCat.{0} R} (N : NormalizationFamily F)

local notation "T" => F ⋙ totalization R
local notation "p" => toSingleton R
local notation "U" => oneToDerived R
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "Q" => DerivedCategory.Q

/-- Read the point comparison using the given comparison with localization
on complexes. This fixes its source and target independently of the edge. -/
@[expose] def readPointMap
    (e : Edge pt(apexFunctor N.cone) pt(nerveMap (T) ≫ p)) :
    diagram (apexFunctor N.cone) ⋙ U ⟶ (T) ⋙ Q :=
  Functor.whiskerRight (diagramMap e ≫ eqToHom (diagram_pre (T) (p))) (U) ≫
    Functor.whiskerLeft (T) (CAlgEndpoint.singletonIso R (TotalLoc.endpoint R).2).hom

private theorem negative_point :
    (mapTransformation (p) (-𝟙 (T))).IsEquivalence := by
  have := TotalLoc.quasicategory_singleton R
  refine mapTransformation_equivalence _ _ fun j =>
    ((nerve.isEquivalence_edgeMk_iff _).mpr ?_).map _
  change IsIso (-𝟙 ((T).obj j))
  exact ⟨-𝟙 _, by simp, by simp⟩

private theorem negative_diagram :
    diagramMap (mapTransformation (p) (-𝟙 (T))) ≫ eqToHom (diagram_pre (T) (p)) =
      eqToHom (diagram_pre (T) (p)) ≫ Functor.whiskerRight (-𝟙 (T)) (diagram (p)) := by
  have := TotalLoc.quasicategory_singleton R
  have h := read_mapTransformation (p) (-𝟙 (T))
  have e : diagramMap (mapTransformation (p) (-𝟙 (T))) =
      readMap (homMk (mapTransformation (p) (-𝟙 (T)))) := by
    apply NatTrans.ext
    funext j
    rw [diagramMap_app]
    exact (read_edge _ _).symm
  rw [e]
  exact h

private theorem negative_tail :
    Functor.whiskerRight (Functor.whiskerRight (-𝟙 (T)) (diagram (p))) (U) ≫
        Functor.whiskerLeft (T) (CAlgEndpoint.singletonIso R (TotalLoc.endpoint R).2).hom =
      -Functor.whiskerLeft (T) (CAlgEndpoint.singletonIso R (TotalLoc.endpoint R).2).hom := by
  apply NatTrans.ext
  funext j
  have h := (CAlgEndpoint.singletonIso R (TotalLoc.endpoint R).2).hom.naturality (-𝟙 ((T).obj j))
  rw [DerivedCategory.Q.map_neg, DerivedCategory.Q.map_id, Preadditive.comp_neg, Category.comp_id] at h
  exact h

/-- There is another admissible point equivalence for the exact same
coherent cone, natural in all parameters, with opposite comparison map. -/
theorem negative_normalization :
    ∃ e : Edge pt(apexFunctor N.cone) pt(nerveMap (T) ≫ p),
      e.IsEquivalence ∧ readPointMap N e = -readPointMap N N.point := by
  have := TotalLoc.quasicategory_singleton R
  let v := mapTransformation (p) (-𝟙 (T))
  let e := N.point.comp v
  have hv : v.IsEquivalence := negative_point (F := F)
  have hi := hv.isIso_homotopyCategoryHomMk
  have hj := N.point_equiv.isIso_homotopyCategoryHomMk
  refine ⟨e, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr ?_, ?_⟩
  · rw [← homMk_comp_homMk (N.point.compStruct v)]
    infer_instance
  · rw [readPointMap, readPointMap, ← diagramMap_comp (N.point.compStruct v),
      Category.assoc, negative_diagram, ← Category.assoc, Functor.whiskerRight_comp]
    erw [Category.assoc, negative_tail (F := F), Preadditive.comp_neg]

theorem readPointMap_iso : IsIso (readPointMap N N.point) := by
  have := isIso_diagramMap N.point N.point_equiv
  exact (Functor.isoWhiskerRight
    (asIso (diagramMap N.point) ≪≫ eqToIso (diagram_pre (T) (p))) (U) ≪≫
    Functor.isoWhiskerLeft (T) (CAlgEndpoint.singletonIso R (TotalLoc.endpoint R).2)).isIso_hom

/-- A point at which the identity differs from its negative detects
the two normalizations, even with all parameters still present. -/
theorem distinct_normalizations (j : J)
    (h : -𝟙 (((T) ⋙ Q).obj j) ≠ 𝟙 _) :
    ∃ e : Edge pt(apexFunctor N.cone) pt(nerveMap (T) ≫ p), e.IsEquivalence ∧
      readPointMap N e = -readPointMap N N.point ∧
      (readPointMap N e).app j ≠ (readPointMap N N.point).app j := by
  obtain ⟨e, he, ha⟩ := negative_normalization N
  refine ⟨e, he, ha, ?_⟩
  rw [ha]
  have := readPointMap_iso N
  let g := (readPointMap N N.point).app j
  intro eq
  apply h
  apply (cancel_epi g).mp
  rw [Preadditive.comp_neg, Category.comp_id]
  exact eq

end Masullo.Complete.EInfinity.AlgebraScalar
