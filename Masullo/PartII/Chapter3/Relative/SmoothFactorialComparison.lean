module

public import Masullo.PartII.Chapter3.Relative.SmoothFactorialRestriction
public import Masullo.PartII.Chapter3.Completed.SiteSectionsUncompleted
import Masullo.PartII.Chapter3.Relative.SmoothFactorialComparison_Imports

/-!
# Restriction equivalence `P_A(X) ⟶ C_A(X)` (R1 / II.3.5.1.2 c1)

Complete, Definition II.3.5.1.1, p. 186 (TeX 15416–15428) and Theorem II.3.5.1.2 (clause 1),
p. 187 (statement TeX 15451–15462, proof TeX 15463–15494).

Defines the printed restriction morphism `restrictFac : smoothCohomology f N k ⟶ completedCohomology f N k`
along `SmoothChart.ofEtale f`, pinned via `etaleDiagramIso` (`SmoothFactorialRestriction.lean`) and
`completedCohomology_iso_derivedLimit` (`SiteSectionsUncompleted.lean`), and states its invertibility
with `hc : G.IsICrystalline` explicit (the print states `I`-crystallinity at the start of the
preceding section §II.3.4.1, TeX 15007, and does not repeat it in §II.3.5 from TeX 15407; whether
it stands in §II.3.5 is with the owner).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.CompletedFunctoriality

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2
open Masullo.ADIV.SiteSectionsUncompleted

universe u

attribute [local instance] HasDerivedCategory.standard

section Comparison

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Definition II.3.5.1.1, p. 186 (TeX 15416–15428); Theorem II.3.5.1.2
(clause 1), p. 187 (TeX 15451–15462).
Restriction of derived limits from all smooth affine charts `SmoothChart f` to the
affine étale charts `Chart f` along `SmoothChart.ofEtale f`. -/
@[expose] def restrictCharts [Smooth f] :
    smoothCohomology f N k ⟶
      (derivedLimit A (Chart f)).obj
        (DerivedCategory.Plus.Q.obj
          ((reindex A (SmoothChart.ofEtale f)).mapCochainComplexPlus.obj
            (smoothDiagram f N k))) :=
  (limitPullback A (SmoothChart.ofEtale f)).app (smoothDiagram f N k)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (Equation II.3.3.3.2); Theorem II.3.5.1.2, p. 187.
The unique isomorphism `C_A(X) ≅ R lim_{(U,V)} Tot(ℰ^•_{U,V})` compatible with the natural
site comparison `e₀` of Lemma II.2.1.2.1 (`completedCohomology_iso_derivedLimit`). -/
@[expose] def facCech [Smooth f] :
    completedCohomology f N k ≅
      (derivedLimit A (Chart f)).obj (DerivedCategory.Plus.Q.obj (completedCechDiagram f N k)) :=
  (completedCohomology_iso_derivedLimit f N k).choose_spec.choose_spec.choose

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (Equation II.3.3.3.2).
Characterization of `facCech`: it is pinned by the unit square on `siteCohomology` and
the completion comparison square of `completedCohomology_comparison`. -/
theorem facCech_spec [Smooth f] :
    ∃ (ν : (Masullo.Foundations.ChartSite.globalSections A (EtaleChart.topology f N k)).mapCochainComplexPlus.obj
          (structureComplex f N k) ⟶
        (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (cechDiagram f N k))
      (e₀ : siteCohomology f N k ≅
        (derivedLimit A (Chart f)).obj (DerivedCategory.Plus.Q.obj (cechDiagram f N k))),
      (∀ (C : Chart f) (r : ℕ+), ν.hom.f 0 ≫ cochainAt N k C r =
          sectionAt N k ((C, .mk 0), OrderDual.toDual r)) ∧
      (Masullo.Foundations.ChartSite.globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app _ ≫ e₀.hom =
        DerivedCategory.Plus.Q.map ν ≫
          (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ ∧
      cohomologyCompletionMap f N k ≫ (facCech f N k).hom =
        e₀.hom ≫ (derivedLimit A (Chart f)).map
          (DerivedCategory.Plus.Q.map (cechCompletionMap f N k)) ∧
      ∀ e' : completedCohomology f N k ≅
          (derivedLimit A (Chart f)).obj (DerivedCategory.Plus.Q.obj (completedCechDiagram f N k)),
        cohomologyCompletionMap f N k ≫ e'.hom =
          e₀.hom ≫ (derivedLimit A (Chart f)).map
            (DerivedCategory.Plus.Q.map (cechCompletionMap f N k)) →
          e' = facCech f N k := by
  exact ⟨(completedCohomology_iso_derivedLimit f N k).choose,
    (completedCohomology_iso_derivedLimit f N k).choose_spec.choose,
    (completedCohomology_iso_derivedLimit f N k).choose_spec.choose_spec.choose_spec⟩

/-- Paper: Complete Definition II.3.5.1.1, p. 186 (TeX 15416–15428); Theorem II.3.5.1.2
(clause 1), p. 187 (TeX 15451–15462).
The printed restriction morphism `P_A(X) ⟶ C_A(X)` obtained by restricting derived limits
along `SmoothChart.ofEtale f`, identifying the restricted diagram via `etaleDiagramIso`,
and composing with `(facCech f N k).inv`. -/
@[expose] def restrictFac [Smooth f] :
    smoothCohomology f N k ⟶ completedCohomology f N k :=
  restrictCharts f N k ≫
    (derivedLimit A (Chart f)).map (DerivedCategory.Plus.Q.map (etaleDiagramIso f N k).hom) ≫
    (facCech f N k).inv

section

-- Transport invertibility across a naturality square whose horizontal maps
-- become invertible after applying the two functors.
private theorem isIso_app_iff_of_maps {C D : Type*} [Category* C] [Category* D]
    {F H : C ⥤ D} (α : F ⟶ H) {K L : C} (g : K ⟶ L)
    (hF : IsIso (F.map g)) (hH : IsIso (H.map g)) :
    IsIso (α.app K) ↔ IsIso (α.app L) := by
  rw [← isIso_comp_right_iff (α.app K) (H.map g), ← α.naturality, isIso_comp_left_iff]

-- The completion unit identifies a morphism between complete objects with
-- its image under derived completion.
private theorem isIso_of_complete_map {P Q : DerivedCategory.Plus (ModuleCat.{u} A)}
    (g : P ⟶ Q)
    (hP : IsIso ((ADIV.completionUnit G.I G.locallyPrincipal.fg).app P.obj))
    (hQ : IsIso ((ADIV.completionUnit G.I G.locallyPrincipal.fg).app Q.obj))
    (hg : IsIso ((completeCoefficients G).map g)) : IsIso g := by
  let η := ADIV.completionUnit G.I G.locallyPrincipal.fg
  have : IsIso (DerivedCategory.Plus.ι.map g) :=
    (isIso_comp_right_iff g.hom (η.app Q.obj)).mp
      ((congrArg IsIso (η.naturality g.hom)).mpr (IsIso.comp_isIso' hP hg))
  exact isIso_of_reflects_iso g DerivedCategory.Plus.ι

-- Compare on the same presentations throughout. First descend the big
-- étale hypersheaf, then use the two maps out of the uncompleted cochains.
private theorem restrictCharts_isIso [Smooth f] (hc : G.IsICrystalline) :
    IsIso (restrictCharts f N k) := by
  let Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))) := ⟨Over.mk f, inferInstanceAs (Smooth f)⟩
  let p := SmoothChart.toPresentation f
  let q := Chart.toPresentation (f := f)
  let L := completeCoefficients G
  let α := Functor.whiskerRight
    (Functor.whiskerLeft (reindex A p).mapCochainComplexPlus
      (limitPullback A (SmoothChart.ofEtale f))) L
  have hEt := isIso_app_iff_of_maps α (presentationToEtale N k)
    (complete_presentationToEtale_isIso N k hc Y)
    (complete_reindex_presentationToEtale_isIso N k hc q)
  have hFac := isIso_app_iff_of_maps α (presentationCompletion N k)
    (complete_presentationCompletion_isIso N k Y)
    (complete_reindex_presentationCompletion_isIso N k q)
  refine isIso_of_complete_map (G := G) _ (smoothCompletionUnit_isIso N k Y)
    (reindexCompletionUnit_isIso N k q) (hFac.mp (hEt.mpr ?_))
  exact @Functor.map_isIso _ _ _ _ _ _ L _ (bigEtaleLimit_restrict_isIso N k Y)

end

/-- Paper: Complete Theorem II.3.5.1.2 (clause 1), p. 187 (statement TeX 15451–15462,
proof TeX 15463–15494).
Standing hypothesis note: carries `hc : G.IsICrystalline` explicitly. The printed manuscript
states `I`-crystallinity at the start of the preceding section §II.3.4.1 (TeX 15007) and does
not repeat it in §II.3.5 (beginning at TeX 15407), while the proof uses the special-fibre
comparison at TeX 15463–15494 (matching `SmoothSiteEtalePullback.smoothToEtale_isIso`); whether
`I`-crystallinity stands in §II.3.5 is with the owner.
For any smooth `A₀`-scheme `X`, the printed restriction morphism `restrictFac : P_A(X) ⟶ C_A(X)`
is an isomorphism in `D⁺(A)`. -/
theorem restrictFac_isIso [Smooth f] (hc : G.IsICrystalline) :
    IsIso (restrictFac f N k) := by
  have := restrictCharts_isIso f N k hc
  unfold restrictFac
  infer_instance

end Comparison

end Masullo.PartII.Chapter3.CompletedFunctoriality

end
end
