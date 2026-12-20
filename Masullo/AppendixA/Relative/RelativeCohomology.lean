module

public import Masullo.AppendixA.Relative.Construction.DeRhamAlgebra
public import Masullo.AppendixA.Relative.Construction.Precision
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Resolution
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComparisons
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete
import Masullo.PartI.Chapter3.Relative.ProperCohomology.RelativeComparison

/-! Complete Theorem I.3.5.5.1, pp. 107–108, including the two displays
on p. 108. All the clauses below concern the same functorial strict
chain algebra and the same complex used for small étale cohomology. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory AlgebraicGeometry HomologicalComplex Higher RelativeTotal
open Projectivity GlobalRational SpecialComparison.GaussManin
open Masullo.ADI.Scholze Masullo.ADI.Scholze.Construction
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "D" => CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars
  (constAug R)
local notation "K" => chainModel F
local notation "G" => relativeComplex F
local notation "oneI" => FintypeCat.of (Fin 1)

/-- The natural derived comparison on the strict algebra. First apply
the canonical derived comparison with its ordinary algebra reduction.
Then use the signed comparison to normalized forms. -/
@[expose] def relativeSpecialFibre :
    K ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⋙ (D).functor ≅
      relDeRham R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R) ⋙
        DerivedCategory.Q := by
  let u := Functor.whiskerLeft ((K) ⋙ ChainAlgebra.evaluation _) (D).comparison
  have hu (E : Sm) : IsIso (u.app E) := levels_compute F E oneI ⟨0⟩
  letI := NatIso.isIso_of_isIso_app u
  exact asIso u ≪≫ deRhamIso F

/-- The special fibre identification uses the same comparison as the
algebra and product statements. -/
theorem relativeSpecialFibre_hom (E : Sm) :
    (relativeSpecialFibre F).hom.app E =
      (D).comparison.app (((K).obj E).level oneI) ≫ (deRhamIso F).hom.app E := rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The presheaf on the affine
étale basis already computes the restriction of the chosen injective
resolution on the small étale site. Properness is unnecessary here. -/
theorem relative_affine_etale {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] : AffineComparison f G (exists_relResolution f G).choose :=
  relChartComparison_quasiIso f G (smoothScheme_of_frame f F)
    (relEtaleComplex_choice f G)
    (relChart_satisfies f F G (chainModel_and_properProjective F).1
      fun g => relDeRhamMap_choice g)

/-- Paper: Complete Theorem I.3.5.5.1, Lemma A.7.3.7 and Proposition A.7.3.8, pp. 107–108, 579. Relative cohomology and
projectivity, with (I.3.5.5.2) and (I.3.5.5.3). The chosen algebra is a
homotopy limit of the diagram of discrete algebras. Its derived reduction
is represented by a natural strict algebra quotient and the comparison
preserves units and products on cohomology. The same model computes the
framed Jackson complexes, the rational tower on smooth algebras and
proper global sections, and the successive integral layers. The global
identification on the special fibre is induced by the actual reduction
map on cohomology. -/
theorem relative_cohomology_and_projectivity :
    IAlgebra.IsHomotopyLimit
      (IAlgebra.diagramEquivalences (RelativeAlgebra.weakEquivalences (A)) (Sm))
      (relativeNerve F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
        (RelativeAlgebra.discrete (A)).embed).flip (K) ∧
    IsRelativeComplexModel F K G ∧ DeRhamAlgebra K ∧
    (∀ E : Sm, RespectsProducts E ((reduced F).obj E) ((deRhamIso F).app E) ∧
      (relativeSpecialFibre F).hom.app E =
        (D).comparison.app (((K).obj E).level oneI) ≫ (deRhamIso F).hom.app E) ∧
    (∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f],
      AffineComparison f G (exists_relResolution f G).choose) ∧
    (∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f],
      GlobalComparisons f G) ∧
    ComputesPrec G ∧ LayerSequences G ∧ ProperProjective G ∧
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f],
      (∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) →
      ∀ j : ℤ, ∃ e : (ModuleCat.extendScalars (constAug R)).obj (relCoh f G j) ≅
        relDeRhamCoh f j, ∀ x, e.hom
          ((ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app (relCoh f G j) x) =
            reduceH F f j x := by
  obtain ⟨hm, hp⟩ := chainModel_and_properProjective F
  refine ⟨RelativeAlgebra.limit_family (A) (relativeNerve F), hm, deRhamAlgebra F,
    fun E => ⟨deRhamIso_products F E, relativeSpecialFibre_hom F E⟩,
    fun _ f _ => relative_affine_etale F f,
    fun _ f _ _ => globalComparisons_of_model f hm,
    computesPrec F, layerSequences F, hp, ?_⟩
  intro X f _ _ hproj j
  obtain ⟨e, he, _⟩ := proper_boundary F f j hproj
  exact ⟨e, fun x => (he x).trans ((globalReduction_apply F f j x).trans (reduceH_apply F f j x).symm)⟩

end Masullo.ADII.Scholze
