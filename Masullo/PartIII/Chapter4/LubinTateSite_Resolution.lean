module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SiteTest
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Topology.Sheaves.Abelian
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ZariskiRestrictionSheaf
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Masullo.PartIII.Chapter4.LubinTateSite_Resolution_Imports

/-! Complete Proposition III.4.2.2.2, pp. 314–315.
Comparison of injective resolutions with the sheafification unit. -/

public section
noncomputable section

namespace Masullo.ADIII.LubinTateResolution

open CategoryTheory Limits HomologicalComplex

section

variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
    {L : C ⥤ A} {G : A ⥤ C} [G.Additive]

/-- A universal unit followed by a map becomes a quasi-isomorphism under the
left adjoint exactly when the map is one, if the counit is invertible. -/
theorem universal_comp_quasiIso_iff (adj : L ⊣ G) [L.Additive]
    (hc : ∀ X, IsIso (adj.counit.app X))
    {P : CochainComplex C ℕ} {K I : CochainComplex A ℕ}
    (u : P ⟶ (G.mapHomologicalComplex (.up ℕ)).obj K) (ι : K ⟶ I)
    (hu : ∀ T, Function.Bijective fun f : K ⟶ T ↦ u ≫ (G.mapHomologicalComplex (.up ℕ)).map f) :
    QuasiIso ((L.mapHomologicalComplex (.up ℕ)).map
      (u ≫ (G.mapHomologicalComplex (.up ℕ)).map ι)) ↔ QuasiIso ι := by
  let c := ComplexShape.up ℕ
  let adjC : L.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c :=
    { unit := (Functor.mapHomologicalComplexIdIso C c).inv ≫ adj.unit.mapHomologicalComplex c
      counit := adj.counit.mapHomologicalComplex c ≫ (Functor.mapHomologicalComplexIdIso A c).hom
      left_triangle_components K := by ext n; simp
      right_triangle_components K := by ext n; simp }
  let p := (adjC.homEquiv P K).symm u
  have hp : IsIso p := by
    apply isIso_of_coyoneda_map_bijective
    intro T
    have he : (fun g : K ⟶ T ↦ p ≫ g) =
        (adjC.homEquiv P T).symm ∘
          (fun g : K ⟶ T ↦ u ≫ (G.mapHomologicalComplex (.up ℕ)).map g) := by
      funext g
      exact (adjC.homEquiv_naturality_right_symm u g).symm
    rw [he]
    exact (adjC.homEquiv P T).symm.bijective.comp (hu T)
  let r := u ≫ (G.mapHomologicalComplex (ComplexShape.up ℕ)).map ι
  have hr : (L.mapHomologicalComplex (ComplexShape.up ℕ)).map r ≫ adjC.counit.app I =
      p ≫ ι := by
    exact (adjC.homEquiv_counit P I r).symm.trans (adjC.homEquiv_naturality_right_symm u ι)
  have : ∀ n, IsIso ((adjC.counit.app I).f n) := fun n ↦ by
    change IsIso (adj.counit.app (I.X n) ≫ 𝟙 (I.X n))
    exact (congrArg (fun f : L.obj (G.obj (I.X n)) ⟶ I.X n ↦ IsIso f)
      (Category.comp_id (adj.counit.app (I.X n)))).mpr (hc (I.X n))
  have : IsIso (adjC.counit.app I) := HomologicalComplex.Hom.isIso_of_components _
  change QuasiIso ((L.mapHomologicalComplex (.up ℕ)).map r) ↔ QuasiIso ι
  exact (quasiIso_iff_comp_right _ (adjC.counit.app I)).symm.trans
    ((congrArg (fun g : (L.mapHomologicalComplex (.up ℕ)).obj P ⟶ I ↦ QuasiIso g) hr).to_iff.trans (quasiIso_iff_comp_left p ι))

end

section Equivalence

variable {C A B : Type*} [Category* C] [Category* A] [Category* B]
  [Abelian C] [Abelian A] [Abelian B]

/-- The counit stays invertible after composing a reflection with an equivalence. -/
theorem comp_equiv_counit_isIso {L : C ⥤ A} {R : A ⥤ C} (adj : L ⊣ R)
    (hc : ∀ X, IsIso (adj.counit.app X)) (E : A ≌ B) (X : B) :
    IsIso ((adj.comp E.toAdjunction).counit.app X) := by
  rw [Adjunction.comp_counit_app]
  have := hc (E.inverse.obj X)
  have : IsIso (E.toAdjunction.counit.app X) := inferInstanceAs (IsIso (E.counitIso.hom.app X))
  infer_instance

/-- An equivalence between abelian categories is additive. -/
theorem equiv_additive (E : A ≌ B) : E.functor.Additive :=
  Functor.additive_of_preserves_binary_products _

end Equivalence

section CommonTests

variable {C : Type*} [Category.{0} C] {B : Type} [CommRing B]
    (J : GrothendieckTopology C)
    [HasSheafify J (ModuleCat.{0} B)]
    [∀ P : Cᵒᵖ ⥤ ModuleCat.{0} B, Presheaf.IsLocallyInjective J (toSheafify J P)]

/-- A sheafified quasi-isomorphism can be detected on sections by common
refining tests, as in the proof of Theorem I.3.2.1.4. -/
theorem quasiIso_of_common_tests
    {K L : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ} (f : K ⟶ L)
    (hf : QuasiIso (((presheafToSheaf J (ModuleCat.{0} B)).mapHomologicalComplex (.up ℕ)).map f))
    (h : ∀ (X : C) (S : Sieve X), S ∈ J X →
      ∃ T : Masullo.ADII.Descent.SiteTest X, T.Refines S ∧ T.Satisfies K ∧ T.Satisfies L) :
    QuasiIso f :=
  Masullo.ADII.Descent.quasiIso_of_common_tests J f hf h

end CommonTests

section Zariski

open AlgebraicGeometry Opposite

variable (X : Scheme.{0})

/-- Inclusion of the affine-open basis in the lattice of opens. -/
@[expose] def affineOpenInclusion : ↥X.affineOpens ⥤ X.Opens :=
  Monotone.functor (show Monotone (Subtype.val : X.affineOpens → X.Opens)
    from fun _ _ h ↦ h)

theorem affineOpenInclusion_coverDense :
    (affineOpenInclusion X).IsCoverDense (Opens.grothendieckTopology X) :=
  by
    apply (TopCat.Opens.coverDense_iff_isBasis _).mpr
    have he : Set.range (affineOpenInclusion X).obj = X.affineOpens := by
      ext U
      exact ⟨fun ⟨V, h⟩ ↦ h ▸ V.property, fun h ↦ ⟨⟨U, h⟩, rfl⟩⟩
    rw [he]
    exact X.isBasis_affineOpens

def affineOpenInclusion_fullyFaithful : (affineOpenInclusion X).FullyFaithful where
  preimage f := homOfLE (leOfHom f)

/-- Direct image along the inclusion of the Zariski site into the small étale site. -/
@[expose] def pushforward (Λ : Type) [CommRing Λ] :
    Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ) ⥤
      Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} Λ) :=
  (opensToEtale X).sheafPushforwardContinuous (ModuleCat.{0} Λ)
    (Opens.grothendieckTopology X) X.smallEtaleTopology

theorem pushforward_additive (Λ : Type) [CommRing Λ] : (pushforward X Λ).Additive := by
  have h : (pushforward X Λ).IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (opensToEtale X)
      (ModuleCat.{0} Λ) (Opens.grothendieckTopology X) X.smallEtaleTopology).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

/-- Direct image to the Zariski site preserves injective module sheaves,
since its left adjoint is given by a filtered Kan extension and sheafification. -/
theorem pushforward_preservesInjectives (Λ : Type) [CommRing Λ] :
    (pushforward X Λ).PreservesInjectiveObjects := by
  let G := opensToEtale X
  let A := ModuleCat.{0} Λ
  let J := Opens.grothendieckTopology X
  let K := X.smallEtaleTopology
  have hlan : PreservesFiniteLimits (G.op.lan (H := A)) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
    intro I _ _
    apply preservesLimitsOfShape_of_evaluation _ I
    intro V
    have : IsFiltered (CostructuredArrow G.op V) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence G V.unop)
    have : HasExactColimitsOfShape (CostructuredArrow G.op V) A := inferInstance
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimit A G.op V).symm
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A J K
  have : (Functor.sheafPullbackConstruction.sheafPullback G A J K).PreservesMonomorphisms := by
    have : PreservesFiniteLimits (Functor.sheafPullbackConstruction.sheafPullback G A J K) :=
      inferInstance
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

end Zariski

end Masullo.ADIII.LubinTateResolution
