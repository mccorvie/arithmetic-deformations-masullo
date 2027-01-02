module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsNerve_Descent

/-!
# The comparison for different representatives and resolutions

Paper: Complete I.3.5.3.1, pp. 102–103. Naturality in the coefficients and the derived target, with homotopy independence before applying Čech descent.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (ComplexShape.up ℤ) 0
local notation "emb" => ComplexShape.embeddingUpNat

variable {P P' : SimplicialObject (D ⥤ C)} {T T' : D ⥤ C}

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens

attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

variable {J : GrothendieckTopology C} {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    (R : InjectiveModel K) (a : Augments P T) (h : CechCovering J T P)

variable {L : DerivedCategory (Sheaf J (ModuleCat.{1} A))} (S : InjectiveModel L)
    {M M' : Cᵒᵖ ⥤ ModuleCat.{1} A} (g : (sing _).obj M ⟶ R.presheaves)

theorem toNerve_homotopy {N : Ch (Cᵒᵖ ⥤ V)} {g₁ g₂ : (sing _).obj M ⟶ N}
    (H : Homotopy g₁ g₂) (P : SimplicialObject (D ⥤ C)) :
    Q.map (toNerve P g₁) = Q.map (toNerve P g₂) := by
  unfold toNerve
  rw [cechTotal.map_comp, cechTotal.map_comp]
  exact Q_map_eq_of_homotopy _ (((nerveSectionsHomotopy H P).compLeft _).compLeft _)

theorem changeTarget (f : R.presheaves ⟶ S.presheaves) (l : sectionsOver J A T K ⟶ sectionsOver J A T L)
    (hf : Q.map (complexSectionsMap f T) ≫ (sections S T).hom = (sections R T).hom ≫ l) :
    mapToSections S a h (g ≫ f) = mapToSections R a h g ≫ l := by
  have e : Q.map (cechTotal.map (nerveSectionsMap P f)) ≫ (descent S a h).inv =
      (descent R a h).inv ≫ Q.map (complexSectionsMap f T) := by
    rw [← cancel_epi (descent R a h).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (descent S a h).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Q.map_comp _ _).symm.trans
      ((congrArg Q.map (nerveToTotal_naturality a.app a.naturality f)).trans (Q.map_comp _ _))
  unfold mapToSections
  rw [toNerve_post, Q.map_comp, Category.assoc, reassoc_of% e, hf, Category.assoc, Category.assoc]

theorem post (f : R.complex ⟶ S.complex) (u : K ⟶ L)
    (hf : Q.map f ≫ S.iso.hom = R.iso.hom ≫ u) :
    mapToSections S a h (g ≫ ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).map f) =
      mapToSections R a h g ≫ sectionsMapOver J A T u :=
  changeTarget R a h S g _ _ (sections_values R S f u hf T)

theorem pre (v : M' ⟶ M) :
    mapToSections R a h ((sing _).map v ≫ g) =
      Q.map (HomologicalComplex.extendMap ((alternatingCofaceMapComplex _).map
        (nerveModulesMap v P)) emb) ≫ mapToSections R a h g := by
  erw [mapToSections, toNerve_pre, Q.map_comp, Category.assoc, mapToSections]
  rfl


variable {Z : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ}
    (χ : (sing _).obj M ⟶ ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).obj Z)
    (φ : Z ⟶ R.complex) (ψ : Z ⟶ S.complex)

/-- Changing the representative, the resolution and the target at once. -/
theorem representative (u : K ⟶ L)
    (e : Q.map φ ≫ R.iso.hom ≫ u = Q.map ψ ≫ S.iso.hom) :
    mapToSections R a h (χ ≫ ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).map φ) ≫
        sectionsMapOver J A T u =
      mapToSections S a h (χ ≫ ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).map ψ) := by
  obtain ⟨f, hf⟩ := S.exists_lift R.complex (R.iso.hom ≫ u)
  obtain ⟨H⟩ := S.lift_homotopy (φ ≫ f) ψ (by rw [Q.map_comp, Category.assoc, hf, e])
  let s := (sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)
  have e' : (χ ≫ s.map φ) ≫ s.map f = χ ≫ s.map (φ ≫ f) :=
    (Category.assoc _ _ _).trans (congrArg (χ ≫ ·) (s.map_comp _ _).symm)
  refine (post R a h S (χ ≫ s.map φ) f u hf).symm.trans ?_
  change mapToSections S a h ((χ ≫ s.map φ) ≫ s.map f) = mapToSections S a h (χ ≫ s.map ψ)
  refine (congrArg (mapToSections S a h (M := M)) e').trans ?_
  have H' : Homotopy (χ ≫ s.map (φ ≫ f)) (χ ≫ s.map ψ) :=
    ((sheafToPresheaf J (ModuleCat.{1} A)).mapHomotopy H).compLeft χ
  exact congrArg (· ≫ (descent S a h).inv ≫ (sections S T).hom) (toNerve_homotopy H' P)

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
