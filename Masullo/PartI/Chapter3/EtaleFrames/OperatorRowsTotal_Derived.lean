module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Reindex
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Localization

/-!
# Reindex the derived comparison on an augmented nerve

Paper: Complete I.3.5.3.1, pp. 102–103. The square in the derived category of diagrams is computed on the same resolution. The proof uses both edge calculations before passing to the derived category.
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

variable {D' : Type 1} [Category.{0} D'] (r : D' ⥤ D)
local notation "rr" => (Functor.obj (Functor.whiskeringLeft (Opposite D') (Opposite D) V) (Functor.op r))

variable {J : GrothendieckTopology C} {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    (R : InjectiveModel K) (a : Augments P T) (h : CechCovering J T P)
    {M : Cᵒᵖ ⥤ ModuleCat.{1} A} (g : (sing _).obj M ⟶ R.presheaves)

local notation "res" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) (Functor.op t)
local notation "fac" F:max => Functor.mapDerivedCategoryFactors F
local notation "der" F:max => Functor.mapDerivedCategory F

variable (T K) in
/-- Composition of the indexing functor and the diagram on the original site. -/
@[expose] def reindexTarget :
    (der rr).obj (sectionsOver J A T K) ≅ sectionsOver J A (r ⋙ T) K :=
  (Functor.mapDerivedCategoryCompIso (res T) rr).app _

theorem reindexTarget_sections (T : D ⥤ C) :
    (fac rr).inv.app (complexSections R.presheaves T) ≫
        (der rr).map (sections R T).hom ≫ (reindexTarget T r K).hom =
      (sections R (r ⋙ T)).hom :=
  factor_comp_value (res T) rr R.presheaves
    (values (sheafToPresheaf J (ModuleCat.{1} A)) R).hom

/-- Identification of the ordinary alternating complexes before and after reindexing. -/
@[expose] def reindexSource (M : Cᵒᵖ ⥤ ModuleCat.{1} A) (P : SimplicialObject (D ⥤ C)) :
    Q.obj (cochains M (restrictFamily r P)) ≅ (der rr).obj (Q.obj (cochains M P)) :=
  Q.mapIso (mapChains rr (nerveModules M P)) ≪≫ (fac rr).symm.app (cochains M P)

theorem reindexDescent :
    (reindexSource r M P).hom ≫
      (der rr).map (Q.map (toNerve P g) ≫ (descent R a h).inv) =
    Q.map (toNerve (restrictFamily r P) g) ≫
      (descent R (restrictAugment r a) (restrictCover r h)).inv ≫
      (fac rr).inv.app (complexSections R.presheaves T) := by
  refine (Category.assoc _ _ _).trans ?_
  exact compareRoof rr (toNerve P g) (toNerve (restrictFamily r P) g)
    (nerveToTotal R.presheaves a.app a.naturality)
    (nerveToTotal R.presheaves (restrictAugment r a).app (restrictAugment r a).naturality)
    (descent R a h) (descent R (restrictAugment r a) (restrictCover r h)) rfl rfl
    (mapChains rr (nerveModules M P)).hom (totalAcross rr (nerveSections R.presheaves P))
    (toNerve_restrict r g P) (augmentation_restrict r a)

theorem mapToSections_reindex :
    (reindexSource r M P).hom ≫ (der rr).map (mapToSections R a h g) ≫ (reindexTarget T r K).hom =
      mapToSections R (restrictAugment r a) (restrictCover r h) g := by
  have h₁ := reindexDescent r R a h g
  have h₂ := reindexTarget_sections r R T
  unfold mapToSections
  rw [← Category.assoc (Q.map (toNerve P g)), Functor.map_comp,
    Category.assoc ((der rr).map _) _ _, ← Category.assoc (reindexSource r M P).hom,
    h₁, Category.assoc]
  erw [Category.assoc, h₂]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
