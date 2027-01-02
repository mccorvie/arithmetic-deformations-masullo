module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Reindex

/-!
# Selection and change of labels on Čech families

Paper: Complete I.3.5.3.1, pp. 102–103. The arrow from the restricted Čech complex is the restriction of the original comparison, including the identification of its source.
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


open PointwiseEta
variable {I : Type} [SmallCategory I]
local notation "ρ" v:max => Functor.obj (Functor.whiskeringLeft _ _ V) v


theorem selected_mapToSections
    (v : I ⥤ D'ᵒᵖ) (x : I ⥤ Cᵒᵖ) (b : v ⋙ (r ⋙ T).op ⟶ x) :
    selected v (r ⋙ T) x b (mapToSections R (restrictAugment r a) (restrictCover r h) g) =
      (der (ρ v)).map (reindexSource r M P).hom ≫
        (Functor.mapDerivedCategoryCompIso rr (ρ v)).hom.app (Q.obj (cochains M P)) ≫
        selected (v ⋙ r.op) T x b (mapToSections R a h g) := by
  rw [← mapToSections_reindex r R a h g, ← selected_reindex r v T x b]
  unfold selected
  rw [Functor.map_comp, Category.assoc]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
