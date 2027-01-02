module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenDetection_Evaluation

/-!
# Testing a family on a restriction

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluation of the original comparison on a row agrees up to isomorphisms with evaluation on a restricted family containing the row.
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


local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t

theorem test_restrict {H : Type*} [Category* H] (W : DerivedCategory V ⥤ H) (i : D') :
    IsIso (W.map ((der (ev (op (r.obj i)))).map (mapToSections R a h g))) ↔
      IsIso (W.map ((der (ev (op i))).map
        (mapToSections R (restrictAugment r a) (restrictCover r h) g))) := by
  rw [← mapToSections_reindex r R a h g]
  simp only [Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff]
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (Functor.mapDerivedCategoryCompIso rr (ev (op i))) W)
      (mapToSections R a h g)).symm

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
