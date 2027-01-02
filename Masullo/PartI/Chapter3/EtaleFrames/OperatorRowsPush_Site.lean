module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsPush_Values

/-!
# The derived comparison on the completed site

Paper: Complete I.3.5.3.1, pp. 102–103. The relation between a change of resolution and the prescribed comparison for the direct image is obtained before evaluating on any indexing diagram.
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


open FormalLeg.PushComposition

variable {B : Type 1} [Category.{0} B]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology B}
  {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
  {L : DerivedCategory (Sheaf J' (ModuleCat.{1} A))}
  (u : C ⥤ B) [u.IsContinuous J J'] [RepresentablyFlat u]

local notation "ps" j:max => sheafToPresheaf j V
local notation "push" => Functor.sheafPushforwardContinuous u V J J'
local notation "res" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) (Functor.op t)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "fac" F:max => Functor.mapDerivedCategoryFactors F
local notation "der" F:max => Functor.mapDerivedCategory F
local notation "RF" F:max => totalRightDerived F

variable (I : InjectiveModel K) (I' : InjectiveModel L)
    (a : K ⟶ (derivedPush J J' A u).obj L)
    (f : I.complex ⟶ ((u.sheafPushforwardContinuous (ModuleCat.{1} A) J J').mapHomologicalComplex (.up ℤ)).obj I'.complex)

theorem site_change_values
    (hf : Q.map f ≫ (values push I').hom = I.iso.hom ≫ a) :
    (values (ps J) I).hom ≫ (RF (ps J)).map a ≫ (sectionsReindex J J' A u).hom.app L =
      Q.map ((H (ps J)).map f) ≫ (fac (res u)).inv.app I'.presheaves ≫
        (der (res u)).map (values (ps J') I').hom := by
  let e : push ⋙ ps J ≅ (ps J') ⋙ res u := Iso.refl _
  have hi : IsIso (derivedComposite push (ps J) ((ps J') ⋙ res u) e) := by
    have := inverseImageLex J J' A u
    let b := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J J'
    have := b.isLeftAdjoint
    have := b.left_adjoint_additive
    exact derivedComposite_isIso _ _ _ e fun X _ =>
      CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ b X
  have hs : sectionsReindex J J' A u =
      exactReindex push (ps J) (ps J') (res u) e :=
    sectionsReindex_eq J J' A u
  have he : (Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom.app I'.complex = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    rfl
  have hr := reindex_value push (ps J) (ps J') (res u) e I I' a f hf
  erw [he, Q.map_id, Category.id_comp] at hr
  rw [hs]
  exact hr

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
