module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsPush_Site

/-!
# Derived sections on a diagram under a change of site

Paper: Complete I.3.5.3.1, pp. 102–103. The induced map is computed on the chosen complexes. It agrees with transport whenever the site comparison is invertible.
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


/-- The map of complexes of sections for a (possibly noninvertible) derived comparison. -/
@[expose] def sectionsAcross (T : D ⥤ C) (b : K ⟶ (derivedPush J J' A u).obj L) : sectionsOver J A T K ⟶ sectionsOver J' A (T ⋙ u) L :=
  (der (res T)).map ((RF (ps J)).map b ≫ (sectionsReindex J J' A u).hom.app L) ≫
    (Functor.mapDerivedCategoryCompIso (res u) (res T)).hom.app ((RF (ps J')).obj L)

theorem sectionsAcross_iso (T : D ⥤ C) (e : K ≅ (derivedPush J J' A u).obj L) :
    sectionsAcross u T e.hom = (sectionsTransport J J' A u T e).hom := rfl

theorem sectionsAcross_values (T : D ⥤ C)
    (hf : Q.map f ≫ (values push I').hom = I.iso.hom ≫ a) :
    Q.map (complexSectionsMap ((H (ps J)).map f) T) ≫ (sections I' (T ⋙ u)).hom =
      (sections I T).hom ≫ sectionsAcross u T a := by
  have e := congrArg (der (res T)).map (site_change_values u I I' a f hf)
  rw [(der (res T)).map_comp, (der (res T)).map_comp (Q.map _)] at e
  have m := factor_natural (res T) ((H (ps J)).map f)
  have n := factor_comp_value (res u) (res T) I'.presheaves (values (ps J') I').hom
  symm
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) m).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) n)))

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
