module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsPush_Sections

/-!
# Strict Čech arrows and a change of site

Paper: Complete I.3.5.3.1, pp. 102–103. Postcomposition acts on all the powers and their augmentations simultaneously. The change in the degree-zero comparison is computed on complexes.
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


/-- Postcomposition of all powers of a family with the functor of sites. -/
@[expose] def pushFamily (S : SimplicialObject (D ⥤ C)) : SimplicialObject (D ⥤ B) :=
  S ⋙ (Functor.whiskeringRight D C B).obj u

/-- The pushed augmentation. -/
@[expose] def pushAugment (b : Augments P T) : Augments (pushFamily u P) (T ⋙ u) where
  app i := Functor.whiskerRight (b.app i) u
  naturality {_n m} σ := ((Functor.whiskeringRight D C B).obj u |>.map_comp (P.map σ) (b.app m)).symm.trans
    (congrArg ((Functor.whiskeringRight D C B).obj u).map (b.naturality σ))

variable {N : Bᵒᵖ ⥤ ModuleCat.{1} A} {W : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ}

/-- Precompose a representative on B by u on the presheaf side. -/
@[expose] def restrictInput (g : (sing _).obj N ⟶ W) :
    (sing _).obj ((res u).obj N) ⟶ (H (res u)).obj W :=
  (singleSections N u).hom ≫ (H (res u)).map g

theorem restrictInput_sections (g : (sing _).obj N ⟶ W) (T : D ⥤ C) :
    (singleSections ((res u).obj N) T).hom ≫ complexSectionsMap (restrictInput u g) T =
      (singleSections N (T ⋙ u)).hom ≫ complexSectionsMap g (T ⋙ u) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [← cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (T.op ⋙ (res u).obj N)).inv,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
    singleSections_f]
  have h := singleSections_f N (T ⋙ u)
  have m := singleSections_f N u
  erw [← Category.assoc _ _ ((complexSectionsMap g (T ⋙ u)).f 0), h]
  change (res T).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 ((res u).obj N)).inv ≫
      (res T).map ((singleSections N u).hom.f 0 ≫ (res u).map (g.f 0)) = _
  erw [← (res T).map_comp, ← Category.assoc, m, (res T).map_comp]
  rfl

theorem toNerve_push (g : (sing _).obj N ⟶ W) (P : SimplicialObject (D ⥤ C)) :
    toNerve P (restrictInput u g) = toNerve (pushFamily u P) g := by
  unfold toNerve
  apply congrArg (_ ≫ ·)
  apply congrArg cechTotal.map
  apply NatTrans.ext
  funext i
  rw [NatTrans.comp_app, NatTrans.comp_app, nerveSingle_app, nerveSingle_app]
  exact restrictInput_sections u g (P.obj (op i))

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
