module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsUnit_Presheaves

/-!
# Naturality of the full coefficient arrow

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison across a change of site follows from the square of the two actual derived maps, with no choice of compatible lifts required.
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


open DirectComparison.Refinement
local notation "sg" F:max => HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0

variable {X : Sheaf J (ModuleCat.{1} A)} {Y : Sheaf J' (ModuleCat.{1} A)}
    {M : Cᵒᵖ ⥤ ModuleCat.{1} A} {N : Bᵒᵖ ⥤ ModuleCat.{1} A}
    (c : M ⟶ X.obj) (c' : N ⟶ Y.obj)
    (v : M ⟶ ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj u.op).obj N)
    (ρ : X ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J J').obj Y)

variable (I : InjectiveModel K) (I' : InjectiveModel L)
    (a : K ⟶ (derivedPush J J' A u).obj L)
    (b : Augments P T) (h : CechCovering J T P)
    (h' : CechCovering J' (T ⋙ u) (pushFamily u P))
    (i : (sing _).obj X ⟶ I.complex) (j : (sing _).obj Y ⟶ I'.complex)

theorem site_input_homotopy {f : I.complex ⟶ (H push).obj I'.complex}
    (e : c ≫ ρ.hom = v ≫ (res u).map c') (k : Homotopy (i ≫ f) (inputAlong push ρ j)) :
    Nonempty (Homotopy (inputAlong (ps J) c i ≫ (H (ps J)).map f)
      ((sing _).map v ≫ restrictInput u (inputAlong (ps J') c' j))) := by
  have m := inputAlongHomotopy (ps J) c k
  erw [inputAlong_post, inputAlong_square u c c' v ρ j e] at m
  exact ⟨m⟩

theorem mapToSections_coefficient (e : c ≫ ρ.hom = v ≫ (res u).map c')
    (k : inputMap I i ≫ a = singlePush push ρ ≫ (RF push).map (inputMap I' j)) :
    mapToSections I b h (inputAlong (ps J) c i) ≫ sectionsAcross u T a =
      Q.map (siteCochains u v P) ≫
        mapToSections I' (pushAugment u b) h' (inputAlong (ps J') c' j) := by
  have := inverseImageLex J J' A u
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J J'
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  obtain ⟨f, hf, ⟨hk⟩⟩ := exists_coefficient_lift push I I' a ρ i j k
  obtain ⟨m⟩ := site_input_homotopy u c c' v ρ I I' i j e hk
  exact mapToSections_across u I I' a f b h h' _ _ v hf m

theorem mapToSections_presheaf (e : c ≫ ρ.hom = v ≫ (res u).map c')
    (k : inputMap I i ≫ a = singlePush push ρ ≫ (RF push).map (inputMap I' j)) :
    mapToSections I b h ((sing _).map c ≫ presheafLift i) ≫ sectionsAcross u T a =
      Q.map (siteCochains u v P) ≫
        mapToSections I' (pushAugment u b) h' ((sing _).map c' ≫ presheafLift j) := by
  have r := mapToSections_coefficient u c c' v ρ I I' a b h h' i j e k
  rw [inputAlong_presheaf, inputAlong_presheaf] at r
  exact r

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
