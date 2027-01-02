module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsUnit_Strict

/-!
# Presheaf representatives along the direct image

Paper: Complete I.3.5.3.1, pp. 102–103. The strict comparison uses the given square of presheaf coefficients.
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

theorem inputAlong_presheaf {W : Ch (Sheaf J (ModuleCat.{1} A))} (i : (sing _).obj X ⟶ W) :
    inputAlong (ps J) c i = (sing _).map c ≫ presheafLift i := by
  refine congrArg ((sing _).map c ≫ ·) ?_
  apply zeroValue_injective
  exact (presheafLift_f i).trans (by
    unfold zeroValue
    rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    rfl) |>.symm

theorem inputAlong_restrict {W : Ch (Bᵒᵖ ⥤ ModuleCat.{1} A)} (j : (sing _).obj N ⟶ W) :
    inputAlong (res u) v j = (sing _).map v ≫ restrictInput u j := by
  refine congrArg ((sing _).map v ≫ ·) ?_
  apply congrArg (· ≫ (H (res u)).map j)
  apply zeroValue_injective
  unfold zeroValue
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self, Iso.inv_hom_id_assoc]
  exact (singleSections_f N u).symm

theorem inputAlong_square {W : Ch (Sheaf J' (ModuleCat.{1} A))}
    (j : (sing _).obj Y ⟶ W) (e : c ≫ ρ.hom = v ≫ (res u).map c') :
    inputAlong (ps J) c (inputAlong push ρ j) =
      (sing _).map v ≫ restrictInput u (inputAlong (ps J') c' j) := by
  erw [← inputAlong_restrict]
  apply zeroValue_injective
  erw [zeroValue_inputAlong, zeroValue_inputAlong, zeroValue_inputAlong,
    zeroValue_inputAlong, (ps J).map_comp, (res u).map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
