module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Stages
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.LeftTExactness
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModuleSheafAcyclicity
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.SheafificationOfTheCohomologyPresheaf

/-! # Forgetting scalars in the unbounded direct image

For a ℤ-flat coefficient ring, extension from ℤ is exact even on sheaves.
Thus forgetting scalars takes K-injectives to K-injectives. A comparison
built by right derived descent may be tested on those resolutions.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard

open Stacks.Cohomology.SiteCohomologyPresheaf

section

variable {M N P Q : Type*} [Category* M] [Category* N] [Category* P] [Category* Q]
  [Abelian M] [Abelian N] [Abelian P] [Abelian Q]
  [IsGrothendieckAbelian.{1} M] [IsGrothendieckAbelian.{1} P]

/-- Comparison of derived functors induced by an exact change of coefficients. -/
@[expose] def forgetSquare (F : M ⥤ N) (G : P ⥤ Q) (U : M ⥤ P) (V : N ⥤ Q)
    [F.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : F ⋙ V ⟶ U ⋙ G) :
    totalRightDerived F ⋙ V.mapDerivedCategory ⟶ U.mapDerivedCategory ⋙ totalRightDerived G := by
  let β := (homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso P (ComplexShape.up ℤ))
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  refine Functor.rightDerivedDesc _ (totalRightDerivedCompUnit (homotopyMap F)
    V.mapDerivedCategory) (HomotopyCategory.quasiIso M (ComplexShape.up ℤ)) _ ?_
  exact (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (F.mapHomotopyCategory (.up ℤ)) V.mapDerivedCategoryFactorsh.hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V)) (.up ℤ)).hom
      DerivedCategory.Qh ≫
    Functor.whiskerRight (NatTrans.mapHomotopyCategory e (.up ℤ)) DerivedCategory.Qh ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (U ⋙ G)) (.up ℤ)).inv
      DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (U.mapHomotopyCategory (.up ℤ)) β ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight U.mapDerivedCategoryFactorsh.inv (totalRightDerived G) ≫
    (Functor.associator _ _ _).hom

private theorem homotopyId (F : M ⥤ Q) [F.Additive] :
    IsIso (NatTrans.mapHomotopyCategory (𝟙 F) (.up ℤ)) := by
  rw [NatTrans.mapHomotopyCategory_id]
  infer_instance

private theorem forgetSquare_iso (F : M ⥤ N) (G : P ⥤ Q) (U : M ⥤ P) (V : N ⥤ Q)
    [F.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : F ⋙ V ⟶ U ⋙ G)
    [IsIso (NatTrans.mapHomotopyCategory e (.up ℤ))]
    (hU : ∀ I : CochainComplex M ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((U.mapHomologicalComplex (.up ℤ)).obj I)) :
    IsIso (forgetSquare F G U V e) := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  unfold forgetSquare
  apply (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).mp
  apply Stacks.Injectives.KInjectiveResolution.isRightDerivedFunctor_of_isIso_app_quotient_isKInjective
    (Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian M)
  intro I hI
  let β := (homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso P (.up ℤ))
  have := hU I hI
  have : IsIso (β.app ((U.mapHomotopyCategory (.up ℤ)).obj
      ((HomotopyCategory.quotient M (.up ℤ)).obj I))) :=
    isIso_totalRightDerivedUnit_app_of_isKInjective G ((U.mapHomologicalComplex (.up ℤ)).obj I)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

end

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A]

section

private theorem extendLex [Module.Flat ℤ A] :
    PreservesFiniteLimits (ModuleCat.extendScalarsFromInt.{1} A) := by
  let L := ModuleCat.extendScalarsFromInt.{1} A
  have : L.IsLeftAdjoint := (ModuleCat.extendScalarsFromIntAdj A).isLeftAdjoint
  have : L.PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    exact (ModuleCat.mono_iff_injective _).mpr
      (Module.Flat.lTensor_preserves_injective_linearMap (M := A) f.hom.toIntLinearMap
        ((AddCommGrpCat.mono_iff_injective f).mp hf))
  have : L.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels L
  exact L.preservesFiniteLimits_of_preservesHomology

end

local instance abelianGrothendieckComparison {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (T : GrothendieckTopology D) [HasSheafify T AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf T AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} T AddCommGrpCat.{1}

local instance moduleGrothendieckComparison :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

/-- Forget module scalars on the underlying sheaf. -/
@[expose] def moduleForget : Sheaf J (ModuleCat.{1} A) ⥤ Sheaf J AddCommGrpCat.{1} :=
  sheafCompose J (forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1})

local instance forgetLex : PreservesFiniteLimits (moduleForget J A) :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteLimits_sheafCompose_forget₂.{1} J A

local instance forgetRex : PreservesFiniteColimits (moduleForget J A) :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteColimits_sheafCompose_forget₂.{1} J A

local instance forgetAdditive : (moduleForget J A).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Scalar restriction from a flat ring preserves unbounded K-injectives. -/
theorem underlying_kInjective [Module.Flat ℤ A]
    (I : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective (((moduleForget J A).mapHomologicalComplex (.up ℤ)).obj I) := by
  let L := Sheaf.composeAndSheafify J (ModuleCat.extendScalarsFromInt.{1} A)
  let adj : L ⊣ moduleForget J A := Stacks.Cohomology.ModuleSheaf.sheafExtendScalarsFromIntAdj J A
  have := extendLex A
  have := adj.isLeftAdjoint
  have : L.Additive := adj.left_adjoint_additive
  have : L.PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    let E := ModuleCat.extendScalarsFromInt.{1} A
    have (i : Cᵒᵖ) : Mono ((Functor.whiskerRight f.hom E).app i) :=
      E.map_mono (((sheafToPresheaf J AddCommGrpCat.{1} ⋙
        (evaluation Cᵒᵖ _).obj i)).map f)
    have : Mono (Functor.whiskerRight f.hom E) := NatTrans.mono_of_mono_app _
    exact (presheafToSheaf J (ModuleCat.{1} A)).map_mono (Functor.whiskerRight f.hom E)
  have : L.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels L
  have := L.preservesFiniteLimits_of_preservesHomology
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ L adj I

variable (u : C ⥤ B) [u.IsContinuous J K]

/-- Unbounded direct image of abelian sheaves. -/
@[expose] def abelianPush :
    DerivedCategory (Sheaf K AddCommGrpCat.{1}) ⥤ DerivedCategory (Sheaf J AddCommGrpCat.{1}) :=
  totalRightDerived (u.sheafPushforwardContinuous AddCommGrpCat.{1} J K)

/-- Derived descent of the identity square between the two direct images. -/
@[expose] def forgetComparison :
    totalRightDerived (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K) ⋙
        (moduleForget J A).mapDerivedCategory ⟶
      (moduleForget K A).mapDerivedCategory ⋙ abelianPush J K u :=
  forgetSquare (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
    (u.sheafPushforwardContinuous AddCommGrpCat.{1} J K) (moduleForget K A) (moduleForget J A) (𝟙 _)

theorem forgetComparison_isIso [Module.Flat ℤ A] : IsIso (forgetComparison J K A u) := by
  unfold forgetComparison
  apply +allowSynthFailures forgetSquare_iso
  · exact homotopyId (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙ moduleForget J A)
  · intro I hI
    exact underlying_kInjective K A I


end Masullo.Foundations.PrismaticSite.AOmega
