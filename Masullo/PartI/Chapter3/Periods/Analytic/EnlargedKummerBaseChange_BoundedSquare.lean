module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_BoundedUnit

/-!
# The exact square on complexes

Paper: Complete I.3.5.3.1, p. 102. Compute the derived square directly on a bounded below complex.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {M N P D : Type 2} [Category.{1} M] [Category.{1} N]
  [Category.{1} P] [Category.{1} D] [Abelian M] [Abelian N] [Abelian P] [Abelian D]

local notation "cc" => ComplexShape.up ℤ
local notation "z" X:max => inDegreeZero X
local notation "mc" F:max => CategoryTheory.Functor.mapCochainComplexPlus F
local notation "s" X:max => CochainComplex.singleFunctor X 0
local notation "sg" F:max => HomologicalComplex.singleMapHomologicalComplex F cc 0
local notation "Δ₀" A:max => (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)
local notation "t" A:max => (ℕᵒᵖ ⥤ A)

open DerivedCategory.Plus
local notation "q" X:max => HomotopyCategory.Plus.quotient X
local notation "θ" X:max => DerivedCategory.Plus.quotientCompQhIso X
local notation "η" F:max => CategoryTheory.Functor.rightDerivedFunctorPlusUnit F
local notation "ηh" F:max => CategoryTheory.Functor.rightDerivedFunctorPlusUnith F
local notation "δ" F:max => CategoryTheory.Functor.mapDerivedCategoryPlus F
local notation "r" F:max => CategoryTheory.Functor.rightDerivedFunctorPlus F
local notation "fac" F:max => CategoryTheory.Functor.mapDerivedCategoryPlusFactorsh F
local notation "hp" F:max => CategoryTheory.Functor.mapHomotopyCategoryPlus F

variable [EnoughInjectives M] [EnoughInjectives P]
  (F : M ⥤ N) (G : P ⥤ D) (U : M ⥤ P) (V : N ⥤ D)
  [F.Additive] [G.Additive] [U.Additive] [V.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : F ⋙ V ⟶ U ⋙ G)
  (X : CochainComplex.Plus M)

omit [EnoughInjectives M] [EnoughInjectives P] in
private theorem comp_refl (F : M ⥤ N) (V : N ⥤ P) [F.Additive] [V.Additive] :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ V))).hom.app ((q M).obj X) =
      𝟙 _ := by
  apply ObjectProperty.hom_ext
  change (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V)) cc).hom.app
      ((HomotopyCategory.quotient M cc).obj X.obj) = 𝟙 _
  rfl

omit [EnoughInjectives M] [EnoughInjectives P] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] [PreservesFiniteLimits V] [PreservesFiniteColimits V] in
private theorem nat_plus :
    (NatTrans.mapHomotopyCategoryPlus e).app ((q M).obj X) =
      (q D).map (e.mapCochainComplexPlus.app X) := by
  apply ObjectProperty.hom_ext
  rfl

omit [EnoughInjectives M] [EnoughInjectives P] in
private theorem comp_inv (F : M ⥤ N) (V : N ⥤ P) [F.Additive] [V.Additive] :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ V))).inv.app ((q M).obj X) =
      𝟙 _ := by
  apply ObjectProperty.hom_ext
  change (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V)) cc).inv.app
      ((HomotopyCategory.quotient M cc).obj X.obj) = 𝟙 _
  rfl

theorem square_quotient :
    (δ V).map ((ηh F).app ((q M).obj X)) ≫
      (boundedSquareModel F G U V e).app (Qh.obj ((q M).obj X)) ≫
      (r G).map ((fac U).hom.app ((q M).obj X)) =
    (fac V).hom.app ((q N).obj ((mc F).obj X)) ≫
      Qh.map ((q D).map (e.mapCochainComplexPlus.app X)) ≫
      (ηh G).app ((q P).obj ((mc U).obj X)) := by
  rw [boundedSquareModel_fac_app, comp_refl, comp_inv, nat_plus]
  erw [Category.id_comp, Category.comp_id]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
