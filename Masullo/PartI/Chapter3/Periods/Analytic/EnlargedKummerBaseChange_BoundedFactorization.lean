module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_BoundedSquare

/-!
# The unit law of the derived square

Paper: Complete I.3.5.3.1, p. 102. Apply the quotient factorization to the units on complexes.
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

theorem square_complex :
    (δ V).map ((η F).app X) ≫ (boundedSquareModel F G U V e).app (Q.obj X) ≫
      (r G).map (plusFactor U X) =
    plusFactor V ((mc F).obj X) ≫ Q.map (e.mapCochainComplexPlus.app X) ≫
      (η G).app ((mc U).obj X) := by
  have h : (δ V).map ((r F).map ((θ M).hom.app X)) ≫
      (boundedSquareModel F G U V e).app (Q.obj X) =
      (boundedSquareModel F G U V e).app (Qh.obj ((q M).obj X)) ≫
        (r G).map ((δ U).map ((θ M).hom.app X)) :=
    (boundedSquareModel F G U V e).naturality _
  apply (cancel_mono ((r G).map ((θ P).inv.app ((mc U).obj X)))).mp
  rw [bounded_unit, bounded_unit, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((δ V).map ((r F).map _)), h, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← bounded_factor, square_quotient,
    bounded_factor]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  erw [← (θ D).inv.naturality_assoc (e.mapCochainComplexPlus.app X),
    ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
