module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedFibreComparisonReduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections_Derived
import StacksFrontier.Homology.HomComplex.RHom.ChangeOfRingsTransposeLocalization

/-!
# Scalar extension and change of module universe

Complete, Theorem II.3.8.2.1, p. 208. Compute the derived transpose on a
complex before identifying either end with a complex of sections.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre.Transpose

open CategoryTheory DerivedCategory HomologicalComplex CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard DerivedCriterion.extend_additive
universe u

variable {R S : Type u} [CommRing R] [CommRing S] (q : R →+* S)

local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "U" => ModuleCat.restrictScalars q

/-- The two factorizations through the localization, identifying restriction
before the universe lift with restriction after it. -/
@[expose] def exchange :
    (ModuleCat.restrictScalars.{u} q).mapDerivedCategory ⋙
      (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory ≅
    (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{u} q)
      (ModuleCat.uliftFunctor.{u+1,u} R) ≪≫
    (Functor.mapDerivedCategoryCompIso (ModuleCat.uliftFunctor.{u+1,u} S)
      (ModuleCat.restrictScalars.{u+1} q)).symm

section Factors
private theorem comp_factor {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    (X : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso F G).hom.app (Q.obj X) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
        G.mapDerivedCategoryFactors.hom.app ((mc F).obj X) ≫
          (F ⋙ G).mapDerivedCategoryFactors.inv.app X := by
  have h : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app X =
      𝟙 ((mc (F ⋙ G)).obj X) := by
    ext i : 1
    rfl
  erw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, h, Q.map_id, Category.id_comp]

private theorem exchange_factor (Y : CochainComplex (ModuleCat.{u} S) ℤ) :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map
        ((ModuleCat.restrictScalars.{u} q).mapDerivedCategoryFactors.inv.app Y) ≫
      (exchange q).hom.app (Q.obj Y) =
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors.hom.app ((mc (U)).obj Y) ≫
      (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.inv.app
        ((mc (ModuleCat.uliftFunctor.{u+1,u} S)).obj Y) ≫
      (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map
        ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategoryFactors.inv.app Y) := by
  let T := ModuleCat.uliftFunctor.{u+1,u} S
  let L := ModuleCat.restrictScalars.{u+1} q
  rw [← cancel_mono ((Functor.mapDerivedCategoryCompIso T L).hom.app (Q.obj Y))]
  erw [exchange, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id, comp_factor,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    comp_factor, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
  rfl
end Factors

/-- The comparison of tensor products with the quotient before and after lifting. -/
@[expose] def tensorIso (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (mc (ModuleCat.extendScalars.{u,u,u+1} q)).obj
      ((mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj K) ≅
      (mc (ModuleCat.uliftFunctor.{u+1,u} S)).obj
        ((mc (ModuleCat.extendScalars.{u,u,u} q)).obj K) := by
  let e (M : ModuleCat.{u} R) :
      (ModuleCat.extendScalars.{u,u,u+1} q).obj ((ModuleCat.uliftFunctor.{u+1,u} R).obj M) ≅
        (ModuleCat.uliftFunctor.{u+1,u} S).obj ((ModuleCat.extendScalars.{u,u,u} q).obj M) :=
    letI := q.toAlgebra
    LinearEquiv.toModuleIso
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
        (ULift.moduleEquiv (R := R) (M := M))).trans
        (ULift.moduleEquiv (R := S) (M := TensorProduct R S M)).symm)
  refine HomologicalComplex.Hom.isoOfComponents (fun i => e (K.X i)) ?_
  intro i j _
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  rfl

section Tensor

local instance extensionAdditive : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).left_adjoint_additive

variable (X : CochainComplex (ModuleCat.{u} R) ℤ) (Y : CochainComplex (ModuleCat.{u} S) ℤ)

private theorem tensor_unit
    (g : (mc (ModuleCat.extendScalars.{u,u,u} q)).obj X ⟶ Y)
    (c : X ⟶ (mc (ModuleCat.restrictScalars.{u} q)).obj Y)
    (h : ∀ i : ℤ, (ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).homEquiv (X.X i) (Y.X i) (g.f i) = c.f i) :
    ((ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} q).mapHomologicalComplex (.up ℤ)).homEquiv
      ((mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj X) ((mc (ModuleCat.uliftFunctor.{u+1,u} S)).obj Y)
      ((tensorIso q X).hom ≫ (mc (ModuleCat.uliftFunctor.{u+1,u} S)).map g) =
      (mc (ModuleCat.uliftFunctor.{u+1,u} R)).map c := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  exact congrArg ULift.up (ConcreteCategory.congr_hom (h i) x.down)

/-- Compute the derived transpose of a termwise tensor comparison on the raised
complex. The two sides use the canonical localization isomorphisms. -/
theorem raised_transpose
    (g : (mc (ModuleCat.extendScalars.{u,u,u} q)).obj X ⟶ Y)
    (c : X ⟶ (mc (ModuleCat.restrictScalars.{u} q)).obj Y)
    (h : ∀ i : ℤ, (ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).homEquiv (X.X i) (Y.X i) (g.f i) = c.f i) :
    let P := ModuleCat.uliftFunctor.{u+1,u} R
    let T := ModuleCat.uliftFunctor.{u+1,u} S
    let F := totalDerivedExtensionScalars.{u,u,u+1} q
    F.adjunction.homEquiv (P.mapDerivedCategory.obj (Q.obj X)) (T.mapDerivedCategory.obj (Q.obj Y))
      (F.functor.map (P.mapDerivedCategoryFactors.hom.app X) ≫
       F.comparison.app ((mc P).obj X) ≫ Q.map (tensorIso q X).hom ≫
       T.mapDerivedCategoryFactors.inv.app ((mc (ModuleCat.extendScalars.{u,u,u} q)).obj X) ≫ T.mapDerivedCategory.map (Q.map g)) =
      P.mapDerivedCategory.map (Q.map c ≫ (U).mapDerivedCategoryFactors.inv.app Y) ≫
        (exchange q).hom.app (Q.obj Y) := by
  intro P T F
  have hg := T.mapDerivedCategoryFactors.inv.naturality g
  dsimp only [Functor.comp_map] at hg
  erw [← hg, ← Q.map_comp_assoc, Adjunction.homEquiv_naturality_left,
    ← Category.assoc (F.comparison.app _), Adjunction.homEquiv_naturality_right]
  have e := @derivedExtensionScalarsAdjunction_homEquiv_Q_map.{u,u,u+1}
    R S _ _ q _ _ F.functor F.comparison F.isLeftDerived ((mc P).obj X) ((mc T).obj Y)
    ((tensorIso q X).hom ≫ (mc T).map g)
  have w := P.mapDerivedCategoryFactors.hom.naturality c
  dsimp only [Functor.comp_map] at w
  erw [e, tensor_unit q X Y g c h, P.mapDerivedCategory.map_comp, Category.assoc,
    Category.assoc (P.mapDerivedCategory.map (Q.map c)), exchange_factor, reassoc_of% w]
  rfl

end Tensor
end Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre.Transpose
