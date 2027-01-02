module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateSingleHomology
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Sign
import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Shift
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactCompositionQhComparison

/-!
# The counit on an injective model

Complete II.3.8.1.2, p. 207. Compute the transpose on a complex of
injectives before evaluation. This also keeps track of the shift in the
overlap comparison.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.PrismaticSite HodgeTateChart TateTwist

attribute [local instance] HasDerivedCategory.standard

local notation "c" => ComplexShape.up ℤ
local notation "mc" T:arg => Functor.mapHomologicalComplex T (ComplexShape.up ℤ)
local notation "qd" C:arg => HomotopyCategory.quotient C (ComplexShape.up ℤ)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {L : C ⥤ D} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  {U : D ⥤ C} [U.Additive] [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U)

variable (I : CochainComplex D ℤ) [I.IsKInjective]

private theorem homotopy_counit (K : HomotopyCategory D c) :
    L.mapDerivedCategory.map (U.rightDerivedFunctorUnith.app K) ≫
      (derivedReflection a).counit.app (Qh.obj K) =
      L.mapDerivedCategoryFactorsh.hom.app _ ≫
        Qh.map ((a.mapHomotopyCategory c).counit.app K) :=
  (a.mapHomotopyCategory c).derivedε_fac_app (HomotopyCategory.quasiIso D c)
    L.mapDerivedCategoryFactorsh.hom U.rightDerivedFunctorUnith K

/-- The isomorphism defined using the actual localization unit on a
K-injective model. -/
@[expose] def unitModel (T : D ⥤ C) [T.Additive] :
    T.rightDerivedFunctor.obj (Q.obj I) ≅ Q.obj ((mc T).obj I) :=
  have : CochainComplex.IsKInjective ((qd D).obj I).as := ‹_›
  T.rightDerivedFunctor.mapIso ((quotientCompQhIso D).app I).symm ≪≫
    (asIso (T.rightDerivedFunctorUnith.app ((qd D).obj I))).symm ≪≫
    Qh.mapIso ((T.mapHomotopyCategoryFactors c).app I) ≪≫ (quotientCompQhIso C).app _

private theorem comparison_inv :
    (unitModel I U).inv =
      (quotientCompQhIso C).inv.app ((mc U).obj I) ≫
      U.rightDerivedFunctorUnith.app ((qd D).obj I) ≫
      U.rightDerivedFunctor.map ((quotientCompQhIso D).hom.app I) := by
  have h : Qh.map ((U.mapHomotopyCategoryFactors c).inv.app I) =
      𝟙 (Qh.obj ((qd C).obj ((mc U).obj I))) := Qh.map_id _
  simp only [unitModel, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv,
    Iso.app_hom, asIso_hom, h, Category.assoc]
  erw [Category.id_comp]

theorem model_counit :
    L.mapDerivedCategory.map (unitModel I U).inv ≫
        (derivedReflection a).counit.app (Q.obj I) =
      L.mapDerivedCategoryFactors.hom.app ((mc U).obj I) ≫
        Q.map ((a.mapHomologicalComplex c).counit.app I) := by
  have e := (derivedReflection a).counit.naturality ((quotientCompQhIso D).hom.app I)
  have h := homotopy_counit a ((qd D).obj I)
  have t := (quotientCompQhIso D).hom.naturality ((a.mapHomologicalComplex c).counit.app I)
  have g := Stacks.DerivedFunctor.mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso L
    ((mc U).obj I)
  dsimp only [Functor.comp_map, Functor.id_map] at e t
  rw [Adjunction.mapHomotopyCategory_counit_app] at h
  erw [comparison_inv, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, e, reassoc_of% h, t, reassoc_of% g,
    ← L.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

section Shift

private theorem factor_shift (V : CochainComplex C ℤ) :
    ShiftedHom.map ((Q.commShiftIso (-1 : ℤ)).hom.app V) L.mapDerivedCategory ≫
        (L.mapDerivedCategoryFactors.hom.app V)⟦(-1 : ℤ)⟧' =
      L.mapDerivedCategoryFactors.hom.app (V⟦(-1 : ℤ)⟧) ≫
        ShiftedHom.map (((mc L).commShiftIso (-1)).hom.app V) Q := by
  have h := ShiftedHom.map_naturality (M := ℤ) (a := -1) (X := V⟦(-1 : ℤ)⟧) (Y := V)
    (𝟙 _) L.mapDerivedCategoryFactors.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at h
  simpa only [ShiftedHom.map, CategoryTheory.Functor.map_id, Category.id_comp] using h

variable {F : D} (m : (singleFunctor D 0).obj F ≅ Q.obj I)

local notation "r" => Functor.rightDerivedFunctor U
local notation "l" => Functor.mapDerivedCategory L
local notation "Z" => Functor.obj (mc U) I
local notation "d" => SingleFunctors.shiftIso (singleFunctors D) (-1) 1 0 (neg_add_cancel 1)
local notation "s" => (-1 : ℤ)

/-- The isomorphism on the chosen model, including the degree-one shift. -/
@[expose] def shiftedModel (T : D ⥤ C) [T.Additive] :
    T.rightDerivedFunctor.obj ((singleFunctor D 1).obj F) ≅
      Q.obj (((mc T).obj I)⟦(-1 : ℤ)⟧) :=
  shiftModel T.rightDerivedFunctor (T.rightDerivedFunctor.mapIso m ≪≫ unitModel I T)

private theorem shift_model_eq :
    (shiftedModel I m U).hom ≫ (Q.commShiftIso s).hom.app Z ≫
        (unitModel I U).inv⟦s⟧' =
      ShiftedHom.map ((d).inv.app F ≫ m.hom⟦s⟧') r := by
  simp only [shiftedModel, shiftModel, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_inv, ShiftedHom.map, Functor.map_comp, Category.assoc]
  erw [Iso.inv_hom_id_app_assoc, ← (shiftFunctor _ s).map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id,
    (Functor.commShiftIso _ s).hom.naturality m.hom]
  rfl

private theorem shift_transpose {A : DerivedCategory C} {V W : DerivedCategory D}
    (f : A ⟶ (r).obj V) (g : V ⟶ W⟦s⟧) :
    (l).map f ≫ (derivedReflection a).counit.app V ≫ g =
      ShiftedHom.map (f ≫ ShiftedHom.map g r) l ≫
        ((derivedReflection a).counit.app W)⟦s⟧' := by
  have := derivedReflection_shift a
  have h := ShiftedHom.map_naturality (M := ℤ) (a := s) g (derivedReflection a).counit
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.id_map, ShiftedHom.comp_map] at h
  rw [← h]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

private theorem shift_counit :
    ShiftedHom.map ((Q.commShiftIso s).hom.app Z ≫ (unitModel I U).inv⟦s⟧') l ≫
        ((derivedReflection a).counit.app (Q.obj I))⟦s⟧' =
      L.mapDerivedCategoryFactors.hom.app ((Z)⟦s⟧) ≫
        ShiftedHom.map (((mc L).commShiftIso s).hom.app Z ≫
          ((a.mapHomologicalComplex c).counit.app I)⟦s⟧') Q := by
  have h := factor_shift (L := L) Z
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc] at h ⊢
  erw [((l).commShiftIso s).hom.naturality_assoc (unitModel I U).inv,
    ← (shiftFunctor _ s).map_comp, model_counit a I,
    (shiftFunctor _ s).map_comp (L.mapDerivedCategoryFactors.hom.app Z),
    reassoc_of% h, (Q.commShiftIso s).hom.naturality]
  rfl

/-- The adjoint of the shifted comparison is the shift of the termwise
counit. -/
theorem shifted_counit :
    (l).map (shiftedModel I m U).inv ≫
      (derivedReflection a).counit.app ((singleFunctor D 1).obj F) ≫
        (d).inv.app F ≫ m.hom⟦s⟧' =
      L.mapDerivedCategoryFactors.hom.app ((Z)⟦s⟧) ≫
        ShiftedHom.map (((mc L).commShiftIso s).hom.app Z ≫
          ((a.mapHomologicalComplex c).counit.app I)⟦s⟧') Q := by
  erw [shift_transpose a, ← shift_model_eq, Iso.inv_hom_id_assoc]
  exact shift_counit a I

end Shift
end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
