module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Derived
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactCompositionQhComparison

/-!
# Derived left adjoints and composition of derived direct images

Paper: Complete, Theorem I.3.5.3.1, p. 102. Let three exact left adjoints form a triangle. The
comparison of the derived right adjoints is the mate of the comparison of the left adjoints on
derived categories. This follows on homotopy complexes from the units, without a resolution.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf ProperPullback
attribute [local instance] HasDerivedCategory.standard

local notation "R" F:max => totalRightDerived F
local notation "M" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "δ" e:max => derivedComposite _ _ _ e
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "κ" e:max => Iso.inv (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactorsh F
local notation "ad" a:max => exactLeftAdjunctionModel _ _ a

section Compose

variable {A₁ A₂ A₃ : Type 2} [Category.{1} A₁] [Category.{1} A₂] [Category.{1} A₃]
    [Abelian A₁] [Abelian A₂] [Abelian A₃] (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) (H : A₁ ⥤ A₃)
    [F.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Derive a transformation from the composite of two exact functors to a third one. -/
@[expose] def exactCompose (t : F ⋙ G ⟶ H) : D F ⋙ D G ⟶ D H :=
  (Functor.mapDerivedCategoryCompIso F G).hom ≫ derivedNatTrans (F ⋙ G) H t

/-- The derived transformation on the image of a complex. -/
theorem exactCompose_app_Q (t : F ⋙ G ⟶ H) (X : CochainComplex A₁ ℤ) :
    (exactCompose F G H t).app (Q.obj X) ≫ H.mapDerivedCategoryFactors.hom.app X =
      (D G).map (F.mapDerivedCategoryFactors.hom.app X) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj X) ≫
          Q.map ((NatTrans.mapHomologicalComplex t (.up ℤ)).app X) := by
  rw [exactCompose, NatTrans.comp_app, exactComp_eq,
    Stacks.DerivedFunctor.mapDerivedCategoryCompIso_hom_app_Q, derivedNatTrans_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
  exact congrArg _ (congrArg _ (Category.comp_id _))

/-- The derived transformation on the image of a homotopy complex. -/
theorem exactCompose_app_Qh (t : F ⋙ G ⟶ H) (X : HomotopyCategory A₁ (.up ℤ)) :
    (exactCompose F G H t).app (Qh.obj X) ≫ (φ H).hom.app X =
      (D G).map ((φ F).hom.app X) ≫ (φ G).hom.app ((M F).obj X) ≫
        Qh.map ((NatTrans.mapHomotopyCategory t (.up ℤ)).app X) := by
  rw [exactCompose, NatTrans.comp_app, exactComp_eq,
    Stacks.DerivedFunctor.mapDerivedCategoryCompIso_hom_app_Qh, derivedNatTrans_app_Qh]
  simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
  exact congrArg _ (congrArg _ (Category.comp_id _))

end Compose

section Adjunctions

variable {C B E : Type 2} [Category.{1} C] [Category.{1} B] [Category.{1} E]
    [Abelian C] [Abelian B] [Abelian E] [IsGrothendieckAbelian.{1} C]
    [IsGrothendieckAbelian.{1} B] [IsGrothendieckAbelian.{1} E]
    {Lu : C ⥤ B} {U : B ⥤ C} {Lv : B ⥤ E} {V : E ⥤ B} {Lw : C ⥤ E} {W : E ⥤ C}
    [Lu.Additive] [U.Additive] [Lv.Additive] [V.Additive] [Lw.Additive] [W.Additive]
    [PreservesFiniteLimits Lu] [PreservesFiniteColimits Lu]
    [PreservesFiniteLimits Lv] [PreservesFiniteColimits Lv]
    [PreservesFiniteLimits Lw] [PreservesFiniteColimits Lw]
    (au : Lu ⊣ U) (av : Lv ⊣ V) (aw : Lw ⊣ W) (e : V ⋙ U ≅ W) (t : Lu ⋙ Lv ⟶ Lw)

/-- The comparison of derived direct images is the mate of that of derived inverse images. -/
theorem unit_derivedComposite
    (h : ∀ X, aw.unit.app X ≫ e.inv.app (Lw.obj X) =
      au.unit.app X ≫ U.map (av.unit.app (Lu.obj X)) ≫ U.map (V.map (t.app X)))
    (X : DerivedCategory C) :
    (ad aw).unit.app X ≫ (δ e).app ((D Lw).obj X) =
      (ad au).unit.app X ≫ (R U).map ((ad av).unit.app ((D Lu).obj X)) ≫
        (R U).map ((R V).map ((exactCompose Lu Lv Lw t).app X)) := by
  let T₁ : 𝟭 (DerivedCategory C) ⟶ (D Lw ⋙ R V) ⋙ R U :=
    (ad aw).unit ≫ Functor.whiskerLeft (D Lw) (δ e)
  let T₂ : 𝟭 (DerivedCategory C) ⟶ (D Lw ⋙ R V) ⋙ R U := (ad au).unit ≫
    Functor.whiskerRight (Functor.whiskerLeft (D Lu) (ad av).unit) (R U) ≫
      Functor.whiskerRight (exactCompose Lu Lv Lw t) (R V ⋙ R U)
  change T₁.app X = T₂.app X
  obtain ⟨K, ⟨i⟩⟩ : ∃ K, Nonempty (Qh.obj K ≅ X) := ⟨_, ⟨Qh.objObjPreimageIso X⟩⟩
  suffices hK : T₁.app (Qh.obj K) = T₂.app (Qh.obj K) by
    rw [← cancel_epi ((𝟭 (DerivedCategory C)).map i.hom), T₁.naturality, T₂.naturality, hK]
  rw [← cancel_mono ((R U).map ((R V).map ((φ Lw).hom.app K)))]
  have hw := exactLeftAdjunctionModel_unit_app_Qh Lw W aw K
  have hu := exactLeftAdjunctionModel_unit_app_Qh Lu U au K
  have hv := exactLeftAdjunctionModel_unit_app_Qh Lv V av ((M Lu).obj K)
  have ht := exactCompose_app_Qh Lu Lv Lw t K
  have hc := composite_unit V U W e ((M Lw).obj K)
  change ((ad aw).unit.app (Qh.obj K) ≫ (δ e).app ((D Lw).obj (Qh.obj K))) ≫
      (R U).map ((R V).map ((φ Lw).hom.app K)) =
    ((ad au).unit.app (Qh.obj K) ≫ (R U).map ((ad av).unit.app ((D Lu).obj (Qh.obj K))) ≫
      (R U).map ((R V).map ((exactCompose Lu Lv Lw t).app (Qh.obj K)))) ≫
        (R U).map ((R V).map ((φ Lw).hom.app K))
  have hM : (aw.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app K ≫ (κ e).app ((M Lw).obj K) =
      (au.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app K ≫
        (M U).map ((av.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app ((M Lu).obj K)) ≫
          (M U).map ((M V).map ((NatTrans.mapHomotopyCategory t (.up ℤ)).app K)) := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    have hs : (aw.mapHomologicalComplexAdjunction (.up ℤ)).unit.app K ≫
        (Functor.mapHomologicalComplexCompIso e (.up ℤ)).inv.app
          ((Lw.mapHomologicalComplex (.up ℤ)).obj K) =
        (au.mapHomologicalComplexAdjunction (.up ℤ)).unit.app K ≫
          (U.mapHomologicalComplex (.up ℤ)).map
            ((av.mapHomologicalComplexAdjunction (.up ℤ)).unit.app
              ((Lu.mapHomologicalComplex (.up ℤ)).obj K)) ≫
          (U.mapHomologicalComplex (.up ℤ)).map ((V.mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex t (.up ℤ)).app K)) := by
      apply HomologicalComplex.Hom.ext
      funext i
      exact h (K.X i)
    exact congrArg (HomotopyCategory.quotient C (.up ℤ)).map hs
  have nδ : (δ e).app ((D Lw).obj (Qh.obj K)) ≫ (R U).map ((R V).map ((φ Lw).hom.app K)) =
      (R W).map ((φ Lw).hom.app K) ≫ (δ e).app (Qh.obj ((M Lw).obj K)) :=
    ((δ e).naturality ((φ Lw).hom.app K)).symm
  have nv : (ad av).unit.app ((D Lu).obj (Qh.obj K)) ≫ (R V).map ((D Lv).map ((φ Lu).hom.app K)) =
      (φ Lu).hom.app K ≫ (ad av).unit.app (Qh.obj ((M Lu).obj K)) :=
    ((ad av).unit.naturality ((φ Lu).hom.app K)).symm
  have n₁ : (η V).app ((M Lv).obj ((M Lu).obj K)) ≫
      (R V).map (Qh.map ((NatTrans.mapHomotopyCategory t (.up ℤ)).app K)) =
      Qh.map ((M V).map ((NatTrans.mapHomotopyCategory t (.up ℤ)).app K)) ≫
        (η V).app ((M Lw).obj K) :=
    ((η V).naturality ((NatTrans.mapHomotopyCategory t (.up ℤ)).app K)).symm
  have n₂ (Y Y' : HomotopyCategory B (.up ℤ)) (y : Y ⟶ Y') : (η U).app Y ≫ (R U).map (Qh.map y) =
      Qh.map ((M U).map y) ≫ (η U).app Y' := ((η U).naturality y).symm
  calc _ = Qh.map ((aw.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app K ≫
          (κ e).app ((M Lw).obj K)) ≫ (η U).app ((M V).obj ((M Lw).obj K)) ≫
            (R U).map ((η V).app ((M Lw).obj K)) := by
        rw [Category.assoc, nδ, reassoc_of% hw, hc, Qh.map_comp, Category.assoc]
    _ = _ := by
        rw [Category.assoc, Category.assoc, ← (R U).map_comp ((R V).map _), ← (R V).map_comp, ht,
          (R V).map_comp, (R V).map_comp, ← (R U).map_comp, reassoc_of% nv, reassoc_of% hv, n₁,
          (R U).map_comp, (R U).map_comp, (R U).map_comp, reassoc_of% hu, reassoc_of% n₂,
          reassoc_of% n₂, hM]
        simp only [Functor.map_comp, Category.assoc]

/-- Transpose a map through a composite of derived direct images in two steps. -/
theorem homEquiv_derivedComposite
    (h : ∀ X, aw.unit.app X ≫ e.inv.app (Lw.obj X) =
      au.unit.app X ≫ U.map (av.unit.app (Lu.obj X)) ≫ U.map (V.map (t.app X)))
    {X : DerivedCategory C} {Y : DerivedCategory B} {Z : DerivedCategory E}
    (a : (D Lu).obj X ⟶ Y) (b : (D Lv).obj Y ⟶ Z) (c : (D Lw).obj X ⟶ Z)
    (hc : (exactCompose Lu Lv Lw t).app X ≫ c = (D Lv).map a ≫ b) :
    (ad aw).homEquiv _ _ c ≫ (δ e).app Z =
      (ad au).homEquiv _ _ a ≫ (R U).map ((ad av).homEquiv _ _ b) := by
  have hu := unit_derivedComposite au av aw e t h X
  have n₁ := (δ e).naturality c
  have n₂ := (ad av).unit.naturality a
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, Functor.id_map] at n₁ n₂
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Category.assoc, n₁, reassoc_of% hu, ← Functor.map_comp (R U), ← Functor.map_comp (R V), hc,
    Category.assoc, ← (R U).map_comp, (R V).map_comp, ← reassoc_of% n₂]
  simp only [Functor.map_comp]

end Adjunctions

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
