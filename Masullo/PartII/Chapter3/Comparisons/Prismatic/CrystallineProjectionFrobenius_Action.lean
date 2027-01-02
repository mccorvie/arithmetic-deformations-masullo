module

public import Masullo.Foundations.PrismaticSite.BaseChange.Scalars
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.ScalarUnit
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons

/-!
# Comparing the two scalar comparisons on derived sections

The action in Basic uses the exact functor comparison on the homotopy category.
The restriction in BaseChange uses transfers on complexes. We compare them on
the derived unit, following the calculation for slices in SectionDiagram_Models.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite TauCeti
open Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section BaseUnits
open Stacks.Cohomology.BoundedBelowComplexes
open Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition (scalar_unit)
local notation:max "mz" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "rf" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlus F
local notation:max "mp" F:arg => CategoryTheory.Functor.mapCochainComplexPlus F
local notation:max "ru" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlusUnit F
local notation:max "un" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlusUnith F
local notation:max "loc" F:arg => Plus.quotientCompQhIso F
local notation:max "qh" K:arg => CategoryTheory.Functor.obj (HomotopyCategory.Plus.quotient _) K
local notation:max "hfac" F:arg => CategoryTheory.Functor.mapDerivedCategoryPlusFactorsh F
local notation:max "pdf" F:arg => CategoryTheory.Functor.mapDerivedCategoryPlus F
section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive]

private theorem factorPlus [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex.Plus A) :
    (loc B).inv.app ((mp F).obj K) ≫ (hfac F).inv.app (qh K) =
      (plusFactors F).inv.app K ≫ (pdf F).map ((loc A).inv.app K) := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  have h := Stacks.DerivedCategoryComparisons.mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom F K.obj
  have eh : (F.mapDerivedCategoryFactorsh.app
        ((HomotopyCategory.quotient _ _).obj K.obj) ≪≫
          (quotientCompQhIso B).app ((mz F).obj K.obj)) =
      F.mapDerivedCategory.mapIso ((quotientCompQhIso A).app K.obj) ≪≫ F.mapDerivedCategoryFactors.app K.obj :=
    Iso.ext h
  exact congrArg Iso.inv eh

private theorem unitPlus [EnoughInjectives A] (K : CochainComplex.Plus A) :
    (ru F).app K = (loc B).inv.app ((mp F).obj K) ≫ (un F).app (qh K) ≫
      (rf F).map ((loc A).hom.app K) := by
  have h : F.quotientCompMapHomotopyCategoryPlusIso.inv.app K = 𝟙 _ := rfl
  have aux : (ru F).app K = (loc B).inv.app ((mp F).obj K) ≫
      Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
      (un F).app (qh K) ≫ (rf F).map ((loc A).hom.app K) :=
    F.rightDerivedFunctorPlusUnit_app K
  rw [aux]
  erw [h, Plus.Qh.map_id, Category.id_comp]
end

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

private theorem factorPlusHom (K : CochainComplex.Plus A) :
    (loc A').hom.app ((mp α).obj K) ≫ (plusFactors α).inv.app K =
      (hfac α).inv.app (qh K) ≫ (pdf α).map ((loc A).hom.app K) := by
  apply (cancel_epi ((loc A').inv.app ((mp α).obj K))).mp
  erw [Iso.inv_hom_id_app_assoc, ← Category.assoc, factorPlus, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, (pdf α).map_id, Category.comp_id]

private theorem unit_exchange (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) (K : CochainComplex.Plus A) :
    (ru G).app ((mp α).obj K) ≫ (rf G).map ((plusFactors α).inv.app K) ≫
        (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Q.obj K) =
      Plus.Q.map (e.hom.mapCochainComplexPlus.app K) ≫
        (plusFactors β).inv.app ((mp F).obj K) ≫ (pdf β).map ((ru F).app K) := by
  let d := derivedBaseChangePlusIso α β F G e ha
  have hd := d.hom.naturality ((loc A).hom.app K)
  dsimp only [Functor.comp_map] at hd
  have he := (loc B').inv.naturality (e.hom.mapCochainComplexPlus.app K)
  dsimp only [Functor.comp_map] at he
  have h := scalar_unit α β F G e ha (qh K)
  erw [unitPlus G, unitPlus F, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    factorPlusHom, Functor.map_comp, Category.assoc ((rf G).map _), hd,
    ← Category.assoc _ (d.hom.app _), ← Category.assoc ((un G).app _), h]
  erw [← Category.assoc, ← Category.assoc, ← he, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((loc B').inv.app _), factorPlus β ((mp F).obj K),
    Category.assoc, (pdf β).map_comp ((loc B).inv.app _), (pdf β).map_comp ((un F).app _)]
end

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

private theorem post_exchange (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) :
    Functor.whiskerLeft Plus.Q (postDerived F β) ≫
      Functor.whiskerLeft Plus.Q (derivedBaseChangePlusIso α β F G e ha).inv ≫
      Functor.whiskerRight (plusFactors α).hom (rf G) =
    transfer (F ⋙ β) G α e.inv := by
  apply transfer_ext
  intro K
  let b := derivedBaseChangePlusIso α β F G e ha
  have h := unit_exchange α β F G e ha K
  have hc : e.inv.mapCochainComplexPlus.app K ≫ e.hom.mapCochainComplexPlus.app K = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (e.inv.mapHomologicalComplex (.up ℤ)).app K.obj ≫
      (e.hom.mapHomologicalComplex (.up ℤ)).app K.obj = 𝟙 _
    rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, e.inv_hom_id,
      NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
  rw [transfer_unit, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, ← Category.assoc, postDerived_unit,
    ← Category.assoc]
  apply (cancel_mono ((rf G).map ((plusFactors α).inv.app K))).mp
  apply (cancel_mono (b.hom.app (Plus.Q.obj K))).mp
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc _ ((plusFactors α).hom.app K), Iso.hom_inv_id_app,
    (rf G).map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id, h,
    ← Plus.Q.map_comp_assoc, hc, Plus.Q.map_id, Category.id_comp]
end
end BaseUnits

section Action
variable {D : Type*} [Category* D] [Abelian D] [EnoughInjectives D]
  {E : Type*} [Category* E] [Abelian E] [EnoughInjectives E]
  (G : D ⥤ E) [G.Additive]
  (L : D ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (U : E ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  {M : D}

private def singleBack (M : D) :
    Plus.Q.obj (inDegreeZero (L.obj M)) ⟶ L.mapDerivedCategoryPlus.obj (Plus.Q.obj (inDegreeZero M)) :=
  ObjectProperty.homMk (Q.map ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).inv.app M) ≫
    L.mapDerivedCategoryFactors.inv.app (inDegreeZero M).obj)

private theorem single_cancel :
    Plus.Q.map (singleMap L (M := M) (𝟙 _)) ≫ singleBack L M =
      (plusFactors L).inv.app (inDegreeZero M) := by
  apply ObjectProperty.hom_ext
  change Q.map ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M ≫
    (CochainComplex.singleFunctor D 0).map (𝟙 (L.obj M))) ≫
    Q.map ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).inv.app M) ≫
      L.mapDerivedCategoryFactors.inv.app (inDegreeZero M).obj = _
  erw [← Category.assoc, ← Q.map_comp, CategoryTheory.Functor.map_id, Category.comp_id,
    Iso.hom_inv_id_app, Q.map_id, Category.id_comp]
  rfl

private theorem single_action (v : M ⟶ L.obj M) :
    transferZero G G (𝟭 D) (𝟙 G) (M := M) v ≫
      G.rightDerivedFunctorPlus.map (singleBack L M) =
      G.rightDerivedFunctorPlus.map (singleTwist L v) := by
  have h : transfer G G (𝟭 D) (𝟙 G) = 𝟙 (Plus.Q ⋙ G.rightDerivedFunctorPlus) := by
    apply transfer_ext
    intro K
    rw [transfer_unit]
    change Plus.Q.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl
  unfold transferZero
  erw [h, NatTrans.id_app, Category.id_comp, ← Functor.map_comp]
  apply congrArg (G.rightDerivedFunctorPlus.map ·)
  apply ObjectProperty.hom_ext
  change Q.map ((HomologicalComplex.singleMapHomologicalComplex (𝟭 D) (.up ℤ) 0).hom.app M ≫
    (CochainComplex.singleFunctor D 0).map v) ≫
    Q.map ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).inv.app M) ≫
      L.mapDerivedCategoryFactors.inv.app (inDegreeZero M).obj = _
  erw [HomologicalComplex.singleMapHomologicalComplex_id_hom_app, Category.id_comp,
    ← Category.assoc, ← Q.map_comp]
  rfl

open Stacks.Cohomology.BoundedBelowComplexes in
private theorem transfer_action (e : L ⋙ G ≅ G ⋙ U)
    (ha : ∀ I : D, Injective I → G.rightAcyclic (L.obj I)) (v : M ⟶ L.obj M)
    [IsIso (transferZero (G ⋙ U) G L e.inv (M := M) (𝟙 _))] :
    transferZero G G (𝟭 D) (𝟙 G) (M := M) v ≫
      inv (transferZero (G ⋙ U) G L e.inv (M := M) (𝟙 _)) ≫
      (postDerived G U).app (Plus.Q.obj (inDegreeZero M)) =
    G.rightDerivedFunctorPlus.map (singleTwist L v) ≫
      (derivedBaseChangePlusIso L U G G e ha).hom.app (Plus.Q.obj (inDegreeZero M)) := by
  rw [← single_action, Category.assoc]
  apply congrArg (_ ≫ ·)
  apply (cancel_epi (transferZero (G ⋙ U) G L e.inv (M := M) (𝟙 _))).mp
  rw [IsIso.hom_inv_id_assoc]
  have h := NatTrans.congr_app (post_exchange L U G G e ha) (inDegreeZero M)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  rw [transferZero, ← h]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc _ (Plus.Q.map _), single_cancel,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app, Category.comp_id]

end Action

/-- The action of a semilinear map on derived sections is the transfer used
by scalar restriction, including the same identification of the target. -/
theorem twistedAction_transfer {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (R : Type u) [CommRing R] (σ : R →+* R) (M : Sheaf J (ModuleCat.{u} R))
    (v : M ⟶ (sheafCompose J (ModuleCat.restrictScalars.{u} σ)).obj M) :
    twistedAction J R σ M v = Plus.ι.map
      (transferZero (globalSections R J) (globalSections R J) (𝟭 _) (𝟙 _) (M := M) v ≫
        resSections J R R σ M) := by
  let : IsIso (transferZero _ _ (sheafCompose J (ModuleCat.restrictScalars.{u} σ))
      (restrictLimit J R R σ).symm.inv (M := M) (𝟙 _)) := instIsoResTransfer J R R σ M
  exact congrArg (Plus.ι.map ·) (transfer_action (globalSections R J)
    (sheafCompose J (ModuleCat.restrictScalars.{u} σ)) (ModuleCat.restrictScalars.{u} σ)
    (restrictLimit J R R σ).symm (twistAcyclic J R σ) v).symm

end Masullo.Foundations.PrismaticSite
