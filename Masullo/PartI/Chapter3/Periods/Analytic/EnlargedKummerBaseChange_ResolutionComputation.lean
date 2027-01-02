module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CoefficientUnit

/-!
# Computing pullback of sections with a lift

Paper: Complete I.3.5.3.1, p. 102. A comparison of derived functors with its unit
equation suffices to verify the requested change on any pair of resolutions.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex ComplexShape StacksDraft.TotalComplexQuasiIso
open Stacks.DerivedFunctor FixedCech

attribute [local instance] HasDerivedCategory.standard

variable {A B C : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C]
  [Abelian A] [Abelian B] [Abelian C]

local notation "cc" => ComplexShape.up ℤ

variable [IsGrothendieckAbelian.{1} A] [IsGrothendieckAbelian.{1} C]
  (U : C ⥤ A) [U.Additive] (Γ : A ⥤ B) (Λ : C ⥤ B) [Γ.Additive] [Λ.Additive]

local notation "cmp" H:max => CategoryTheory.Functor.mapHomologicalComplex H cc
local notation "sg" H:max => singleMapHomologicalComplex H cc 0
local notation "s" D:max => single D cc 0
local notation "nt" t:max => NatTrans.mapHomologicalComplex t cc
local notation "tR" H:max => totalRightDerived H
local notation "qu" D:max => HomotopyCategory.quotient D cc
local notation "quh" D:max => DerivedCategory.quotientCompQhIso D
local notation "fac" H:max => CategoryTheory.Functor.mapHomotopyCategoryFactors H cc
local notation "η" H:max => CategoryTheory.Functor.totalRightDerivedUnit (homotopyMap H) DerivedCategory.Qh
  (HomotopyCategory.quasiIso _ cc)

open DerivedCategory (Q Qh)
local notation "S₀" D:max => DerivedCategory.singleFunctor D 0
local notation "σ₀" D:max => DerivedCategory.singleFunctorIsoCompQ D 0

variable {X : A} {Y : C} (ρ : X ⟶ U.obj Y)

variable (e : U ⋙ Γ ≅ Λ)
  (c : tR Λ ≅ tR U ⋙ tR Γ)

theorem change_unit (hc : ∀K, (η Λ).app K ≫ c.hom.app (Qh.obj K) =
    Qh.map ((Functor.mapHomotopyCategoryCompIso e cc).inv.app K) ≫
      (η Γ).app ((U.mapHomotopyCategory cc).obj K) ≫ (tR Γ).map ((η U).app K))
    {I : CochainComplex A ℤ} {J : CochainComplex C ℤ} (a : I ⟶ (cmp U).obj J) :
    Q.map (rowChange U Γ Λ e.hom a) ≫ complexUnit Λ J =
      complexUnit Γ I ≫ (tR Γ).map (Q.map a ≫ complexUnit U J) ≫ c.inv.app (Q.obj J) := by
  have hu := complexUnit_composition U Γ Λ e c.hom hc J
  apply (cancel_mono (c.hom.app (Q.obj J))).mp
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id, rowChange, Q.map_comp, Category.assoc, ← hu, ← Category.assoc,
    complexUnit_naturality, Category.assoc, (tR Γ).map_comp (Q.map a) (complexUnit U J)]

theorem computes_from_unit (hc : ∀K, (η Λ).app K ≫ c.hom.app (Qh.obj K) =
    Qh.map ((Functor.mapHomotopyCategoryCompIso e cc).inv.app K) ≫
      (η Γ).app ((U.mapHomotopyCategory cc).obj K) ≫ (tR Γ).map ((η U).app K)) :
    ComputesSections U Γ Λ e.hom ρ ((tR Γ).map (singlePush U ρ) ≫ c.inv.app _) := by
  intro I hI kI J hJ kJ i hi j hj a ha
  have := CochainComplex.isKInjective_of_injective I 0
  have := CochainComplex.isKInjective_of_injective J 0
  let t := (asIso (Q.map j)).inv ≫ (σ₀ C).inv.app Y
  let r := (asIso (Q.map i)).inv ≫ (σ₀ A).inv.app X
  have h : r ≫ singlePush U ρ = Q.map a ≫ complexUnit U J ≫ (tR U).map t :=
    (Category.assoc _ _ _).trans (singlePush_inverse U ρ i j a ha)
  have hn : c.inv.app (Q.obj J) ≫ (tR Λ).map t =
      (tR Γ).map ((tR U).map t) ≫ c.inv.app _ := (c.inv.naturality t).symm
  change Q.map (rowChange U Γ Λ e.hom a) ≫ (complexUnit Λ J ≫ (tR Λ).map t) =
    (complexUnit Γ I ≫ (tR Γ).map r) ≫ (tR Γ).map (singlePush U ρ) ≫ c.inv.app _
  rw [← Category.assoc, change_unit U Γ Λ e c hc a, Category.assoc, Category.assoc,
    hn, Category.assoc, ← Category.assoc ((tR Γ).map r), ← Functor.map_comp, h]
  simp only [Category.assoc, Functor.map_comp]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
