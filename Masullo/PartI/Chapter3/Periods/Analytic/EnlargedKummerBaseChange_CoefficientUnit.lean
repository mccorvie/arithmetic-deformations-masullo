module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ComplexUnit

/-!
# The coefficient arrow and its value on resolutions

Paper: Complete I.3.5.3.1, p. 102. A map to a direct image determines an arrow into
the derived direct image. This arrow can be evaluated by any lift.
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

/-- A coefficient map into the direct image on objects in degree zero. -/
@[expose] def singlePush :
    (S₀ A).obj X ⟶ (tR U).obj ((S₀ C).obj Y) :=
  (σ₀ A).hom.app X ≫ Q.map ((s A).map ρ ≫ (sg U).inv.app Y) ≫
    complexUnit U ((s C).obj Y) ≫ (tR U).map ((σ₀ C).inv.app Y)

theorem singlePush_square {I : CochainComplex A ℤ} {J : CochainComplex C ℤ}
    (i : (s A).obj X ⟶ I) (j : (s C).obj Y ⟶ J) (a : I ⟶ (cmp U).obj J)
    (ha : i ≫ a = (s A).map ρ ≫ (sg U).inv.app Y ≫ (cmp U).map j) :
    singlePush U ρ ≫ (tR U).map ((σ₀ C).hom.app Y ≫ Q.map j) =
      ((σ₀ A).hom.app X ≫ Q.map i) ≫ Q.map a ≫ complexUnit U J := by
  unfold singlePush
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
  rw [← complexUnit_naturality, ← Category.assoc (Q.map i), ← Q.map_comp, ha]
  simp only [Functor.map_comp, Category.assoc]

theorem singlePush_inverse {I : CochainComplex A ℤ} {J : CochainComplex C ℤ}
    (i : (s A).obj X ⟶ I) [QuasiIso i] (j : (s C).obj Y ⟶ J) [QuasiIso j]
    (a : I ⟶ (cmp U).obj J)
    (ha : i ≫ a = (s A).map ρ ≫ (sg U).inv.app Y ≫ (cmp U).map j) :
    (asIso (Q.map i)).inv ≫ (σ₀ A).inv.app X ≫ singlePush U ρ =
      Q.map a ≫ complexUnit U J ≫ (tR U).map ((asIso (Q.map j)).inv ≫ (σ₀ C).inv.app Y) := by
  let r := (σ₀ A).app X ≪≫ asIso (Q.map i)
  let t := (σ₀ C).app Y ≪≫ asIso (Q.map j)
  have h : singlePush U ρ ≫ (tR U).map t.hom = r.hom ≫ Q.map a ≫ complexUnit U J :=
    singlePush_square U ρ i j a ha
  have e : r.inv ≫ singlePush U ρ = Q.map a ≫ complexUnit U J ≫ (tR U).map t.inv := by
    apply (cancel_epi r.hom).mp
    rw [r.hom_inv_id_assoc, ← Category.assoc (Q.map a), ← Category.assoc, ← h]
    simp only [Category.assoc, ← Functor.map_comp, t.hom_inv_id]
    rw [(tR U).map_id, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans e

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
