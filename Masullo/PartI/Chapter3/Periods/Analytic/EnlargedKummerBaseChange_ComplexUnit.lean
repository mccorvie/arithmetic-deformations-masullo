module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_DerivedChange
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedUnitComposite

/-!
# The right derived unit on cochain complexes

Paper: Complete I.3.5.3.1, p. 102. Use the same unit as on homotopy categories, including
the structure isomorphisms of both quotient functors.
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

/-- Evaluation of the unit of the right derived functor on complexes. -/
@[expose] def complexUnit (I : CochainComplex A ℤ) :
    Q.obj ((cmp Γ).obj I) ⟶ (tR Γ).obj (Q.obj I) :=
  StacksDraft.DerivedUnitSquare.unitQ Γ (η Γ) I

theorem complexUnit_naturality {I J : CochainComplex A ℤ} (a : I ⟶ J) :
    Q.map ((cmp Γ).map a) ≫ complexUnit Γ J = complexUnit Γ I ≫ (tR Γ).map (Q.map a) := by
  exact StacksDraft.DerivedUnitSquare.unitQ_naturality Γ (η Γ) a

theorem complexUnit_injective (I : CochainComplex A ℤ) [I.IsKInjective] :
    complexUnit Γ I = (injectiveComputation Γ I).hom := rfl

theorem complexUnit_composition (e : U ⋙ Γ ≅ Λ)
    (c : tR Λ ⟶ tR U ⋙ tR Γ)
    (hc : ∀ K, (η Λ).app K ≫ c.app (Qh.obj K) =
      Qh.map ((Functor.mapHomotopyCategoryCompIso e cc).inv.app K) ≫
        (η Γ).app ((U.mapHomotopyCategory cc).obj K) ≫ (tR Γ).map ((η U).app K))
    (J : CochainComplex C ℤ) :
    complexUnit Γ ((cmp U).obj J) ≫ (tR Γ).map (complexUnit U J) =
      Q.map ((nt e.hom).app J) ≫ complexUnit Λ J ≫ c.app (Q.obj J) :=
  StacksDraft.DerivedUnitSquare.unitQ_comp_map_unitQ e (η U) (η Γ) (η Λ) c hc J

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
