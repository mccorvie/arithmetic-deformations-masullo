module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Stages
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_ProductsMap
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Flatness in the product resolution
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

section

variable {ι : Type u} [Finite ι]

/-- Finite products of flat modules are flat, with categorical products. -/
theorem flat_product (M : ι → ModuleCat.{u} R) (h : ∀ i, Module.Flat R (M i)) :
    Module.Flat R (∏ᶜ M : ModuleCat.{u} R) := by
  classical
  let := Fintype.ofFinite ι
  have : Module.Flat R (∀ i, M i) :=
    Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := R)
      (M := fun i ↦ ↥(M i))).symm
  exact Module.Flat.of_linearEquiv (ModuleCat.piIsoPi M).toLinearEquiv

/-- Flatness of a sum indexed by a finite set of bidegrees. -/
theorem flat_sum {I : Type} [Finite I] (N : I → ModuleCat.{u} R)
    (h : ∀ i, Module.Flat R (N i)) : Module.Flat R (∐ N : ModuleCat.{u} R) := by
  classical
  let := Fintype.ofFinite I
  have : Module.Flat R (∀ i, N i) :=
    Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := R)
      (M := fun i ↦ ↥(N i))).symm
  exact Module.Flat.of_linearEquiv ((biproductIso N).symm ≪≫ ModuleCat.piIsoPi N).toLinearEquiv

end

variable [Finite J]

/-- Coinduction takes flat families to diagrams of flat modules. -/
theorem gather_flat (M : J → ModuleCat.{u} R) (h : ∀ i, Module.Flat R (M i)) (i : J) :
    Module.Flat R ((gather M).obj i) :=
  flat_product (fun j : Set.Ici i ↦ M j.val) (fun j ↦ h j.val)

theorem flat_iso {M N : ModuleCat.{u} R} (e : M ≅ N) (h : Module.Flat R N) :
    Module.Flat R M := Module.Flat.of_linearEquiv e.toLinearEquiv

/-- The limit of a coinduced flat family is flat. -/
theorem limit_flat (M : J → ModuleCat.{u} R) (h : ∀ i, Module.Flat R (M i)) :
    Module.Flat R (limit (gather M) : ModuleCat.{u} R) := by
  exact flat_iso (limit.isoLimitCone (show LimitCone (gather M) from ⟨_, productLimit M⟩))
    (flat_product M h)

/-- The quotient at each vertex is a retract of a finite product. -/
theorem next_flat (X : J ⥤ ModuleCat.{u} R) (h : ∀ i, Module.Flat R (X.obj i)) (i : J) :
    Module.Flat R (((next J R).obj X).obj i) := by
  let s := step_split X i
  let p := ((quotient J R).app X).app i
  have : Module.Flat R (((cofree J R).obj X).obj i) := gather_flat X.obj h i
  exact Module.Flat.of_retract (M := ↥(((cofree J R).obj X).obj i)) s.s.hom p.hom
    (congrArg ModuleCat.Hom.hom s.s_g)

theorem stage_flat (X : J ⥤ ModuleCat.{u} R) (h : ∀ i, Module.Flat R (X.obj i)) (n : ℕ) :
    ∀ i, Module.Flat R (((stage J R n).obj X).obj i) := by
  induction n with
  | zero => exact h
  | succ n ih => exact next_flat ((stage J R n).obj X) ih

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
