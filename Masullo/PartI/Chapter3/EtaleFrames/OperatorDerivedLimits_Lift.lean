module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Criterion
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Simultaneous

/-!
# Lifting a morphism to resolved complexes

Paper: Complete I.3.5.3.1, pp. 102–103. The simultaneous resolution
preserves the square between both chosen replacements.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

namespace Detection

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "L" => (lim : (J ⥤ M) ⥤ M)
local notation "F" => (lim : (J ⥤ N) ⥤ N)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "A" => CategoryTheory.Functor.obj (Functor.whiskeringRight J M N) U

local notation "Sep" => (complexOfFunctorsToFunctorToComplex :
  CochainComplex (J ⥤ M) ℤ ⥤ (J ⥤ CochainComplex M ℤ))

theorem square {K T : CochainComplex (J ⥤ M) ℤ} (φ : K ⟶ T)
    (hK : K.IsStrictlyGE 0) (hT : T.IsStrictlyGE 0) :
    ∃ (X Y : CochainComplex (J ⥤ M) ℤ) (i : K ⟶ X) (j : T ⟶ Y) (ψ : X ⟶ Y),
      Resolved X ∧ Resolved Y ∧ QuasiIso i ∧ QuasiIso j ∧ φ ≫ j = i ≫ ψ := by
  have h : ∀ i, ((ComposableArrows.mk₁ φ).obj i).IsStrictlyGE 0 := by
    intro i
    fin_cases i
    · exact hK
    · exact hT
  obtain ⟨Y, u, hu, hy⟩ := replace (ComposableArrows.mk₁ φ) h
  let v : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  exact ⟨Y.obj 0, Y.obj 1, u.app 0, u.app 1, Y.map v, hy 0, hy 1, hu 0, hu 1,
    u.naturality v⟩

end Detection

end Masullo.Complete.EInfinity.Holim
