module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Lift

/-!
# Transport of the two invertibility tests

Paper: Complete I.3.5.3.1, pp. 102–103. Both tests invert quasi-isomorphisms of
complexes of diagrams, so we may use any common resolution.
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

local notation "SmallTest" => (Sep) ⋙ totalFunctor R J ⋙ Q
local notation "LargeTest" => CategoryTheory.Functor.mapHomologicalComplex (A) Z ⋙ Q ⋙ coverDerivedLimit J R

variable {K T : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ} (φ : K ⟶ T)

theorem small_inv (h : QuasiIso φ) : IsIso ((SmallTest).map φ) := by
  apply (isIso_Q_map_iff_quasiIso _ _).mpr
  apply (CechLimit.strict_iff (R := CommRingCat.of R) ((Sep).map φ)).mpr
  exact System.quasiIso_limMap _ ((HomologicalComplex.quasiIso_iff_evaluation φ).mp h)

theorem large_inv (h : QuasiIso φ) : IsIso ((LargeTest).map φ) := by
  have : QuasiIso (((A).mapHomologicalComplex Z).map φ) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro i
    let E := ((CategoryTheory.evaluation J M).obj i).mapHomologicalComplex Z
    have hi : QuasiIso (E.map φ) := (HomologicalComplex.quasiIso_iff_evaluation φ).mp h i
    exact inferInstanceAs (QuasiIso (((U).mapHomologicalComplex Z).map (E.map φ)))
  have := (isIso_Q_map_iff_quasiIso _ _).mpr this
  exact inferInstanceAs (IsIso ((coverDerivedLimit J R).map
    (Q.map (((A).mapHomologicalComplex Z).map φ))))

theorem move_test {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {X Y X' Y' : C} {u : X ⟶ Y} {v : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (e : u ≫ b = a ≫ v) (ha : IsIso (P.map a)) (hb : IsIso (P.map b)) :
    IsIso (P.map u) ↔ IsIso (P.map v) := by
  rw [← isIso_comp_right_iff _ (P.map b), ← P.map_comp, e, P.map_comp, isIso_comp_left_iff]

end Detection

end Masullo.Complete.EInfinity.Holim
