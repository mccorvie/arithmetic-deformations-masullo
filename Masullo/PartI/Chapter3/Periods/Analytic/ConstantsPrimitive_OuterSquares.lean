module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ComparisonShift

/-!
# The outer squares in a triangle comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Rotate the morphism of triangles in each direction. This keeps
the sign in the inverse rotation and the shift comparison of P.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits

variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
    {C D : Type*} [Category* C] [Category* D]
    (P : D ⥤ C) (F : C ⥤ ModuleCat.{1} R) (G : D ⥤ ModuleCat.{1} S)

local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat S : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "L" => (ModuleCat.extendScalars f : (ModuleCat R : Type 2) ⥤ (ModuleCat S : Type 2))

open Pretriangulated

variable [HasShift C ℤ] [HasShift D ℤ]
    [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [P.Additive] [P.CommShift ℤ]
    {T : Triangle C} {U : Triangle D}

local notation "E" => (F ⋙ L)

theorem left_outer (a : T ⟶ P.mapTriangle.obj U) :
    T.invRotate.mor₁ ≫ a.hom₁ =
      (a.hom₃⟦(-1 : ℤ)⟧' ≫ (P.commShiftIso (-1)).inv.app U.obj₃) ≫
        P.map U.invRotate.mor₁ := by
  have h := ((invRotate C).map a ≫ P.mapTriangleInvRotateIso.hom.app U).comm₁
  change T.invRotate.mor₁ ≫ (a.hom₁ ≫ 𝟙 _) = _ at h
  rw [Category.comp_id] at h
  exact h

theorem right_outer (a : T ⟶ P.mapTriangle.obj U) :
    T.mor₃ ≫ a.hom₁⟦(1 : ℤ)⟧' ≫ (P.commShiftIso 1).inv.app U.obj₁ =
      a.hom₃ ≫ P.map U.mor₃ := by
  have h := ((rotate C).map a ≫ P.mapTriangleRotateIso.hom.app U).comm₂
  change _ = (a.hom₃ ≫ 𝟙 _) ≫ P.map U.mor₃ at h
  rw [Category.comp_id] at h
  exact h

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
