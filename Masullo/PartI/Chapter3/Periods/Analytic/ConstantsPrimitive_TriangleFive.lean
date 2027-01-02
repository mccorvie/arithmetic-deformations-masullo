module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OuterSquares

/-!
# The middle comparison in a distinguished triangle

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The two horizontal cohomological functors give exact sequences.
Use the two outside maps and the corresponding maps after shifting.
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

theorem almostAt_triangle [(E).IsHomological] [G.IsHomological]
    (I : Set S) (hI : ∀ x ∈ I, ∃ y ∈ I, ∃ z ∈ I, x = y * z)
    (hT : T ∈ distTriang C) (hU : U ∈ distTriang D)
    (a : T ⟶ P.mapTriangle.obj U)
    (hl : almostAt f P F G I (a.hom₃⟦(-1 : ℤ)⟧' ≫ (P.commShiftIso (-1)).inv.app U.obj₃))
    (h₁ : almostAt f P F G I a.hom₁)
    (h₃ : almostAt f P F G I a.hom₃)
    (hr : almostAt f P F G I (a.hom₁⟦(1 : ℤ)⟧' ≫ (P.commShiftIso 1).inv.app U.obj₁)) :
    almostAt f P F G I a.hom₂ := by
  intro e
  let l := a.hom₃⟦(-1 : ℤ)⟧' ≫ (P.commShiftIso (-1)).inv.app U.obj₃
  let r := a.hom₁⟦(1 : ℤ)⟧' ≫ (P.commShiftIso 1).inv.app U.obj₁
  exact defect_five I hI
    ((E).map T.invRotate.mor₁) ((E).map T.mor₁) ((E).map T.mor₂) ((E).map T.mor₃)
    (G.map U.invRotate.mor₁) (G.map U.mor₁) (G.map U.mor₂) (G.map U.mor₃)
    (onModules f P F G e l) (onModules f P F G e a.hom₁)
    (onModules f P F G e a.hom₂) (onModules f P F G e a.hom₃) (onModules f P F G e r)
    ((shortComplexOfDistTriangle _ (inv_rot_of_distTriang _ hT)).map E).zero
    ((shortComplexOfDistTriangle _ (rot_of_distTriang _ hU)).map G).zero
    ((E).map_distinguished_exact _ hT)
    ((E).map_distinguished_exact _ (rot_of_distTriang _ hT))
    (G.map_distinguished_exact _ (inv_rot_of_distTriang _ hU))
    (G.map_distinguished_exact _ hU)
    (onModules_square f P F G e l a.hom₁ _ _ (left_outer P a))
    (onModules_square f P F G e a.hom₁ a.hom₂ _ _ a.comm₁)
    (onModules_square f P F G e a.hom₂ a.hom₃ _ _ a.comm₂)
    (onModules_square f P F G e a.hom₃ r _ _ (right_outer P a))
    (hl e) (h₁ e) (h₃ e) (hr e)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
