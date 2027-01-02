module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Pullback

/-!
# Independence of the choice of resolution

Paper: Complete I.3.5.3.1, pp. 102–103. Lift each individual arrow strictly across the two chosen units. Naturality of the comparison then proves independence as well, by taking the identity as that arrow.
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


attribute [local instance] additive

namespace Marks
open Masullo.Complete.EInfinity.CechLimit
local notation "Ch" => CochainComplex (J ⥤ M) ℤ
local notation "X₀" => CategoryTheory.Functor.mapHomologicalComplex (A) Z
local notation "SmallTest" => (Sep) ⋙ totalFunctor R J ⋙ Q
local notation "LargeTest" => CategoryTheory.Functor.mapHomologicalComplex (A) Z ⋙ Q ⋙ coverDerivedLimit J R
local notation "Str" => (Sep) ⋙ totalFunctor R J ⋙ Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U)
local notation "Ord" => CategoryTheory.Functor.mapHomologicalComplex (L) Z

theorem compare_square {C E : Type*} [Category* C] [Category* E] (P Q : C ⥤ E)
    {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} {i : X ⟶ X'} {j : Y ⟶ Y'}
    (h : i ≫ g = f ≫ j) (k : IsIso (Q.map j))
    {a : P.obj X ⟶ Q.obj X} {b : P.obj Y ⟶ Q.obj Y}
    {d : P.obj X' ⟶ Q.obj X'} {e : P.obj Y' ⟶ Q.obj Y'}
    (hi : a ≫ Q.map i = P.map i ≫ d) (hj : b ≫ Q.map j = P.map j ≫ e)
    (hg : P.map g ≫ e = d ≫ Q.map g) : P.map f ≫ b = a ≫ Q.map f := by
  apply (cancel_mono (Q.map j)).mp
  rw [Category.assoc, hj, ← Category.assoc, ← P.map_comp, ← h, P.map_comp,
    Category.assoc, hg, ← Category.assoc, ← hi, Category.assoc,
    ← Q.map_comp, h, Q.map_comp, Category.assoc]

variable {K T : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ}

theorem Model.natural (m : Model K) (n : Model T) (f : K ⟶ T) :
    (Str).map f ≫ n.comparison.hom = m.comparison.hom ≫ (LargeTest).map f := by
  obtain ⟨g,hg⟩ := m.extend n f
  exact compare_square (Str) (LargeTest) hg (large_inv n.unit n.iso)
    m.comparison_unit n.comparison_unit (onResolved_natural m.resolved n.resolved g)

theorem Model.independent (m n : Model K) : m.comparison = n.comparison := by
  apply Iso.ext
  have h := m.natural n (𝟙 K)
  rw [(Str).map_id, (LargeTest).map_id, Category.id_comp, Category.comp_id] at h
  exact h.symm

end Marks

end Detection

end Masullo.Complete.EInfinity.Holim
