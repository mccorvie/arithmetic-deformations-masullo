module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_RestrictionLift
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Five

/-!
# Comparison of cohomological functors

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Separate out the role played by each natural comparison isomorphism.
Any two choices differ by an automorphism over the larger ring when
the target functor is linear.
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

variable {X X' : C} {Y Y' : D}

/-- Extend coefficients on the source of a morphism into P. -/
@[expose] def onModules (e : P ⋙ F ≅ G ⋙ W) (a : X ⟶ P.obj Y) :
    (L).obj (F.obj X) ⟶ G.obj Y :=
  ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).symm
    (F.map a ≫ e.hom.app Y)

theorem onModules_square (e : P ⋙ F ≅ G ⋙ W) (a : X ⟶ P.obj Y) (b : X' ⟶ P.obj Y')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : u ≫ b = a ≫ P.map v) :
    (F ⋙ L).map u ≫ onModules f P F G e b = onModules f P F G e a ≫ G.map v := by
  rw [Functor.comp_map]
  unfold onModules
  apply (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv_naturality_right_square
  rw [← F.map_comp_assoc, w, F.map_comp, Category.assoc, Category.assoc]
  exact congrArg (F.map a ≫ ·) (e.hom.naturality v)

/-- Defect annihilation for every comparison isomorphism, so that
one can change cohomological degree without fixing a normalization. -/
@[expose] def almostAt (I : Set S) (a : X ⟶ P.obj Y) : Prop :=
  ∀ e : P ⋙ F ≅ G ⋙ W, ∀ x ∈ I, killsDefect x (onModules f P F G e a)

theorem almostAt_of_comparison [Preadditive D] [Linear S D] [G.Additive] [G.Linear S]
    (I : Set S) (a : X ⟶ P.obj Y) (d : P ⋙ F ≅ G ⋙ W)
    (h : ∀ x ∈ I, killsDefect x (onModules f P F G d a)) :
    almostAt f P F G I a := by
  intro e x hx
  let z : G ⋙ W ≅ G ⋙ W := d.symm ≪≫ e
  have hz (r : S) : (W).map (r • 𝟙 (G.obj Y)) ≫ z.hom.app Y =
      z.hom.app Y ≫ (W).map (r • 𝟙 (G.obj Y)) := by
    have ht := z.hom.naturality (r • 𝟙 Y)
    rw [Functor.comp_map, G.map_smul, G.map_id] at ht
    exact ht
  obtain ⟨t,ht⟩ := lift_restricted f (z.app Y) hz
  refine (h x hx).of_square (Iso.refl _) t ?_
  rw [Iso.refl_hom, Category.id_comp]
  unfold onModules
  rw [← Adjunction.homEquiv_naturality_right_symm, ht]
  congr 1
  change (F.map a ≫ d.hom.app Y) ≫ d.inv.app Y ≫ e.hom.app Y = _
  rw [Category.assoc, d.hom_inv_id_app_assoc]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
