module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Comparison

/-!
# Moving the comparison along a shift

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the comparison in the original degree transported through the
shift isomorphisms of the cohomological functors.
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

variable (M : C ⥤ C) (N : D ⥤ D) (F' : C ⥤ ModuleCat.{1} R)
    (G' : D ⥤ ModuleCat.{1} S)

/-- Transport the two cohomological functors and the comparison into
the preceding degree. -/
def shiftedComparison (p : P ⋙ M ≅ N ⋙ P) (u : M ⋙ F ≅ F') (v : N ⋙ G ≅ G')
    (e : P ⋙ F ≅ G ⋙ W) : P ⋙ F' ≅ G' ⋙ W :=
  Functor.isoWhiskerLeft P u.symm ≪≫
    Functor.isoWhiskerRight p F ≪≫ Functor.isoWhiskerLeft N e ≪≫
      Functor.isoWhiskerRight v (W)

/-- The shifted map and the original map are related by the given two
changes of degree. -/
theorem almostAt_shift (p : P ⋙ M ≅ N ⋙ P) (u : M ⋙ F ≅ F') (v : N ⋙ G ≅ G')
    (I : Set S) (a : X ⟶ P.obj Y) (h : almostAt f P F' G' I a) :
    almostAt f P F G I (M.map a ≫ p.hom.app Y) := by
  intro e x hx
  let d := shiftedComparison f P F G M N F' G' p u v e
  refine (h d x hx).of_square ((L).mapIso (u.symm.app X)) (v.symm.app Y) ?_
  symm
  change (L).map (u.inv.app X) ≫ _ = _ ≫ v.inv.app Y
  unfold onModules
  apply (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv_naturality_right_square
  have w : d.hom.app Y = u.inv.app (P.obj Y) ≫ F.map (p.hom.app Y) ≫
      e.hom.app (N.obj Y) ≫ (W).map (v.hom.app Y) := rfl
  have hu : F'.map a ≫ u.inv.app _ = u.inv.app X ≫ F.map (M.map a) := u.inv.naturality a
  rw [F.map_comp, w]
  simp only [Category.assoc, ← (W).map_comp, v.hom_inv_id_app, reassoc_of% hu]
  erw [(W).map_id, Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
