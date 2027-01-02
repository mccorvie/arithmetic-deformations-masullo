module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Strings

/-!
# Quotients of the bar on all charts

Paper: Complete I.3.2.1.4, p. 85. At every finite precision the bar of
the affine reductions is the reduction of the bar. This argument uses a
principal ideal, so that simultaneous division can be done on all strings.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily.Completed

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.EInfinity.PrincipalTower

local notation "Alg" => (CommAlgCat Habiro : Type 1)
local notation "Nerve" => SimplexCategory ⥤ Alg
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

variable {J : Type} [SmallCategory J]

local notation "strings(" a ")" => (Fin (SimplexCategory.len a + 1) ⥤ J)
local notation "last(" a "," s ")" => (Functor.obj s (Fin.last (SimplexCategory.len a)))

/-- The functor of all strict power quotients. -/
@[expose] def powers : (Nerve) ⥤ ℕᵒᵖ ⥤ Nerve where
  obj := tower H
  map := changeTower H
  map_id X := by
    refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun a => ?_))
    exact change_id H n.unop (X.obj a)
  map_comp f g := by
    refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun a => ?_))
    exact (change_comp H (le_refl n.unop) le_rfl (f.app a) (g.app a)).symm

variable (F : J ⥤ Nerve)

/-- The system on the chart diagram. -/
@[expose] def family : ℕᵒᵖ ⥤ J ⥤ Nerve := (F ⋙ powers).flip

/-- All reductions are applied to the same chart diagram. -/
@[expose] def familyCone : Cone (family F) where
  pt := F
  π :=
    { app := fun n =>
        { app := fun j => (reductions H (F.obj j)).π.app n
          naturality := fun _ _ g => (reductions_natural H (F.map g) n).symm }
      naturality := fun _ _ u =>
        (Category.id_comp _).trans (NatTrans.ext (funext fun j =>
          ((reductions H (F.obj j)).w u).symm)) }

local notation "G" n:max => Functor.obj (family F) n
local notation "π" n:max => NatTrans.app (Cone.π (familyCone F)) n
local notation "P" n:max => barMap (π n)

private theorem projection (n : ℕᵒᵖ) (a : SimplexCategory)
    (x : (bar F).obj a) (s : strings(a)) :
    (barCoordinate (G n) a s).hom (((P n).app a).hom x) =
      (project H n.unop ((F.obj last(a,s)).obj a)).hom ((barCoordinate F a s).hom x) :=
  coordinate_map (π n) a x s

theorem projection_surjective (n : ℕᵒᵖ) (a : SimplexCategory) :
    Function.Surjective ((P n).app a).hom := by
  intro x
  choose y hy using fun s : strings(a) =>
    project_surj H n.unop ((F.obj last(a,s)).obj a) ((barCoordinate (G n) a s).hom x)
  obtain ⟨z, hz⟩ := (barCoordinate_bijective F a).surjective y
  refine ⟨z, (barCoordinate_bijective (G n) a).injective ?_⟩
  funext s
  exact (projection F n a z s).trans
    ((congrArg (project H n.unop ((F.obj last(a,s)).obj a)).hom (congrFun hz s)).trans (hy s))

theorem projection_zero (n : ℕᵒᵖ) (a : SimplexCategory) (x : (bar F).obj a) :
    ((P n).app a).hom x = 0 ↔ ∃ y : (bar F).obj a, H ^ n.unop • y = x := by
  have h (s : strings(a)) : (barCoordinate (G n) a s).hom (((P n).app a).hom x) = 0 ↔
      ∃ y : (F.obj last(a,s)).obj a, H ^ n.unop • y = (barCoordinate F a s).hom x :=
    (congrArg (· = 0) (projection F n a x s)) ▸ project_zero H n.unop _ _
  constructor
  · intro hx
    choose y hy using fun s => (h s).mp (by rw [hx, map_zero])
    obtain ⟨z, hz⟩ := (barCoordinate_bijective F a).surjective y
    refine ⟨z, (barCoordinate_bijective F a).injective ?_⟩
    funext s
    exact (map_smul (barCoordinate F a s).hom _ z).trans
      ((congrArg (H ^ n.unop • ·) (congrFun hz s)).trans (hy s))
  · rintro ⟨z, hz⟩
    apply (barCoordinate_bijective (G n) a).injective
    funext s
    exact ((h s).mpr ⟨(barCoordinate F a s).hom z,
      (map_smul _ _ _).symm.trans (congrArg (barCoordinate F a s).hom hz)⟩).trans (map_zero _).symm

end Masullo.Complete.EInfinity.HabiroFamily.Completed
