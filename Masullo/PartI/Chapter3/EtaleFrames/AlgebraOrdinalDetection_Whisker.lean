module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Move

/-!
# Coherent precomposition

Paper: Complete I.3.5.5.1, pp. 107–108. Move a comparison along a homotopy of index maps.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)


variable {f g : K ⟶ X}


@[expose] def whiskerMap (Y : SSet.{1}) (t : SSet.Homotopy f g) :
    (ihom X).obj Y ⊗ Δ[1] ⟶ (ihom K).obj Y :=
  curry (lift ((K ◁ snd _ _) ≫ t.h) (snd _ _ ≫ fst _ _) ≫ (ihom.ev X).app Y)

theorem whisker_ends (t : SSet.Homotopy f g) (i : Fin 2)
    (a : K ⟶ X) (ha : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ t.h = a) :
    lift (𝟙 ((ihom X).obj Y)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ whiskerMap Y t =
      (pre a).app Y := by
  apply uncurry_injective
  unfold whiskerMap
  rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((pre a).app Y),
    uncurry_pre_app, uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  have h : (K ◁ lift (𝟙 ((ihom X).obj Y)) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫ K ◁ snd _ _ =
      fst K ((ihom X).obj Y) ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    ext : 1 <;> simp
  ext : 1
  · rw [Category.assoc, lift_fst, ← Category.assoc, h, Category.assoc, ha]
    simp
  · simp

@[expose] def whiskerHomotopy (Y : SSet.{1}) (t : SSet.Homotopy f g) :
    SSet.Homotopy ((pre f).app Y) ((pre g).app Y) :=
  SSet.Homotopy.mk' (whiskerMap Y t) (whisker_ends t 0 f t.h₀) (whisker_ends t 1 g t.h₁)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
