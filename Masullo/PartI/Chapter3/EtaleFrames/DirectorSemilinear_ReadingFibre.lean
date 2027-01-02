module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadingChange
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTransport_Faithful

/-!
# Detection after including a fibre over a strict Segal base
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher Holim.OrdinalResolution
open scoped Simplicial CategoryTheory.Prod

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk (pt(f))
variable {K X Y Z : SSet.{1}}

namespace Reads

open SSet.modelCategoryQuillen

theorem reflect {B D : Type*} [Category* B] [Category* D] (F : B ⥤ D) [F.Faithful]
    {a b c d : B} {f : a ⟶ b} {g : c ⟶ d} (p : a = c) (q : b = d)
    (h : Arrow.mk (F.map f) = Arrow.mk (F.map g)) :
    Arrow.mk f = Arrow.mk g := by
  subst c d
  exact congrArg Arrow.mk (F.map_injective (Arrow.mk_injective _ _ h))

theorem unpost [X.Quasicategory] (i : X ⟶ Y) [(mapHomotopyCategory i).Faithful]
    {a b : K ⟶ X} {v : K _⦋0⦌} {f : H(a) ⟶ H(b)}
    {x y : X.HomotopyCategory} {g : x ⟶ y}
    (hx : HomotopyCategory.mk (a.app _ v) = x) (hy : HomotopyCategory.mk (b.app _ v) = y)
    (h : Reads v (postArrow i f) ((mapHomotopyCategory i).map g)) :
    Reads v f g := by
  have w : Reads v f ((mapHomotopyCategory (evalAt v X)).map f) := rfl
  have u := post i w
  refine reflect (mapHomotopyCategory i) ?_ ?_ (u.symm.trans h)
  · exact (congrArg HomotopyCategory.mk (evalAt_app_ihomObj₀Equiv_symm v a)).trans hx
  · exact (congrArg HomotopyCategory.mk (evalAt_app_ihomObj₀Equiv_symm v b)).trans hy

theorem inclusion_faithful [X.Quasicategory] [Y.IsStrictSegal] (p : X ⟶ Y) (y : Y _⦋0⦌)
    [(fiber p y : SSet).Quasicategory] :
    (mapHomotopyCategory (fiber p y).ι).Faithful where
  map_injective := by
    intro a b f g e
    obtain ⟨x, rfl⟩ := (SSet.HomotopyCategory.objEquiv (X := (fiber p y : SSet))).symm.surjective a
    obtain ⟨z, rfl⟩ := (SSet.HomotopyCategory.objEquiv (X := (fiber p y : SSet))).symm.surjective b
    obtain ⟨f, rfl⟩ := homMk_surjective f
    obtain ⟨g, rfl⟩ := homMk_surjective g
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at e
    exact vertical_faithful _ p y (fiber.ι_comp p y)
      (fun a ha => ⟨fiber.lift a p y ha, fiber.lift_ι a p y ha⟩) f g e

end Reads

end Masullo.Complete.EInfinity.AlgebraScalar
