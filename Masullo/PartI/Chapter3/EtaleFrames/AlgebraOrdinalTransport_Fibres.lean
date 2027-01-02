module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTransport_Faithful

/-!
# Detecting arrows inside the fibre of an operator

Paper: Complete I.3.5.5.1, pp. 107–108. The inclusion of the functor category over one arity is faithful on homotopy categories.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x

variable (K) (p : X ⟶ Y) (t : Y _⦋0⦌)
local notation "Fi" => (fiber p t : SSet)
local notation "ιf" => CategoryTheory.Functor.map (ihom K) (Subcomplex.ι (fiber p t))
local notation "pt" => Equiv.symm (ihomObj₀Equiv K Y) (SSet.const t)

lemma fibre_over : ιf ≫ (ihom K).map p = SSet.const pt := by
  rw [← CategoryTheory.Functor.map_comp, fiber.ι_comp, const_ihomObj₀Equiv_symm,
    comp_const, eq_curry_iff, ← Category.id_comp ((ihom K).map _), uncurry_natural_right,
    comp_const]

lemma fibre_faces : LiftsFaces ιf ((ihom K).map p) pt := by
  intro a ha
  have h : uncurry a ≫ p = SSet.const t := by
    rw [← uncurry_natural_right, ha, const_ihomObj₀Equiv_symm, uncurry_curry, comp_const]
  refine ⟨curry (fiber.lift _ _ _ h), ?_⟩
  rw [← curry_natural_right, fiber.lift_ι, curry_uncurry]

theorem fibre_faithful [((ihom K).obj X).Quasicategory] [((ihom K).obj Fi).Quasicategory] [((ihom K).obj Y).IsStrictSegal]
    {x y : ((ihom K).obj Fi) _⦋0⦌} (a b : hm x ⟶ hm y)
    (e : (mapHomotopyCategory ιf).map a = (mapHomotopyCategory ιf).map b) :
    a = b := by
  obtain ⟨g, rfl⟩ := homMk_surjective a
  obtain ⟨h, rfl⟩ := homMk_surjective b
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at e
  exact vertical_faithful _ _ _ (fibre_over K p t) (fibre_faces K p t) g h e

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
