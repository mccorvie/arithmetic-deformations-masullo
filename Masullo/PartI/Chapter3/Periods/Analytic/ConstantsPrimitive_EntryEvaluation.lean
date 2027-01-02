module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_LocalConstants
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafHom

/-!
# Evaluating the adjoint on constants

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A morphism from a constant module sheaf is evaluated by restriction
of the adjoint from the chosen terminal object.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {A : Type 1} [CommRing A]

local notation "M" => (ModuleCat A : Type 2)


variable [HasSheafify J (ModuleCat.{1} A)]
local notation "K" => constantSheaf J M


theorem constSection_comp {T : C} (t : IsTerminal T) {X : M} {F : Sheaf J M}
    (a : (K).obj X ⟶ F) (V : C) :
    constSection J X V ≫ a.hom.app (op V) =
      (constantSheafAdj J M t).homEquiv _ _ a ≫ F.obj.map (t.from V).op := by
  let u := toSheafify J ((Functor.const Cᵒᵖ).obj X)
  have h := u.naturality (t.from V).op
  erw [Functor.const_obj_map, Category.id_comp] at h
  erw [Stacks.ConstantSheaf.constantSheafAdj_homEquiv_apply, Category.assoc,
    ← a.hom.naturality, ← Category.assoc, ← h]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
