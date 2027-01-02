module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadingDiagram

/-!
# Changing the parameters and the target of an ordinary diagram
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


open OperatorDescent OperatorSingleton
open Masullo.ADII.Affine.DerivedPilot (intoNerve)
open AlgebraRoof.Family SSet.modelCategoryQuillen
namespace Reads

variable {C D : Type 1} [SmallCategory C] [SmallCategory D] {a b c : nerve C ⟶ X}

theorem value_id (a : nerve C ⟶ X) : value (𝟙 H(a)) = 𝟙 _ := by
  rw [value, induced_id]
  rfl

theorem value_comp (m : H(a) ⟶ H(b)) (n : H(b) ⟶ H(c)) :
    value (m ≫ n) = value m ≫ value n := by
  rw [value, value, value, induced_comp]
  rfl

/-- A coherent equivalence of diagrams induces a natural isomorphism of
the ordinary diagrams. -/
@[expose] def valueIso (e : H(a) ≅ H(b)) : read a ≅ read b where
  hom := value e.hom
  inv := value e.inv
  hom_inv_id := by rw [← value_comp, e.hom_inv_id, value_id]
  inv_hom_id := by rw [← value_comp, e.inv_hom_id, value_id]

variable [X.Quasicategory]

theorem value_app (m : H(a) ⟶ H(b)) (i : C) :
    Reads (nerveEquiv.symm i) m ((value m).app i) :=
  induced_value m _

theorem value_eq {m : H(a) ⟶ H(b)} (n : read a ⟶ read b)
    (h : ∀ i : C, Reads (nerveEquiv.symm i) m (n.app i)) : value m = n := by
  apply NatTrans.ext
  funext i
  exact Arrow.mk_injective _ _ ((value_app m i).symm.trans (h i))

theorem value_pre (P : D ⥤ C) (m : H(a) ⟶ H(b)) :
    value (preArrow (nerveMap P) m) =
      eqToHom (read_pre P a) ≫ Functor.whiskerLeft P (value m) ≫ eqToHom (read_pre P b).symm := by
  apply value_eq
  intro i
  unfold Reads
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  exact pre P i (value_app m _)

theorem value_post [Y.Quasicategory] (p : X ⟶ Y) (m : H(a) ⟶ H(b)) :
    value (postArrow p m) =
      eqToHom (read_post a p) ≫ Functor.whiskerRight (value m) (mapHomotopyCategory p) ≫
        eqToHom (read_post b p).symm := by
  apply value_eq
  intro i
  unfold Reads
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  exact post p (value_app m i)

end Reads

end Masullo.Complete.EInfinity.AlgebraScalar
