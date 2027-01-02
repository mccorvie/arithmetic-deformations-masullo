module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadingFunctor

/-!
# Underlying arrows under a pair of given presentations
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

variable {C : Type 1} [SmallCategory C] {a b : nerve C ⟶ X} {s t : nerve C ⟶ Y}

/-- Read a specified presentation of the underlying diagram. -/
@[expose] def bridge (p : X ⟶ Y) (a : nerve C ⟶ X) (e : H(s) ≅ H(a ≫ p)) :
    read s ≅ read a ⋙ mapHomotopyCategory p :=
  valueIso e ≪≫ eqToIso (read_post a p)

variable [X.Quasicategory] [Y.Quasicategory]

theorem bridge_square (p : X ⟶ Y) (e : Edge pt(a) pt(b))
    (i : H(s) ≅ H(a ≫ p)) (j : H(t) ≅ H(b ≫ p)) (f : H(s) ⟶ H(t))
    (h : i.hom ≫ postArrow p (homMk e) = f ≫ j.hom) :
    (bridge p a i).hom ≫ Functor.whiskerRight (Strings.readMap e) (mapHomotopyCategory p) =
      value f ≫ (bridge p b j).hom := by
  have hr := congrArg value h
  rw [value_comp, value_comp, value_post, value_edge] at hr
  simp only [bridge, Iso.trans_hom, valueIso, eqToIso.hom, Category.assoc]
  rw [← Category.assoc (value f), ← hr]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Reads

end Masullo.Complete.EInfinity.AlgebraScalar
