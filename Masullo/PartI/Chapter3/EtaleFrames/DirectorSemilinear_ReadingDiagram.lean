module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadingResolution

/-!
# Reading arrows of coherent diagrams by their actual morphisms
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
open SSet.modelCategoryQuillen

namespace Reads

variable {p q r : K ⟶ X}

/-- The natural transformation of homotopy functors induced by an
arrow of diagrams. -/
@[expose] def induced (m : H(p) ⟶ H(q)) :
    mapHomotopyCategory p ⟶ mapHomotopyCategory q :=
  eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm p).symm ≫
    (ihomHoFunctor K X).map m ≫ eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm q)

theorem induced_comp (m : H(p) ⟶ H(q)) (n : H(q) ⟶ H(r)) :
    induced (m ≫ n) = induced m ≫ induced n := by
  rw [induced, induced, induced, Functor.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem induced_id (p : K ⟶ X) : induced (𝟙 H(p)) = 𝟙 _ := by
  rw [induced, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem induced_value [X.Quasicategory] (m : H(p) ⟶ H(q)) (v : K _⦋0⦌) :
    Reads v m ((induced m).app (.mk v)) := by
  obtain ⟨e, rfl⟩ := homMk_surjective m
  unfold Reads
  rw [induced, NatTrans.comp_app, NatTrans.comp_app,
    ihomHoFunctor_map_homMk_app, eqToHom_app, eqToHom_app]
  simp only [Category.assoc, eqToHom_trans, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  apply Reads.edge e
  simp only [Edge.map_edge, Edge.mk_edge, evalAt_eq, NatTrans.comp_app_apply]
  exact congrArg (((ihom.ev K).app X).app _) (Prod.ext (const_app_one v e.edge) rfl)

variable {C : Type 1} [SmallCategory C] {a b c : nerve C ⟶ X}

/-- The same construction on ordinary parameter categories. -/
@[expose] def value (m : H(a) ⟶ H(b)) : read a ⟶ read b :=
  Functor.whiskerLeft (intoNerve C) (induced m)

theorem value_edge [X.Quasicategory] (e : Edge pt(a) pt(b)) :
    value (homMk e) = Strings.readMap e := by
  apply NatTrans.ext
  funext i
  exact Arrow.mk_injective _ _ ((induced_value (homMk e) (nerveEquiv.symm i)).symm.trans
    (Reads.readMap e i))

end Reads

end Masullo.Complete.EInfinity.AlgebraScalar
