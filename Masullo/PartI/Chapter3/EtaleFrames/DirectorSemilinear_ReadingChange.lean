module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Reading
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Cylinder

/-!
# Evaluation commutes with the change of indexing category and target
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

open OperatorDescent SSet.modelCategoryQuillen

variable [X.Quasicategory]

variable {a b : K ⟶ X} {f : H(a) ⟶ H(b)} {v : K _⦋0⦌}
variable {x y : X.HomotopyCategory} {g : x ⟶ y}

theorem pull (p : Y ⟶ K) (w : Y _⦋0⦌) (u : Reads (p.app _ w) f g) :
    Reads w (preArrow p f) g := by
  obtain ⟨e, rfl⟩ := homMk_surjective f
  let t := (e.map ((MonoidalClosed.pre p).app X)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm p a) (pre_app_app_ihomObj₀Equiv_symm p b)
  rw [preArrow_edge p e t rfl]
  apply Eq.trans _ u
  apply edge t (e.map (evalAt (p.app _ w) X))
  exact congrArg (fun q : (ihom K).obj X ⟶ X => q.app _ e.edge) (Rigid.pre_eval p w)

theorem pre {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {i j : nerve D ⟶ X} {s : H(i) ⟶ H(j)} (F : C ⥤ D) (w : C)
    (u : Reads (nerveEquiv.symm (F.obj w)) s g) :
    Reads (nerveEquiv.symm w) (preArrow (nerveMap F) s) g := by
  apply pull
  rw [nerveMap_app_nerveEquiv_symm]
  exact u

private theorem map_arrow {B D : Type*} [Category* B] [Category* D] (F : B ⥤ D)
    {i j k l : B} {p : i ⟶ j} {q : k ⟶ l} (w : Arrow.mk p = Arrow.mk q) :
    Arrow.mk (F.map p) = Arrow.mk (F.map q) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp w
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

theorem post (p : X ⟶ Y) (u : Reads v f g) :
    Reads v (postArrow p f) ((mapHomotopyCategory p).map g) := by
  obtain ⟨e, rfl⟩ := homMk_surjective f
  let t := (e.map ((ihom K).map p)).ofEq (post_vertex a p) (post_vertex b p)
  rw [postArrow_edge p e t rfl]
  apply Eq.trans _ (map_arrow (mapHomotopyCategory p) u)
  apply edge t ((e.map (evalAt v X)).map p)
  exact congrArg (fun q : (ihom K).obj X ⟶ Y => q.app _ e.edge) (Rigid.post_eval p v)

open AlgebraRoof.Family

theorem transformation {C D : Type 1} [SmallCategory C] [SmallCategory D]
    (p : nerve D ⟶ X) {F G : C ⥤ D} (α : F ⟶ G) (j : C) :
    Reads (nerveEquiv.symm j) (homMk (mapTransformation p α))
      (homMk ((nerve.edgeMk (α.app j)).map p)) :=
  edge _ _ (mapTransformation_at p α j)

end Reads

end Masullo.Complete.EInfinity.AlgebraScalar
