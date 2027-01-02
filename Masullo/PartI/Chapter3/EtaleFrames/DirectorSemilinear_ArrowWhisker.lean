module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ArrowEquality

/-!
# Restriction and postcomposition of comparisons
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

namespace Matches

variable {a b c d : K ⟶ X} {f : H(a) ⟶ H(b)} {g : H(c) ⟶ H(d)}

theorem pull (h : Matches f g) (p : Y ⟶ K) : Matches (preArrow p f) (preArrow p g) := by
  obtain ⟨rfl, rfl, w⟩ := h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at w
  exact of_eq (by rw [w])

theorem push (h : Matches f g) (p : X ⟶ Y) : Matches (postArrow p f) (postArrow p g) := by
  obtain ⟨rfl, rfl, w⟩ := h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at w
  exact of_eq (by rw [w])

theorem pre {r s : Y ⟶ X} (p : Y ⟶ K) (u : Edge pt(a) pt(b)) (v : Edge pt(r) pt(s))
    (h : ((MonoidalClosed.pre p).app X).app _ u.edge = v.edge) :
    Matches (preArrow p (homMk u)) (homMk v) := by
  let w := (u.map ((MonoidalClosed.pre p).app X)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm p a) (pre_app_app_ihomObj₀Equiv_symm p b)
  rw [preArrow_edge p u w rfl]
  exact of_edge w v h

theorem post {r s : K ⟶ Y} (p : X ⟶ Y) (u : Edge pt(a) pt(b)) (v : Edge pt(r) pt(s))
    (h : ((ihom K).map p).app _ u.edge = v.edge) :
    Matches (postArrow p (homMk u)) (homMk v) := by
  let w := (u.map ((ihom K).map p)).ofEq (post_vertex a p) (post_vertex b p)
  rw [postArrow_edge p u w rfl]
  exact of_edge w v h

theorem post_pre_edge {r s : Z ⟶ Y} (p : X ⟶ Y) (q : K ⟶ Z)
    (u : Edge pt(a) pt(b)) (v : Edge pt(r) pt(s))
    (h : ((ihom K).map p).app _ u.edge = ((MonoidalClosed.pre q).app Y).app _ v.edge) :
    Matches (postArrow p (homMk u)) (preArrow q (homMk v)) := by
  let w := (v.map ((MonoidalClosed.pre q).app Y)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm q r) (pre_app_app_ihomObj₀Equiv_symm q s)
  rw [preArrow_edge q v w rfl]
  exact post p u w h

theorem change_pre {p q : Y ⟶ K} (w : p = q) (f : H(a) ⟶ H(b)) :
    Matches (preArrow p f) (preArrow q f) := by
  subst q
  exact of_eq rfl

theorem change_post {p q : X ⟶ Y} (w : p = q) (f : H(a) ⟶ H(b)) :
    Matches (postArrow p f) (postArrow q f) := by
  subst q
  exact of_eq rfl

end Matches

end Masullo.Complete.EInfinity.AlgebraScalar
