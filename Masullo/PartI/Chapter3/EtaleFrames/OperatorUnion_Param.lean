module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Criterion

/-!
# Keeping a parameter category

The lifting and verticality criteria are preserved upon adjoining a parameter category.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (T : Type u) [SmallCategory T]

/-- Leave the parameters fixed and forget the choices in the second factor. -/
@[expose] def withParam : T × C ⥤ T × D := (𝟭 T).prod P

theorem reach_param (r : Reach P) : Reach (withParam P T) where
  start d := by
    obtain ⟨x,⟨u⟩⟩ := r.start d.2
    exact ⟨(d.1,x),⟨(𝟙 d.1,u)⟩⟩
  step x d u := by
    obtain ⟨y,f,e,h⟩ := r.step x.2 d.2 u.2
    have E : (withParam P T).obj (d.1,y) = d := Prod.ext rfl e
    refine ⟨(d.1,y),(u.1,f),E,CategoryTheory.Prod.hom_ext ?_ ?_⟩
    · change u.1 = u.1 ≫ (eqToHom E.symm).1
      rw [eqToHom_fst]
      exact (Category.comp_id _).symm
    · change P.map f = u.2 ≫ (eqToHom E.symm).2
      rw [eqToHom_snd]
      exact h

theorem vertical_param {x y : C} {a b : T} {f : x ⟶ y}
    (e : a = b) (h : OverId P f) :
    OverId (withParam P T) (CategoryTheory.Prod.mkHom (eqToHom e) f) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨Prod.ext e t,CategoryTheory.Prod.hom_ext ?_ ?_⟩
  · rw [eqToHom_fst]
    rfl
  · rw [eqToHom_snd]
    exact ht

end Masullo.Complete.EInfinity.OperatorDescent.Union
