module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Insert

/-!
# Common maps with parameters

The common operation in the parameter category is the first of the given operations. Base equality supplies compatibility with the second one.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (T : Type u) [SmallCategory T]

variable (s : Addition P)

/-- Extension of a fibrewise pairing to a parameter category. -/
@[expose] def paramAddition : Addition (withParam P T) where
  pair := pairParam P T s
  lift {x y x' y'} e e' f g h := by
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    change f.1 = (eqToHom e).1 ≫ g.1 ≫ (eqToHom e'.symm).1 at a
    change P.map f.2 = (eqToHom e).2 ≫ P.map g.2 ≫ (eqToHom e'.symm).2 at b
    rw [eqToHom_fst,eqToHom_fst] at a
    rw [eqToHom_snd,eqToHom_snd] at b
    obtain ⟨u,l,r⟩ := s.lift (congrArg Prod.snd e) (congrArg Prod.snd e') f.2 g.2 b
    refine ⟨(f.1,u),CategoryTheory.Prod.hom_ext ?_ l,CategoryTheory.Prod.hom_ext ?_ r⟩
    · exact (Category.id_comp f.1).trans (Category.comp_id f.1).symm
    · change eqToHom (congrArg (@Prod.fst T D) e.symm) ≫ f.1 =
        g.1 ≫ eqToHom (congrArg (@Prod.fst T D) e'.symm)
      erw [a,← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp]
      rfl

end Masullo.Complete.EInfinity.OperatorDescent.Union
