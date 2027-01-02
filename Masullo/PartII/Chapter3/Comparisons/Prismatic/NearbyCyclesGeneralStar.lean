module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTransfer
public import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Presheaves on a diagram with its augmentation object
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Star

open CategoryTheory Category Limits WithInitial

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

local notation "ι" => WithInitial.incl (C := C)

/-- The map from the value at the new initial object to compatible families. -/
@[expose] def cone (F : WithInitial C ⥤ D) : Cone ((ι) ⋙ F) where
  pt := F.obj WithInitial.star
  π :=
    { app := fun i => F.map (homTo i)
      naturality := fun i j f => (id_comp _).trans ((congrArg F.map
        (starInitial.hom_ext (homTo j) (homTo i ≫ (ι).map f))).trans (F.map_comp _ _)) }

variable {F G : WithInitial C ⥤ D}

private def extend (h : IsLimit (cone F)) (g : (ι) ⋙ G ⟶ (ι) ⋙ F) : G ⟶ F where
  app
    | .star => h.lift ((Cone.postcompose g).obj (cone G))
    | .of i => g.app i
  naturality := by
    rintro (i | _) (j | _) f
    · exact g.naturality (WithInitial.down f)
    · exact (f : PEmpty).elim
    · change PUnit at f
      cases f
      exact (h.fac ((Cone.postcompose g).obj (cone G)) j).symm
    · change PUnit at f
      cases f
      change G.map (𝟙 _) ≫ _ = _ ≫ F.map (𝟙 _)
      rw [G.map_id, F.map_id, id_comp, comp_id]

/-- Injectivity on the nonaugmented diagram suffices when the value
at the augmentation object is the limit. -/
theorem injective [Abelian D] (h : IsLimit (cone F)) (hi : Injective ((ι) ⋙ F)) :
    Injective F where
  factors {U V} g i _ := by
    let R := (Functor.whiskeringLeft C (WithInitial C) D).obj (ι)
    have (x : C) : Mono ((R.map i).app x) := inferInstanceAs (Mono (i.app (incl.obj x)))
    have : Mono (R.map i) := NatTrans.mono_of_mono_app _
    have : Injective (R.obj F) := hi
    obtain ⟨k, hk⟩ := Injective.factors (R.map g) (R.map i)
    refine ⟨extend h k, NatTrans.ext (funext fun j => ?_)⟩
    cases j with
    | of j => exact NatTrans.congr_app hk j
    | star =>
      refine h.hom_ext fun j => ?_
      change (i.app WithInitial.star ≫ h.lift ((Cone.postcompose k).obj (cone V))) ≫ (cone F).π.app j =
        g.app WithInitial.star ≫ F.map (homTo j)
      erw [assoc, h.fac, ← g.naturality]
      have hj : i.app (incl.obj j) ≫ k.app j = g.app (incl.obj j) := NatTrans.congr_app hk j
      exact (assoc _ _ _).symm.trans ((congrArg (· ≫ k.app j) (i.naturality _).symm).trans
        ((assoc _ _ _).trans (congrArg (_ ≫ ·) hj)))

/-- Augment a cosimplicial diagram in C at the adjoined initial object. -/
@[expose] def augment (S : SimplexCategory ⥤ C) :
    (Functor.const _).obj WithInitial.star ⟶ S ⋙ (ι) where
  app i := homTo (S.obj i)
  naturality _ _ _ := starInitial.hom_ext _ _

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

/-- Restrict a descent calculation to the diagram with its initial object. -/
theorem restrict (S : SimplexCategory ⥤ C) (T : WithInitial C ⥤ D)
    (s : (Functor.const _).obj (T.obj WithInitial.star) ⟶ S ⋙ (ι) ⋙ T)
    (hs : ∀ i, T.map (homTo (S.obj i)) = s.app i) (K : CochainComplex (D ⥤ B) ℤ)
    (h : Total.recovers s K) :
    Total.recovers (augment S)
      ((((Functor.whiskeringLeft _ _ B).obj T).mapHomologicalComplex (.up ℤ)).obj K) := by
  let t : (Functor.const _).obj (T.obj WithInitial.star) ⟶ S ⋙ (ι) ⋙ T :=
    { app := fun i => T.map (homTo (S.obj i))
      naturality := fun _ _ _ => (id_comp _).trans ((congrArg T.map
        (starInitial.hom_ext _ _)).trans (T.map_comp _ _)) }
  have e : t = s := NatTrans.ext (funext hs)
  subst s
  exact h

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Star
