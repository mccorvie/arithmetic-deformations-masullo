module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Generator.Presheaf
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive
import Masullo.PartI.Chapter2.Crystals.DerivedLimits_Imports

/-! Derived limits of diagrams of abelian groups and of nonnegative complexes of diagrams, used
to state the formula for the derived sections of a crystal (Complete Proposition I.2.2.1.1,
equation (I.2.2.1.1), p. 57). -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

variable {J : Type} [SmallCategory J]

/-- Diagrams of abelian groups on a small category have enough injectives. -/
theorem diagram_injectives_ab (J : Type) [SmallCategory J] :
    EnoughInjectives (J ⥤ AddCommGrpCat.{0}) := by
  let : AB5OfSize.{0,0} (J ⥤ AddCommGrpCat.{0}) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (J ⥤ AddCommGrpCat.{0}) := HasSeparator.of_equivalence
    ((opOpEquivalence J).congrLeft (E := AddCommGrpCat.{0}))
  let : IsGrothendieckAbelian.{0} (J ⥤ AddCommGrpCat.{0}) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{0}

attribute [local instance] diagram_injectives_ab

variable (K : J ⥤ CochainComplex AddCommGrpCat.{0} ℕ)

/-- A functor to nonnegative cochain complexes, as a cochain complex of diagrams. -/
@[expose] def diagramComplexAb : CochainComplex (J ⥤ AddCommGrpCat.{0}) ℕ where
  X n := K ⋙ HomologicalComplex.eval _ _ n
  d m n :=
    { app := fun t => (K.obj t).d m n
      naturality := fun _ _ i => (K.map i).comm m n }
  shape m n h := NatTrans.ext (funext fun t => (K.obj t).shape m n h)
  d_comp_d' m n k _ _ := NatTrans.ext (funext fun t => (K.obj t).d_comp_d m n k)

/-- A nonnegative complex of diagrams as a bounded-below derived object. -/
@[expose] def diagramPlusAb : Plus (J ⥤ AddCommGrpCat.{0}) :=
  Plus.Q.obj ⟨(diagramComplexAb K).extend ComplexShape.embeddingUpNat, 0,
    inferInstanceAs (CochainComplex.IsStrictlyGE
      ((diagramComplexAb K).extend ComplexShape.embeddingUpNat) 0)⟩

/-- Derived limit of a diagram of nonnegative complexes (the total derived functor of `lim`
applied to the complex of diagrams). -/
@[expose] def RlimComplex : DerivedCategory AddCommGrpCat.{0} :=
  Plus.ι.obj ((lim (J := J) (C := AddCommGrpCat.{0})).rightDerivedFunctorPlus.obj
    (diagramPlusAb K))

/-- Derived limit `R lim_J F` of a diagram of abelian groups placed in degree zero. -/
@[expose] def Rlim (F : J ⥤ AddCommGrpCat.{0}) : DerivedCategory AddCommGrpCat.{0} :=
  Plus.ι.obj ((lim (J := J) (C := AddCommGrpCat.{0})).rightDerivedFunctorPlus.obj
    ((Plus.singleFunctor _ 0).obj F))

theorem RlimComplex_def : RlimComplex K =
    Plus.ι.obj ((lim (J := J) (C := AddCommGrpCat.{0})).rightDerivedFunctorPlus.obj
      (diagramPlusAb K)) := rfl

theorem Rlim_def (F : J ⥤ AddCommGrpCat.{0}) : Rlim F =
    Plus.ι.obj ((lim (J := J) (C := AddCommGrpCat.{0})).rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor _ 0).obj F)) := rfl

end Masullo.Complete.Crystals
