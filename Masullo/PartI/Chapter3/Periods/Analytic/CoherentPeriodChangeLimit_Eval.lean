module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Derived evaluation of diagrams

A complex of diagrams gives a diagram of complexes. After localization this
gives a functor from the derived category of diagrams to diagrams in the
derived category. Its value at an index is derived evaluation, and the
arrows of the diagram are the derived evaluation transformations.

Coefficient changes of diagrams are compared with coefficient changes of
the values through this functor. This records all the arrows at once.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.CoherentChange

open CategoryTheory Limits DerivedCategory

section Eval

variable (I : Type*) [Category* I] (C : Type*) [Category* C] [Abelian C]
  [HasDerivedCategory C] [HasDerivedCategory (I ⥤ C)]

local notation "cofc" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
  (T := I) (V := C) (c := ComplexShape.up ℤ)

private theorem eval_inverts :
    (HomologicalComplex.quasiIso (I ⥤ C) (ComplexShape.up ℤ)).IsInvertedBy
      (cofc ⋙ (Functor.whiskeringRight I _ _).obj Q) := by
  intro K L s hs
  have h := (HomologicalComplex.quasiIso_iff_evaluation s).mp hs
  have hi (i : I) : IsIso (((cofc ⋙ (Functor.whiskeringRight I _ _).obj Q).map s).app i) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (h i)
  exact NatIso.isIso_of_isIso_app _

/-- Derived evaluation of a coherent diagram at all indices simultaneously. -/
def derivedEval : DerivedCategory (I ⥤ C) ⥤ (I ⥤ DerivedCategory C) :=
  Localization.lift _ (eval_inverts I C) Q

/-- On a complex of diagrams derived evaluation is localization of the values. -/
def derivedEvalQ : Q ⋙ derivedEval I C ≅ cofc ⋙ (Functor.whiskeringRight I _ _).obj Q :=
  Localization.fac _ (eval_inverts I C) Q

variable {I}

/-- The component at an index is the derived evaluation functor. -/
def derivedEvalApp (i : I) :
    derivedEval I C ⋙ (evaluation I (DerivedCategory C)).obj i ≅ ((evaluation I C).obj i).mapDerivedCategory :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (I ⥤ C) (ComplexShape.up ℤ))
    (Q ⋙ derivedEval I C ⋙ (evaluation I (DerivedCategory C)).obj i)
    (Q ⋙ ((evaluation I C).obj i).mapDerivedCategory) _ _
    (Functor.isoWhiskerRight (derivedEvalQ I C) ((evaluation I (DerivedCategory C)).obj i) ≪≫
      ((evaluation I C).obj i).mapDerivedCategoryFactors.symm)

theorem derivedEvalApp_hom_app_Q (i : I) (X : CochainComplex (I ⥤ C) ℤ) :
    (derivedEvalApp C i).hom.app (Q.obj X) =
      ((derivedEvalQ I C).hom.app X).app i ≫ ((evaluation I C).obj i).mapDerivedCategoryFactors.inv.app X := by
  simp only [derivedEvalApp, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  rfl

/-- The arrows of derived evaluation are the derived evaluation transformations. -/
theorem derivedEvalApp_natural {i j : I} (v : i ⟶ j) :
    Functor.whiskerLeft (derivedEval I C) ((evaluation I (DerivedCategory C)).map v) ≫
        (derivedEvalApp C j).hom =
      (derivedEvalApp C i).hom ≫ NatTrans.mapDerivedCategory ((evaluation I C).map v) := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso (I ⥤ C) (ComplexShape.up ℤ))
    (fun X => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, evaluation_map_app,
    derivedEvalApp_hom_app_Q, NatTrans.mapDerivedCategory_app_Q_obj]
  erw [reassoc_of% (((derivedEvalQ I C).hom.app X).naturality v)]
  erw [Category.assoc (((derivedEvalQ I C).hom.app X).app i), Iso.inv_hom_id_app_assoc]
  rfl

end Eval

section Exact

variable {I : Type*} [Category* I] {C : Type*} [Category* C] [Abelian C]
  [HasDerivedCategory C] [HasDerivedCategory (I ⥤ C)]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] [HasDerivedCategory (I ⥤ D)]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local notation "cofc" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
  (T := I) (c := ComplexShape.up ℤ)

/-- Valuewise application preserves finite limits. -/
instance valuewise_preservesFiniteLimits :
    PreservesFiniteLimits ((Functor.whiskeringRight I C D).obj G) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- Valuewise application preserves finite colimits. -/
instance valuewise_preservesFiniteColimits :
    PreservesFiniteColimits ((Functor.whiskeringRight I C D).obj G) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- Valuewise application of an exact functor. -/
def valuewise : DerivedCategory (I ⥤ C) ⥤ DerivedCategory (I ⥤ D) :=
  ((Functor.whiskeringRight I C D).obj G).mapDerivedCategory

/-- Valuewise application of an exact functor is computed on the values. -/
def valuewiseEval :
    valuewise G ⋙ derivedEval I D ≅
      derivedEval I C ⋙ (Functor.whiskeringRight I _ _).obj G.mapDerivedCategory :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (I ⥤ C) (ComplexShape.up ℤ))
    (Q ⋙ valuewise G ⋙ derivedEval I D)
    (Q ⋙ derivedEval I C ⋙ (Functor.whiskeringRight I _ _).obj G.mapDerivedCategory) _ _
    (Functor.isoWhiskerRight ((Functor.whiskeringRight I C D).obj G).mapDerivedCategoryFactors
        (derivedEval I D) ≪≫
      Functor.isoWhiskerLeft (((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex _)
        (derivedEvalQ I D) ≪≫
      (Functor.isoWhiskerLeft cofc
        ((Functor.whiskeringRight I _ _).mapIso G.mapDerivedCategoryFactors.symm) : _) ≪≫
      Functor.isoWhiskerRight (derivedEvalQ I C).symm
        ((Functor.whiskeringRight I _ _).obj G.mapDerivedCategory))

/-- The defining formula of `valuewise`: the derived functor of valuewise application. -/
theorem valuewise_eq :
    valuewise G = ((Functor.whiskeringRight I C D).obj G).mapDerivedCategory := by
  rfl

/-- The chain-level factorization isomorphism of `valuewise G`. -/
def valuewiseFactors :
    Q ⋙ valuewise G ≅
      ((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q :=
  ((Functor.whiskeringRight I C D).obj G).mapDerivedCategoryFactors

/-- The homotopy-category factorization isomorphism of `valuewise G`. -/
def valuewiseFactorsh :
    Qh ⋙ valuewise G ≅
      ((Functor.whiskeringRight I C D).obj G).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh :=
  ((Functor.whiskeringRight I C D).obj G).mapDerivedCategoryFactorsh

/-- Component formula for `valuewiseFactorsh` on a complex. -/
theorem valuewiseFactorsh_hom_app (X : CochainComplex (I ⥤ C) ℤ) :
    (valuewiseFactorsh G).hom.app ((HomotopyCategory.quotient (I ⥤ C) (ComplexShape.up ℤ)).obj X) =
      (valuewise G).map ((quotientCompQhIso (I ⥤ C)).hom.app X) ≫
        (valuewiseFactors G).hom.app X ≫
        (quotientCompQhIso (I ⥤ D)).inv.app
          ((((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X) ≫
        Qh.map ((((Functor.whiskeringRight I C D).obj G).mapHomotopyCategoryFactors
          (ComplexShape.up ℤ)).inv.app X) :=
  ((Functor.whiskeringRight I C D).obj G).mapDerivedCategoryFactorsh_hom_app X

/-- Component formula for `valuewiseEval` on `Q.obj X`. -/
theorem valuewiseEval_hom_app_Q (X : CochainComplex (I ⥤ C) ℤ) :
    (valuewiseEval G).hom.app (Q.obj X) =
      (derivedEval I D).map ((valuewiseFactors G).hom.app X) ≫
        (derivedEvalQ I D).hom.app
          ((((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X) ≫
        ((Functor.whiskeringRight I _ _).map G.mapDerivedCategoryFactors.inv).app ((cofc).obj X) ≫
        ((Functor.whiskeringRight I _ _).obj G.mapDerivedCategory).map
          ((derivedEvalQ I C).inv.app X) := by
  simp only [valuewiseEval, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  rfl

/-- `valuewiseFactors` agrees with `mapDerivedCategoryFactors` under `valuewise_eq`. -/
theorem valuewiseFactors_eq_of_eq :
    Functor.isoWhiskerLeft Q (eqToIso (valuewise_eq G)) ≪≫
        ((Functor.whiskeringRight I C D).obj G).mapDerivedCategoryFactors =
      valuewiseFactors G := by
  ext X
  exact Category.id_comp _

/-- `valuewiseFactorsh` agrees with `mapDerivedCategoryFactorsh` under `valuewise_eq`. -/
theorem valuewiseFactorsh_eq_of_eq :
    Functor.isoWhiskerLeft Qh (eqToIso (valuewise_eq G)) ≪≫
        ((Functor.whiskeringRight I C D).obj G).mapDerivedCategoryFactorsh =
      valuewiseFactorsh G := by
  ext X
  exact Category.id_comp _

end Exact

end Masullo.Foundations.PrismaticSite.CoherentChange
