module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Cofree

/-!
# Successive quotients in the finite resolution

The sequence splits after evaluation at every vertex. Thus it remains
short exact after any additive change of coefficients.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

instance mono_includeAll (X : J ⥤ ModuleCat.{u} R) : Mono ((includeAll J R).app X) := by
  constructor
  intro P f g h
  refine NatTrans.ext (funext fun i ↦ ?_)
  have e := congrArg (· ≫ proj X.obj i i le_rfl) (NatTrans.congr_app h i)
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, include_split,
    Category.comp_id, Category.comp_id] at e
  exact e

/-- The quotient of a diagram by its restriction relations. -/
@[expose] def next (J : Type u) [PartialOrder J] (R : Type u) [CommRing R] :
    (J ⥤ ModuleCat.{u} R) ⥤ (J ⥤ ModuleCat.{u} R) where
  obj X := cokernel ((includeAll J R).app X)
  map {X Y} f := cokernel.desc _ ((cofree J R).map f ≫ cokernel.π ((includeAll J R).app Y))
    (by rw [← Category.assoc, ← (includeAll J R).naturality, Category.assoc,
      cokernel.condition, comp_zero])
  map_id X := by
    rw [← cancel_epi (cokernel.π ((includeAll J R).app X)), cokernel.π_desc,
      (cofree J R).map_id, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} f g := by
    rw [← cancel_epi (cokernel.π ((includeAll J R).app X)), cokernel.π_desc,
      (cofree J R).map_comp, ← Category.assoc, cokernel.π_desc, Category.assoc,
      Category.assoc, cokernel.π_desc]

/-- Projection to the next stage. -/
@[expose] def quotient (J : Type u) [PartialOrder J] (R : Type u) [CommRing R] :
    cofree J R ⟶ next J R where
  app X := cokernel.π ((includeAll J R).app X)
  naturality _ _ _ := (cokernel.π_desc _ _ _).symm

instance epi_quotient (X : J ⥤ ModuleCat.{u} R) : Epi ((quotient J R).app X) :=
  inferInstanceAs (Epi (cokernel.π ((includeAll J R).app X)))

instance next_additive : (next J R).Additive where
  map_add := by
    intro X Y f g
    rw [← cancel_epi ((quotient J R).app X), Preadditive.comp_add,
      ← (quotient J R).naturality, ← (quotient J R).naturality, ← (quotient J R).naturality,
      (cofree J R).map_add, Preadditive.add_comp]

theorem include_quotient (X : J ⥤ ModuleCat.{u} R) :
    (includeAll J R).app X ≫ (quotient J R).app X = 0 :=
  cokernel.condition _

/-- The defining short exact sequence for a single step. -/
theorem step_exact (X : J ⥤ ModuleCat.{u} R) :
    (ShortComplex.mk _ _ (include_quotient X)).ShortExact :=
  { exact := ShortComplex.exact_cokernel ((includeAll J R).app X) }

/-- A splitting after evaluation. -/
@[expose] def step_split (X : J ⥤ ModuleCat.{u} R) (i : J) :
    ((ShortComplex.mk _ _ (include_quotient X)).map
      ((evaluation J (ModuleCat.{u} R)).obj i)).Splitting :=
  let h := (step_exact X).map ((evaluation J (ModuleCat.{u} R)).obj i)
  ShortComplex.Splitting.ofExactOfRetraction _ h.exact (proj X.obj i i le_rfl)
    (include_split X i) h.epi_g

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
