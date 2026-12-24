module

public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionComparisonIso
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Change of site for a morphism to a direct image

Paper: BMS Theorem 5.7. The construction works both for individual
coefficients and for objects in the abelian category of inverse systems.
Using the latter before deriving the limit retains the transition maps.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard

section

variable (C : Type 2) [Category.{1} C] [Abelian C]

/-- A sheaf or a tower of sheaves, as a complex in degree zero. -/
@[expose] def inDegreeZero : C ⥤ CochainComplex.Plus C :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor C 0) fun X =>
    ⟨0, by infer_instance⟩

end

variable {C D E : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} E]
    [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
    (P : D ⥤ C) [P.Additive] (G : C ⥤ E) [G.Additive]

/-- Derived sections of a sheaf in degree zero. -/
@[expose] def derivedSections : C ⥤ DerivedCategory.Plus E :=
  inDegreeZero C ⋙ DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus

section

private def pushSingle : P ⋙ inDegreeZero C ⟶ inDegreeZero D ⋙ P.mapCochainComplexPlus where
  app Y := ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).inv.app Y)
  naturality _ _ f := ObjectProperty.hom_ext _
    ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).inv.naturality f)

end

/-- The natural map `P(Y)[0] ⟶ RP(Y[0])`. -/
def toDerivedPush : P ⋙ inDegreeZero C ⋙ DerivedCategory.Plus.Q ⟶ derivedSections P :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (pushSingle P) _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ P.rightDerivedFunctorPlusUnit

variable [P.PreservesInjectiveObjects]

/-- Derived sections of a direct image map to derived sections upstairs.
For the second functor one evaluates at the image of the terminal object. -/
def sectionsComparison : P ⋙ derivedSections G ⟶ derivedSections (P ⋙ G) where
  app Y := G.rightDerivedFunctorPlus.map ((toDerivedPush P).app Y) ≫
    (Functor.rightDerivedFunctorPlusCompIso P G).inv.app
      (DerivedCategory.Plus.Q.obj ((inDegreeZero D).obj Y))
  naturality X Y f := by
    let t := toDerivedPush P
    let α := (Functor.rightDerivedFunctorPlusCompIso P G).inv
    let H := inDegreeZero D ⋙ DerivedCategory.Plus.Q
    change G.rightDerivedFunctorPlus.map ((P ⋙ inDegreeZero C ⋙ DerivedCategory.Plus.Q).map f) ≫
        G.rightDerivedFunctorPlus.map (t.app Y) ≫ α.app (H.obj Y) =
      (G.rightDerivedFunctorPlus.map (t.app X) ≫ α.app (H.obj X)) ≫
        (P ⋙ G).rightDerivedFunctorPlus.map (H.map f)
    erw [← G.rightDerivedFunctorPlus.map_comp_assoc, t.naturality, Functor.map_comp,
      Category.assoc, Category.assoc, ← α.naturality]
    rfl

/-- From a map of coefficients into a direct image to a map of cohomology complexes. -/
@[expose] def onSections {X : C} {Y : D} (f : X ⟶ P.obj Y) :
    (derivedSections G).obj X ⟶ (derivedSections (P ⋙ G)).obj Y :=
  (derivedSections G).map f ≫ (sectionsComparison P G).app Y

/-- Functoriality for any commutative coefficient square, including reductions. -/
theorem onSections_naturality {X X' : C} {Y Y' : D} (f : X ⟶ P.obj Y) (f' : X' ⟶ P.obj Y')
    (r : X ⟶ X') (s : Y ⟶ Y') (h : r ≫ f' = f ≫ P.map s) :
    (derivedSections G).map r ≫ onSections P G f' =
      onSections P G f ≫ (derivedSections (P ⋙ G)).map s := by
  rw [onSections, onSections, ← Functor.map_comp_assoc, h, Functor.map_comp,
    Category.assoc, Category.assoc, ← (sectionsComparison P G).naturality]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
