module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ScalarSquare
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_LinearSquare
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Extended

/-!
# The map of reduced cohomology on inverse systems

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the original comparison of inverse limits and the actual
change of scalar map, including its naturality on all squares.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
    (q : ℕ) (i : ℤ)
    {C : Type 2} {D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D]
    [EnoughInjectives (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ D)]
    (P : D ⥤ C) [P.Additive]
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} S) [H.Additive]
    (e : levelwise P ⋙ levelwise G ⟶ levelwise H ⋙ levelwise (ModuleCat.restrictScalars.{1} f))
    {X X' : ℕᵒᵖ ⥤ C} {Y Y' : ℕᵒᵖ ⥤ D}

local notation "I(" C ")" => DerivedCategory.Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "M" => (I(C) ⋙ extendedSectionsH G f q i)
local notation "N" => (I(D) ⋙ reducedSections H q i)

/-- The map on limits before scalar extension for arbitrary towers. -/
@[expose] def restrictedComparison (hf : f.Flat)
    (h : AcyclicImage (levelwise P) (levelwise G)) (a : X ⟶ (levelwise P).obj Y) :
    (towerLimit G).obj ((I(C)).obj X) ⟶ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.obj
      ((towerLimit H).obj ((I(D)).obj Y)) :=
  ι.map ((RlimModules R).map (scalarArrow (levelwise P) (levelwise G) (levelwise H)
      (levelwise (ModuleCat.restrictScalars.{1} f)) e h a) ≫ (restrictLimit f hf).hom.app _)

theorem restrictedComparison_natural (hf : f.Flat)
    (h : AcyclicImage (levelwise P) (levelwise G))
    (a : X ⟶ (levelwise P).obj Y) (b : X' ⟶ (levelwise P).obj Y')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : u ≫ b = a ≫ (levelwise P).map v) :
    (towerLimit G).map ((I(C)).map u) ≫ restrictedComparison f P G H e hf h b =
      restrictedComparison f P G H e hf h a ≫ (ModuleCat.restrictScalars.{1} f).mapDerivedCategory.map
        ((towerLimit H).map ((I(D)).map v)) := by
  have hw := scalarArrow_square (levelwise P) (levelwise G) (levelwise H)
    (levelwise (ModuleCat.restrictScalars.{1} f)) e h a b u v w
  rw [towerLimit_map, towerLimit_map]
  unfold restrictedComparison
  change _ = _ ≫ ι.map (((ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus.map
    ((RlimModules S).map ((derivedSections (levelwise H)).map v)))
  erw [← ι.map_comp, ← ι.map_comp, ← Category.assoc, ← Functor.map_comp, hw,
    (RlimModules R).map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun z => ι.map ((RlimModules R).map (scalarArrow (levelwise P) (levelwise G) (levelwise H)
      (levelwise (ModuleCat.restrictScalars.{1} f)) e h a) ≫ z))
    ((restrictLimit f hf).hom.naturality ((derivedSections (levelwise H)).map v))

/-- The underived transpose on reduced cohomology of a map of towers. -/
@[expose] def towerMap (hf : f.Flat) (h : AcyclicImage (levelwise P) (levelwise G))
    (a : X ⟶ (levelwise P).obj Y) : (M).obj X ⟶ (N).obj Y :=
  transposeH f q i (restrictedComparison f P G H e hf h a)

/-- The square for the actual map on reduced cohomology. -/
theorem towerMap_square (hf : f.Flat) (h : AcyclicImage (levelwise P) (levelwise G))
    (a : X ⟶ (levelwise P).obj Y) (b : X' ⟶ (levelwise P).obj Y')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : u ≫ b = a ≫ (levelwise P).map v) :
    (M).map u ≫ towerMap f q i P G H e hf h b =
      towerMap f q i P G H e hf h a ≫ (N).map v :=
  transposeH_square f q i _ _ _ _ (restrictedComparison_natural f P G H e hf h a b u v w)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
